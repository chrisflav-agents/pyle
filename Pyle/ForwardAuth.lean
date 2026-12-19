import Pyle.Oidc.Client
import Pyle.Crypto.Hkdf
import Pyle.Store.Protocols
import LeanBiscuit.Token.Authorizer

/-!
# Forward authentication

For services with no sign-in of their own, pyle answers the reverse proxy's
question — Caddy's `forward_auth`, Traefik's `forwardAuth` — on every request
(DESIGN.md §5.3): `GET /forward-auth`, with the original request described in
`X-Forwarded-Method`, `-Proto`, `-Host` and `-Uri`.  Those headers are believed
only from a peer listed in `trustedProxies`; anyone else is refused.

**Who may reach what** is datalog.  Each protected host is listed in the
configuration's `forwardAuthHosts` with a policy, evaluated by `lean-biscuit`'s
authorizer over the facts `user($u)`, `group($g)` (one per group), `host($h)`,
`path($p)`, `method($m)`, and how the session signed in: `acr($a)`, its level
as an identifier (`"phrh"`, `"phr"` or `"https://refeds.org/profile/mfa"`),
`amr($m)` (one per RFC 8176 value) and
`account_acr($a)`, the strongest level the account could reach, if any:

```json
"forwardAuthHosts": {
  "grafana.example.org": "allow if group(\"ops\"); allow if user(\"alice\");",
  "vault.example.org": {"policy": "allow if group(\"ops\");", "minAcr": "phr"}
}
```

No matching `allow` is a refusal, and a host not listed is refused outright.

**The level.**  A session must reach the host's `minAcr` before the policy
is asked at all — `mfa` for a host given as a plain policy, which is the form
earlier versions read.  A session below it is sent through the grant to sign
in again at that level, as one without a cookie is, and a non-`GET` request
is answered `401`.  `acr` facts are exact, so a policy that wants "at least"
a level says so with `minAcr` rather than with `acr`.

**The cookie.**  pyle's session cookie is a `__Host-` cookie on pyle's own
host, which no other host ever sees, so a protected host gets a cookie of its
own, `__Host-pyle-forward`.  It holds the hash of the session's identifier, the
host and an expiry, MACed with HMAC-SHA256 under a key derived from the root
key (info `"pyle forward-auth v1"`); it is not the session, and pyle checks on
every request that the session it names is still live, so signing out of pyle
ends it everywhere.  It is set in three steps:

1. a request without a good cookie is answered `302` to
   `<issuer>/forward-auth/grant?rd=<original URL>`;
2. there, with the session — after sign-in if need be — pyle checks the policy,
   issues a one-time code good for 60 seconds and bound to the session, the
   host and the path, and sends the browser to
   `https://<host>/.pyle/forward-auth?code=…`;
3. the proxy asks `/forward-auth` about that request too, and pyle answers it
   by consuming the code and replying `302` back to the original path with the
   cookie set, which the proxy hands to the browser on the protected host.

**Renewal.**  The cookie slides while it is used, as the pyle session does.
Once less than half of `forwardAuthCookieSeconds` is left, a request that is
allowed gets a fresh cookie for the same session and host, expiring
`forwardAuthCookieSeconds` from now but never after the session's absolute
timeout (`cookieExpiry`, `renewal?`); the session has just been found live, and
marked used, by `touchSession`, so idle and absolute timeouts hold as before.
Caddy and Traefik hand the browser a non-`2xx` answer but drop the headers of a
`2xx` one (Caddy always; Traefik unless `addAuthCookiesToResponse` names the
cookie), so where it can pyle renews on a `302`: a `GET` that is a top-level
navigation (`Sec-Fetch-Mode: navigate`, which the proxy passes on with the rest
of the request's headers) is answered `302` back to the request's own
`X-Forwarded-Uri`, unchanged, with the fresh cookie, one invisible round trip
on the host — if that URI is one a redirect cannot turn into another host
(`safeRedirectPath`).  Any other request — a fetch, a subresource, a `POST`,
which a redirect would break — and a navigation to a URI that is not safe to
redirect to are answered `200` with the fresh cookie in `Set-Cookie`, for a
proxy configured to pass it, and otherwise keep their cookie until the next
navigation renews it.

nginx's `auth_request` is different: it accepts only `2xx`, `401` and `403`
from pyle and turns anything else, a `302` included, into a `500`.  Behind
nginx `forwardAuthRenewByRedirect` is `false`, so every renewal is a `200` with
`Set-Cookie`, which nginx passes on with `auth_request_set` and `add_header`.
The `302`s of the sign-in above — to the grant, and from the callback with the
first cookie — become `500`s under `auth_request` just the same, so a browser
without a cookie cannot sign in to a host behind nginx through pyle; nginx can
keep a cookie alive, but Caddy and Traefik are what the sign-in is made for.

A request that is allowed is answered `200` with `Remote-User` and
`Remote-Groups` (comma-separated), and nothing else about the user.  One that
is signed in but not allowed is answered `403`; a non-`GET` request without a
cookie `401`, since a redirect would lose its body.
-/

namespace Pyle
namespace ForwardAuth

open Http
open Oidc
open LeanBiscuit LeanBiscuit.Token

/-- The cookie a protected host is given. -/
def cookieName : String := "__Host-pyle-forward"

/-- The path on a protected host that redeems a code. -/
def callbackPath : String := "/.pyle/forward-auth"

/-- How long a forward-authentication code is good for, in seconds. -/
def codeSeconds : Nat := 60

/-- The MAC key of forward-authentication cookies. -/
def macKey (rootKey : ByteArray) : ByteArray :=
  (Crypto.hkdfSha256 rootKey .empty "pyle forward-auth v1".toUTF8 32).getD .empty

/-- Eight big-endian bytes. -/
def u64 (n : Nat) : ByteArray := LeanBiscuit.Bytes.ofNatBE 8 n

/-- A cookie value naming a session for a host until `expires`. -/
def encodeCookie (key : ByteArray) (session : Store.SecretHash) (host : String)
    (expires : Nat) : String :=
  let payload := session.bytes ++ u64 expires ++ host.toUTF8
  Jose.b64urlEncode payload ++ "." ++ Jose.b64urlEncode (LeanBiscuit.Hmac.sha256 key payload)

/-- The session hash a cookie value names and its expiry, if its MAC is good,
it was made for `host` and it has not expired at `now`. -/
def decodeCookieExpiry (key : ByteArray) (value host : String) (now : Nat) :
    Option (Store.SecretHash × Nat) := do
  let [p, m] := value.splitOn "." | none
  let payload ← Jose.b64urlDecode? p
  let mac ← Jose.b64urlDecode? m
  guard (Crypto.ctEqual mac (LeanBiscuit.Hmac.sha256 key payload))
  guard (payload.size ≥ 40)
  let expires := LeanBiscuit.Bytes.toNatBE (payload.extract 32 40)
  guard (now < expires)
  guard (payload.extract 40 payload.size == host.toUTF8)
  return (.ofStored (payload.extract 0 32), expires)

/-- The session hash a cookie value names, if its MAC is good, it was made for
`host` and it has not expired at `now`. -/
def decodeCookie (key : ByteArray) (value host : String) (now : Nat) :
    Option Store.SecretHash :=
  (decodeCookieExpiry key value host now).map (·.1)

/-- When a host's cookie made at `now` for a session that began at `created`
expires: `forwardAuthCookieSeconds` from now, but never after the session's
absolute timeout. -/
def cookieExpiry (cookieSeconds absoluteSeconds created now : Nat) : Nat :=
  min (now + cookieSeconds) (created + absoluteSeconds)

/-- The new expiry of a host's cookie that expires at `expires`, if it is due
for renewal at `now`: less than half of `forwardAuthCookieSeconds` is left,
and a cookie made now would live longer — which a cookie already at the
session's absolute timeout would not, so it is not renewed over and over. -/
def renewal? (cookieSeconds absoluteSeconds created expires now : Nat) : Option Nat :=
  let fresh := cookieExpiry cookieSeconds absoluteSeconds created now
  if 2 * expires < cookieSeconds + 2 * now && expires < fresh then some fresh else none

/-- A host without its port, lower-cased. -/
def hostName (authority : String) : String :=
  let a := authority.toLower
  if a.startsWith "[" then ((a.splitOn "]").headD "") ++ "]" else (a.splitOn ":").headD a

/-- The policy for a host, if it is protected. -/
def policyFor (ctx : Ctx) (host : String) : Option String :=
  (ctx.config.forwardAuthHosts.find? (·.1.toLower == host)).map (·.2)

/-- The lowest level a session must reach for a host: its `minAcr`, or the
floor, `mfa`. -/
def minAcrFor (ctx : Ctx) (host : String) : Acr :=
  ((ctx.config.forwardAuthMinAcr.find? (·.1.toLower == host)).map (·.2)).getD .mfa

/-- How a session signed in, for a policy: its `amr`, its level, and the
account's strongest level. -/
structure SignInFacts where
  /-- The RFC 8176 values. -/
  amr : List String := []
  /-- The level of the sign-in. -/
  acr : Option Acr := none
  /-- The account's strongest level, if it has one. -/
  accountAcr : Option Acr := none

/-- Whether a policy allows a user to make a request.  The facts are stated by
the authorizer, with no token, and the policy's own checks and policies decide;
anything but a matching `allow` is a refusal. -/
def allows (policy user : String) (groups : List String) (host path method : String)
    (signIn : SignInFacts := {}) : Bool :=
  let fact (name value : String) : Builder.Fact := ⟨⟨name, [.str value]⟩⟩
  let request : AuthorizerBuilder :=
    { facts := [fact "user" user] ++ groups.map (fact "group") ++
        [fact "host" host, fact "path" path, fact "method" method] ++
        signIn.amr.map (fact "amr") ++
        (signIn.acr.map fun a => [fact "acr" a.identifier]).getD [] ++
        (signIn.accountAcr.map fun a => [fact "account_acr" a.identifier]).getD [] }
  match request.code policy with
  | .error _ => false
  | .ok b => (Authorizer.authorizeToken b default).toOption.isSome

/-- Split an absolute `https` URL into scheme, authority and path with query.
Plain `http` is refused: a code sent over it could be read on the way, and the
host's `__Host-` cookie could not be set there anyway. -/
def splitUrl (url : String) : Option (String × String × String) := do
  let [scheme, rest] := url.splitOn "://" | none
  guard (scheme == "https")
  let authority := ((rest.splitOn "/").headD "")
  guard (!authority.isEmpty && !authority.contains '@' && !authority.contains '?' &&
    !authority.contains '#')
  let path := (rest.drop authority.length).toString
  return (scheme, authority, if path.isEmpty then "/" else path)

/-- The path of a path with query. -/
def pathOnly (pathAndQuery : String) : String := (pathAndQuery.splitOn "?").headD pathAndQuery

/-- Whether a character is a control character. -/
def isControl (c : Char) : Bool := c.toNat < 0x20 || c.toNat == 0x7f

/-- Whether a percent-decoded byte is an RFC 3986 unreserved character. -/
def unreservedByte (b : Nat) : Bool :=
  let c := Char.ofNat b
  c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~'

/-- Decode the percent-escapes of unreserved characters (`%61` → `a`, `%2E` →
`.`), which RFC 3986 §6.2.2.2 says mean the same as the characters; every other
escape is kept as it is. -/
def decodeUnreserved (s : String) : String :=
  let hex (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  let rec go : List Char → String → String
    | '%' :: a :: b :: rest, out =>
      match hex a, hex b with
      | some x, some y =>
        if unreservedByte (16 * x + y) then go rest (out.push (Char.ofNat (16 * x + y)))
        else go rest (out.push '%' |>.push a |>.push b)
      | _, _ => go (a :: b :: rest) (out.push '%')
    | c :: rest, out => go rest (out.push c)
    | [], out => out
  go s.toList ""

/-- Whether a string escapes a control character (`%00`–`%1F`, `%7F`). -/
def escapesControl (s : String) : Bool :=
  let control : List Char → Bool
    | a :: b :: _ =>
      let a := a.toLower
      let b := b.toLower
      ((a == '0' || a == '1') && (b.isDigit || ('a' ≤ b && b ≤ 'f'))) || (a == '7' && b == 'f')
    | _ => false
  let rec go : List Char → Bool
    | c :: rest => (c == '%' && control rest) || go rest
    | [] => false
  go s.toList

/-- Remove `.` and `..` segments (RFC 3986 §5.2.4); a `..` at the root stays at
the root. -/
def removeDotSegments (segs : List String) : List String :=
  segs.foldl (init := []) fun acc seg =>
    if seg == "." then acc else if seg == ".." then acc.dropLast else acc ++ [seg]

/-- The path a policy sees: the path of the request with unreserved escapes
decoded, empty segments (`//`) collapsed and dot segments removed, so that
`//admin`, `/./admin`, `/x/../admin` and `/%61dmin` are all `/admin`.  `none`
for a path that must not be evaluated at all: one not starting with `/`, or
containing a backslash, a control character, an escaped `/` or `\`
(`%2F`, `%5C`), an escaped control character, or — after all that — `..`
anywhere, since each of these is read differently by different servers. -/
def normalisePath (raw : String) : Option String := do
  guard (raw.startsWith "/" && !raw.any (fun c => c == '\\' || isControl c))
  let lower := raw.toLower
  guard ((lower.splitOn "%2f").length == 1 && (lower.splitOn "%5c").length == 1)
  guard (!escapesControl raw)
  let decoded := decodeUnreserved raw
  guard (!decoded.any isControl)
  let segs := (decoded.splitOn "/").filter (!·.isEmpty)
  let kept := removeDotSegments segs
  let trailing := decoded.endsWith "/" && !kept.isEmpty
  let path := "/" ++ "/".intercalate kept ++ (if trailing then "/" else "")
  guard ((path.splitOn "..").length == 1)
  return path

/-- Whether a path and query is safe to send a browser to on the same host:
exactly one `/` first, not followed by another `/` or a `\` (which browsers
read as a different host), and no backslash or control character anywhere. -/
def safeRedirectPath (pathAndQuery : String) : Bool :=
  let rest := (pathAndQuery.drop 1).toString
  pathAndQuery.startsWith "/" && !rest.startsWith "/" && !rest.startsWith "\\" &&
    !pathAndQuery.any (fun c => c == '\\' || isControl c)

/-- A `302` to `location`, the status forward-auth proxies pass on. -/
def found (location : String) : Reply :=
  { status := .found, headers := [("Location", location)] }

/-- The `Set-Cookie` value for a protected host's cookie. -/
def setCookie (value : String) (maxAge : Nat) : String :=
  s!"{cookieName}={value}; Path=/; Secure; HttpOnly; SameSite=Lax; Max-Age={maxAge}"

/-- The live session a forward-auth request carries: pyle's own cookie, when
the protected host is pyle's, or a protected host's cookie for `host`, with
that cookie's expiry. -/
def sessionOf (ctx : Ctx) (r : Req) (host : String) :
    IO (Option (Session × Option Nat)) := do
  let now ← ctx.clock
  if let some s ← Session.current ctx r then return some (s, none)
  let some value := r.cookie cookieName | return none
  let some (hash, expires) := decodeCookieExpiry (macKey ctx.rootKey) value host now
    | return none
  let row ← ctx.store.touchSession hash now ctx.config.sessionIdleSeconds
    ctx.config.sessionAbsoluteSeconds
  return (row.bind Session.ofRow).map (·, some expires)

/-- The cookie that ties a sign-in begun on a protected host to the browser
that began it. -/
def stateCookieName : String := "__Host-pyle-forward-state"

/-- How long a browser has to finish a sign-in it began on a protected host,
in seconds. -/
def stateSeconds : Nat := 600

/-- A cookie that is not the session-carrying one: `Set-Cookie` for `name`. -/
def cookieFor (name value : String) (maxAge : Nat) : String :=
  s!"{name}={value}; Path=/; Secure; HttpOnly; SameSite=Lax; Max-Age={maxAge}"

/-- The hash of a state value, as it travels through the grant: base64url. -/
def stateHash (state : String) : String := Jose.b64urlEncode (tokenHash state).bytes

/-- Send a browser without the host's cookie to the grant on pyle's host, with
a fresh state cookie set on the protected host and its hash in the URL.  The
code the grant issues is bound to that hash, and only a browser holding the
cookie can redeem it: a code obtained in another browser — an attacker's own,
planted to sign the victim in as the attacker — is refused. -/
def toGrant (ctx : Ctx) (scheme authority pathAndQuery : String) : IO Reply := do
  let state ← randomToken
  return (found (issuerUrl ctx "/forward-auth/grant?" ++
      queryString [("rd", s!"{scheme}://{authority}{pathAndQuery}"),
        ("state", stateHash state)])).withHeader "Set-Cookie"
    (cookieFor stateCookieName state stateSeconds)

/-- Redeem a code at the callback path: check that this browser holds the state
the code was issued for, set the host's cookie, and go back to where the user
was going. -/
def redeem (ctx : Ctx) (r : Req) (scheme authority host query : String) : IO Reply := do
  let ps := (parseUrlEncoded query).getD []
  let restart := toGrant ctx scheme authority "/"
  let some code := lookupOnce ps "code" | restart
  let now ← ctx.clock
  let some fc ← ctx.store.consumeForwardAuthCode (tokenHash code) now | restart
  if fc.host != host then restart
  else
  let some state := r.cookie stateCookieName
    | return Reply.error .forbidden "forbidden" "this sign-in was not begun in this browser"
  unless Crypto.ctEqual (tokenHash state).bytes fc.state.bytes do
    return Reply.error .forbidden "forbidden" "this sign-in was not begun in this browser"
  let some live ← ctx.store.touchSession fc.session now ctx.config.sessionIdleSeconds
      ctx.config.sessionAbsoluteSeconds
    | restart
  let expires := cookieExpiry ctx.config.forwardAuthCookieSeconds
    ctx.config.sessionAbsoluteSeconds live.created now
  return ((found fc.path).withHeader "Set-Cookie"
      (setCookie (encodeCookie (macKey ctx.rootKey) fc.session host expires) (expires - now)))
    |>.withHeader "Set-Cookie" (cookieFor stateCookieName "" 0)

/-- Whether a request carries the shared secret, when one is configured. -/
def secretPresented (ctx : Ctx) (r : Req) : Bool :=
  match ctx.config.forwardAuthSecret with
  | none => true
  | some secret =>
    (r.header "x-pyle-forward-auth").any fun h => Crypto.ctEqual h.toUTF8 secret.toUTF8

/-- `GET /forward-auth`. -/
def check : Handler := fun ctx r => do
  unless ctx.config.trustedProxies.contains r.peer && secretPresented ctx r do
    return Reply.error .forbidden "forbidden" "forward authentication answers trusted proxies only"
  let some authority := r.header "x-forwarded-host"
    | return Reply.error .badRequest "invalid_request" "X-Forwarded-Host is required"
  let host := hostName authority
  let uri := (r.header "x-forwarded-uri").getD "/"
  let method := ((r.header "x-forwarded-method").getD "GET").toUpper
  let scheme := (r.header "x-forwarded-proto").getD "https"
  let some policy := policyFor ctx host
    | return Reply.error .forbidden "forbidden" "this host is not protected by pyle"
  let rawPath := pathOnly uri
  let query := (uri.drop rawPath.length).toString
  let some path := normalisePath rawPath
    | return Reply.error .badRequest "invalid_request" "the path is not acceptable"
  if path == callbackPath then
    return ← redeem ctx r scheme authority host (query.drop 1).toString
  let some (s, cookieExpires) ← sessionOf ctx r host
    | if method == "GET" || method == "HEAD" then
        return ← toGrant ctx scheme authority (path ++ query)
      return (Reply.error .unauthorized "login_required" "sign in first").withHeader
        "WWW-Authenticate" "Cookie"
  let some user ← ctx.store.findUser s.user
    | return Reply.error .unauthorized "login_required" "sign in first"
  let level := s.level
  unless level.satisfies (minAcrFor ctx host) do
    if method == "GET" || method == "HEAD" then
      return ← toGrant ctx scheme authority (path ++ query)
    return (Reply.error .unauthorized "login_required"
      "sign in again with a stronger authenticator").withHeader "WWW-Authenticate" "Cookie"
  let facts : SignInFacts :=
    { amr := s.amr, acr := some level, accountAcr := ← Policy.accountLevel ctx user.id }
  unless allows policy user.name user.groups host path method facts do
    return Reply.error .forbidden "forbidden" "the policy for this host does not allow you"
  let allowed : Reply := { status := .ok, headers :=
    [("Remote-User", user.name), ("Remote-Groups", ",".intercalate user.groups)] }
  let now ← ctx.clock
  let some expires := cookieExpires.bind fun e =>
      renewal? ctx.config.forwardAuthCookieSeconds ctx.config.sessionAbsoluteSeconds
        s.created e now
    | return allowed
  let renewed := setCookie (encodeCookie (macKey ctx.rootKey) s.idHash host expires)
    (expires - now)
  let navigation :=
    method == "GET" && (r.header "sec-fetch-mode").map (·.toLower) == some "navigate"
  if ctx.config.forwardAuthRenewByRedirect && navigation && safeRedirectPath uri then
    return (found uri).withHeader "Set-Cookie" renewed
  return allowed.withHeader "Set-Cookie" renewed

/-- `GET /forward-auth/grant?rd=<url>&state=<hash>`: on pyle's own host, with
the session — after sign-in, at the host's level, if need be — issue a
one-time code for a protected host, bound to the session, the host, the path
and the state, and send the browser there to redeem it.  The path must be one
a redirect cannot turn into another host (`safeRedirectPath`). -/
def grant : Handler := fun ctx r => do
  let refuse (msg : String) (status : Std.Http.Status := .forbidden) :=
    page "Access refused" s!"<p>{htmlEscape msg}</p>" status
  let ps := (r.queryParams.toOption).getD []
  let some rd := lookupOnce ps "rd" | return refuse "The request names no address." .badRequest
  let some state := (lookupOnce ps "state").bind Jose.b64urlDecode? |>.filter (·.size == 32)
    | return refuse "The request was not begun by a protected host." .badRequest
  let some (scheme, authority, pathAndQuery) := splitUrl rd
    | return refuse "The address is not one pyle protects."
  unless safeRedirectPath pathAndQuery do
    return refuse "The address is not one pyle can send you to." .badRequest
  let some path := normalisePath (pathOnly pathAndQuery)
    | return refuse "The address is not one pyle can send you to." .badRequest
  let host := hostName authority
  let some policy := policyFor ctx host | return refuse "The address is not one pyle protects."
  let some s ← Session.current ctx r | return signinRedirect (Req.pathAndQuery r)
  let some user ← ctx.store.findUser s.user | return signinRedirect (Req.pathAndQuery r)
  let need := minAcrFor ctx host
  unless s.level.satisfies need do
    return signinRedirect (Req.pathAndQuery r) none (some need)
  let facts : SignInFacts :=
    { amr := s.amr, acr := some s.level, accountAcr := ← Policy.accountLevel ctx user.id }
  unless allows policy user.name user.groups host path "GET" facts do
    return refuse s!"Your account may not use {host}."
  let code ← randomToken
  let now ← ctx.clock
  ctx.store.addForwardAuthCode (tokenHash code)
    { session := s.idHash, host, path := pathAndQuery, state := .ofStored state,
      expires := now + codeSeconds }
  return Reply.redirect (s!"{scheme}://{authority}{callbackPath}?" ++ queryString [("code", code)])

end ForwardAuth
end Pyle