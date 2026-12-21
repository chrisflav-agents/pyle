import Pyle.Oidc.Common
import Pyle.Store.Protocols

/-!
# Clients

Registering OpenID Connect clients, and authenticating them at the token and
device-authorization endpoints.

A client is confidential, holding a secret, or public, holding none; PKCE is
required of both (DESIGN.md §5.1).  The secret is 32 random bytes shown once
when the client is registered; the store keeps its SHA-256, and a presented
secret is hashed and compared with `ctEqual`.

Three ways of authenticating are accepted (RFC 6749 §2.3, OpenID Connect Core
§9): `client_secret_basic` (HTTP Basic, with the identifier and secret each
form-encoded first), `client_secret_post` (both in the body), and `none` for
a public client, which only names itself with `client_id`.  A request using
more than one method is refused, as is a secret presented for a public client.
-/

namespace Pyle
namespace Oidc

open Http
open Store

/-- Check what a client is registered or changed with (`clientProblem`): a
name of bounded length, at least one redirect URI, each of them and each
post-logout address acceptable (`validRedirectUri`), and scopes that include
`openid` and are all ones pyle knows (`scopesSupported`).  Throws the
reason. -/
def checkClient (name : String) (redirectUris postLogout scopes : List String) : IO Unit := do
  if let some why := clientProblem name redirectUris postLogout scopes then
    throw (.userError why)

/-- Whether a client admits an account in `groups`: always, when it requires
no group, and otherwise when the account is in at least one of those it
requires. -/
def admits (settings : ClientSettings) (groups : List String) : Bool :=
  settings.requiredGroups.isEmpty || settings.requiredGroups.any groups.contains

/-- Check the groups a client is to require: each a group name
(`Config.validGroupName`).  The list without repetitions, in the order
given.  Throws the reason. -/
def checkRequiredGroups (groups : List String) : IO (List String) := do
  if let some g := groups.find? (!Config.validGroupName ·) then
    throw (.userError s!"'{g}' is not a group name (letters, digits, '-', '_' and '.', at most \
      64, starting with a letter or digit)")
  return groups.eraseDups

/-- The client and settings a registration stores, checked
(`validClientId`, `checkClient`, the ID-token algorithm), with its new
secret: none for a public client, and otherwise to be shown once, as only
its hash is stored.  No scopes means `defaultScopes`. -/
def newClient (id name : String) (redirectUris scopes : List String) (isPublic : Bool)
    (settings : ClientSettings) (now : Nat) : IO (Client × Option String) := do
  unless validClientId id do
    throw (.userError s!"'{id}' is not a valid client id (letters, digits, '-', '_', '.')")
  let scopes := if scopes.isEmpty then defaultScopes else scopes
  checkClient name redirectUris settings.postLogoutRedirectUris scopes
  unless settings.idTokenAlg == "ES256" || settings.idTokenAlg == "RS256" do
    throw (.userError "ID tokens are signed with ES256 or RS256")
  discard <| checkRequiredGroups settings.requiredGroups
  let secret ← if isPublic then pure none else some <$> randomToken
  return ({ id, name, secretHash := secret.map tokenHash, redirectUris, scopes, created := now },
    secret)

/-- What `revokeGrantsIn` removed. -/
structure Revoked where
  /-- Refresh-token families revoked. -/
  families : Nat
  /-- Authorization codes deleted. -/
  codes : Nat
  /-- Device codes deleted, pending or approved. -/
  deviceCodes : Nat
  deriving Repr, DecidableEq

/-- Delete everything issued to a client that its authentication was needed
to redeem: its authorization codes, its device codes (pending or approved),
and its refresh tokens, whose families are recorded in `revoked_families` so
that nothing is added to them again.  On the connection, in the caller's
transaction. -/
def revokeGrantsIn (c : SQLite) (id : String) (now : Nat) : IO Revoked := do
  let families ← query c "SELECT DISTINCT family FROM refresh_tokens WHERE client_id = ?" #[id]
    (colBlob · 0)
  for f in families do
    discard <| exec c
      "INSERT OR IGNORE INTO revoked_families (family, revoked) VALUES (?, ?)" #[f, now]
    discard <| exec c "DELETE FROM refresh_tokens WHERE family = ?" #[f]
  let codes ← exec c "DELETE FROM codes WHERE client_id = ?" #[id]
  let deviceCodes ← exec c "DELETE FROM device_codes WHERE client_id = ?" #[id]
  return { families := families.size, codes, deviceCodes }

/-- Register a client, or replace the one with the same identifier — what
`pyle client add` does, so that registering a client again gives it a new
secret.  Replacing a client also revokes what was issued to it
(`revokeGrantsIn`), since the new registration's authentication is not the
old one's: the replacement and the revocation are one transaction, so nothing
issued before can be redeemed with the new registration, and a failure leaves
the old one and its grants as they were.  Returns the new secret for a confidential client — to be shown
once, as it is stored only as a hash — and `none` for a public one. -/
def registerClient (store : Store) (id name : String) (redirectUris scopes : List String)
    (isPublic : Bool) (settings : ClientSettings) (now : Nat) : IO (Option String) := do
  let (client, secret) ← newClient id name redirectUris scopes isPublic settings now
  let settings := { settings with requiredGroups := settings.requiredGroups.eraseDups }
  store.atomically fun c => do
    if ← putClientIn c client settings then discard <| revokeGrantsIn c id now
  return secret

/-- Register a client only if its id is not taken, checked as
`registerClient` checks it, the check and the insertion in one transaction
(`Store.addClient`): what the administration pages do, which never replace a
client.  `none` if the id is taken; otherwise the secret, as for
`registerClient`. -/
def addClient (store : Store) (id name : String) (redirectUris scopes : List String)
    (isPublic : Bool) (settings : ClientSettings) (now : Nat) : IO (Option (Option String)) := do
  let (client, secret) ← newClient id name redirectUris scopes isPublic settings now
  let settings := { settings with requiredGroups := settings.requiredGroups.eraseDups }
  if ← store.addClient client settings then return some secret
  return none

/-- Change a registered client's name, redirect URIs, scopes, post-logout
addresses and minimum level, checked as `registerClient` checks them.  The
scopes are taken as given: no scopes is refused (they must include
`openid`), rather than read as the defaults.  Its id, secret and ID-token
algorithm stay, and so do the grants it holds: a scope taken away still
reaches refresh-token families granted before.  Whether the client exists. -/
def updateClient (store : Store) (id name : String)
    (redirectUris scopes postLogout : List String) (minAcr : Acr) : IO Bool := do
  checkClient name redirectUris postLogout scopes
  store.updateClient id name redirectUris scopes postLogout minAcr

/-- Set the groups a client requires (`ClientSettings.requiredGroups`), the
empty list for none, checked (`checkRequiredGroups`).  Nothing else about the
client changes: not its secret, not its other settings.  Whether the client
exists. -/
def setRequiredGroups (store : Store) (id : String) (groups : List String) : IO Bool := do
  store.setClientRequiredGroups id (← checkRequiredGroups groups)

/-- How a request authenticated its client. -/
inductive ClientAuth where
  /-- With a secret, in the `Authorization` header or the body. -/
  | secret (basic : Bool)
  /-- A public client naming itself. -/
  | none
  deriving BEq

/-- Why client authentication failed: the OAuth error and its description, and
whether the request used HTTP Basic, in which case the reply must be `401` with
`WWW-Authenticate` (RFC 6749 §5.2). -/
structure ClientError where
  /-- `invalid_client` or `invalid_request`. -/
  code : String
  /-- For people. -/
  description : String
  /-- Whether the request used HTTP Basic. -/
  basic : Bool := false

/-- The reply for a client authentication failure. -/
def ClientError.reply (e : ClientError) : Reply :=
  if e.code == "invalid_client" then
    let r := oauthError e.code e.description .unauthorized
    if e.basic then r.withHeader "WWW-Authenticate" "Basic realm=\"pyle\"" else r
  else oauthError e.code e.description

/-- The identifier and secret of an `Authorization: Basic` header, each
form-decoded (RFC 6749 §2.3.1).  `none` if the header is not Basic or is
malformed. -/
def basicCredentials (header : String) : Option (String × String) := do
  let parts := (header.trimAscii.toString.splitOn " ").filter (!·.isEmpty)
  let [scheme, encoded] := parts | none
  guard (scheme.toLower == "basic")
  let urlSafe := (encoded.map fun c => if c == '+' then '-' else if c == '/' then '_' else c)
  let unpadded := String.ofList (urlSafe.toList.filter (· != '='))
  let bytes ← Jose.b64urlDecode? unpadded
  let text ← String.fromUTF8? bytes
  match text.splitOn ":" with
  | id :: rest => return (← percentDecode id, ← percentDecode (":".intercalate rest))
  | [] => none

/-- Authenticate the client of a token or device-authorization request from
its `Authorization` header and form.  The client, and how it authenticated. -/
def authenticateClient (store : Store) (r : Req) (form : List (String × String)) :
    IO (Except ClientError (Client × ClientAuth)) := do
  let header := r.header "authorization"
  let bodyId := lookupOnce form "client_id"
  let bodySecret := lookupOnce form "client_secret"
  if (form.filter (·.1 == "client_id")).length > 1 ||
      (form.filter (·.1 == "client_secret")).length > 1 then
    return .error { code := "invalid_request", description := "a parameter is repeated" }
  let (id, secret, basic) ← match header with
    | some h =>
      match basicCredentials h with
      | some (id, secret) =>
        if bodySecret.isSome then
          return .error { code := "invalid_request",
                          description := "use one client authentication method" }
        if bodyId.any (· != id) then
          return .error { code := "invalid_request",
                          description := "client_id does not match the credentials" }
        pure (id, some secret, true)
      | none =>
        return .error { code := "invalid_client", description := "unsupported authorization" }
    | none =>
      match bodyId with
      | some id => pure (id, bodySecret, false)
      | none => return .error { code := "invalid_client", description := "no client given" }
  let fail := ClientError.mk "invalid_client" "client authentication failed" basic
  let some client ← store.findClient id | return .error fail
  match client.secretHash, secret with
  | some stored, some s =>
    if Crypto.ctEqual stored.bytes (tokenHash s).bytes then return .ok (client, .secret basic)
    else return .error fail
  | none, none => return .ok (client, .none)
  | _, _ => return .error fail

end Oidc
end Pyle