/-!
# What a client may be registered with

The rules a client's identifier, redirect URIs and scopes follow, wherever
the client comes from: `pyle client add`, the administration pages, or the
`clients` of the configuration file (`Config.DeclaredClient`).  They are pure
and import nothing of pyle, so that the configuration can be checked by the
same rules when it is read, before anything else of pyle is loaded.
-/

namespace Pyle
namespace Oidc

/-- The scopes pyle knows: discovery lists them, and a client is registered
with these only. -/
def scopesSupported : List String :=
  ["openid", "profile", "email", "groups", "offline_access", "kleis"]

/-- The scopes a client gets when it is registered without naming any.  Not
`email`: a client that is to learn addresses is registered with it named
(`--scope email`), as `offline_access` and `kleis` are. -/
def defaultScopes : List String := ["openid", "profile", "groups"]

/-- Whether a client identifier is acceptable: 1 to 64 characters from ASCII
letters, digits, `-`, `_` and `.`.  Identifiers appear in tokens, URLs and
datalog, and a narrow alphabet keeps each of those encodings trivial. -/
def validClientId (id : String) : Bool :=
  !id.isEmpty && id.length ≤ 64 &&
    id.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'

/-- The host of an absolute URI, if it has an authority. -/
def uriHost (uri : String) : Option String := do
  let [_, rest] := uri.splitOn "://" | none
  let authority := (rest.splitOn "/").headD ""
  let authority := (authority.splitOn "?").headD ""
  let hostPort := ((authority.splitOn "@").getLast?).getD authority
  if hostPort.startsWith "[" then
    return ((hostPort.splitOn "]").headD "") ++ "]"
  return (hostPort.splitOn ":").headD ""

/-- Whether a redirect URI may be registered (RFC 6749 §3.1.2, RFC 8252): an
absolute URI with no fragment, and `http` only for the loopback interface.  A
private-use scheme (`com.example.app:/callback`) is accepted for native
clients; the schemes a browser runs or renders in place rather than
navigating to (`javascript`, `data`, `vbscript`, `file`, `blob`) are not. -/
def validRedirectUri (uri : String) : Bool :=
  let scheme := (uri.splitOn ":").headD ""
  !uri.contains '#' && !uri.any Char.isWhitespace && uri.contains ':' && !scheme.isEmpty &&
    scheme.all (fun c => c.isAlphanum || c == '+' || c == '-' || c == '.') &&
    (scheme.front.isAlpha) &&
    !["javascript", "data", "vbscript", "file", "blob"].contains scheme.toLower &&
    (scheme != "http" ||
      (uriHost uri).any fun h => h == "localhost" || h == "127.0.0.1" || h == "[::1]") &&
    (scheme != "https" || (uriHost uri).any (!·.isEmpty))

/-- What is wrong with a client's redirect URIs, post-logout addresses and
scopes, if anything: it needs at least one redirect URI, each of them and
each post-logout address must be acceptable (`validRedirectUri`), and the
scopes must include `openid` and be all ones pyle knows
(`scopesSupported`). -/
def clientProblem (redirectUris postLogout scopes : List String) : Option String :=
  if redirectUris.isEmpty then some "a client needs at least one redirect URI"
  else match (redirectUris ++ postLogout).find? (!validRedirectUri ·) with
  | some u => some s!"'{u}' is not an acceptable redirect URI (absolute, no fragment, \
      http only for the loopback)"
  | none => match scopes.find? (!scopesSupported.contains ·) with
    | some s => some s!"'{s}' is not a scope pyle knows (it knows \
        {", ".intercalate scopesSupported})"
    | none => if scopes.contains "openid" then none else some "a client's scopes include openid"

end Oidc
end Pyle
