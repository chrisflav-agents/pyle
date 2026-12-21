import Pyle.Text

/-!
# What a client may be registered with

The rules a client's identifier, redirect URIs and scopes follow, wherever
the client comes from: `pyle client add`, the administration pages, or the
`clients` of the configuration file (`Config.DeclaredClient`).  They are pure
and import nothing of pyle but `Pyle.Text`, so that the configuration can be checked by the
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

/-- The longest redirect or post-logout URI a client may register. -/
def maxRedirectUriLength : Nat := 512

/-- The most redirect URIs, and the most post-logout URIs, a client may
register. -/
def maxRedirectUris : Nat := 16

/-- The longest name a client may have. -/
def maxClientNameLength : Nat := 128

/-- Whether a redirect URI may be registered (RFC 6749 §3.1.2, RFC 8252): at
most `maxRedirectUriLength` characters, an absolute URI with no fragment, and `http` only for the loopback interface.  A
private-use scheme (`com.example.app:/callback`) is accepted for native
clients; the schemes a browser runs or renders in place rather than
navigating to (`javascript`, `data`, `vbscript`, `file`, `blob`) are not. -/
def validRedirectUri (uri : String) : Bool :=
  let scheme := (uri.splitOn ":").headD ""
  uri.length ≤ maxRedirectUriLength && !uri.contains '#' && !uri.any Char.isWhitespace && uri.contains ':' && !scheme.isEmpty &&
    scheme.all (fun c => c.isAlphanum || c == '+' || c == '-' || c == '.') &&
    (scheme.front.isAlpha) &&
    !["javascript", "data", "vbscript", "file", "blob"].contains scheme.toLower &&
    (scheme != "http" ||
      (uriHost uri).any fun h => h == "localhost" || h == "127.0.0.1" || h == "[::1]") &&
    (scheme != "https" || (uriHost uri).any (!·.isEmpty))

/-- What is wrong with a client's name, redirect URIs, post-logout addresses
and scopes, if anything: the name must be at most `maxClientNameLength`
characters with only printable ones (`Text.printable`); it needs at least one
redirect URI and at most `maxRedirectUris` of each kind, each of them
acceptable (`validRedirectUri`); and the scopes must include `openid` and be
all ones pyle knows (`scopesSupported`). -/
def clientProblem (name : String) (redirectUris postLogout scopes : List String) :
    Option String :=
  if name.length > maxClientNameLength then
    some s!"a client's name has at most {maxClientNameLength} characters (this one has \
      {name.length})"
  else if !name.all Text.printable then
    some "a client's name has no control or formatting characters"
  else if redirectUris.isEmpty then some "a client needs at least one redirect URI"
  else if redirectUris.length > maxRedirectUris || postLogout.length > maxRedirectUris then
    some s!"a client has at most {maxRedirectUris} redirect URIs and as many post-logout URIs \
      (this one has {redirectUris.length} and {postLogout.length})"
  else match (redirectUris ++ postLogout).find? (!validRedirectUri ·) with
  | some u => some s!"'{Text.clean 80 u}' is not an acceptable redirect URI (absolute, at most \
      {maxRedirectUriLength} characters, no fragment, http only for the loopback)"
  | none => match scopes.find? (!scopesSupported.contains ·) with
    | some s => some s!"'{s}' is not a scope pyle knows (it knows \
        {", ".intercalate scopesSupported})"
    | none => if scopes.contains "openid" then none else some "a client's scopes include openid"

end Oidc
end Pyle
