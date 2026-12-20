import PyleTests.ClientGroups

/-!
# Clients declared in the configuration

The configuration's `clients` are read and checked by the rules every client
is registered by (`Config.declaredClient`); reconciling
(`Oidc.reconcileClients`) creates, changes, leaves alone, marks undeclared or
— with `exclusiveClients` — removes clients, in one transaction, auditing
what changed and never a secret; a secret file's new content is a new
secret; and a declared client is read-only on the administration pages.
-/

namespace PyleTests

open Pyle Pyle.Http Pyle.Oidc Pyle.Store
open Lean (Json toJson)

/-- A configuration with these `clients`, parsed, relative paths against
`/etc/pyle`. -/
def withClients (clients : String) (extra : String := "") : Except String Config :=
  match Json.parse ("{\"issuer\": \"https://auth.example.org\", \"rpId\": \"auth.example.org\", \
      \"origins\": [\"https://auth.example.org\"]" ++ extra ++ ", \"clients\": " ++ clients ++
      "}") with
  | .ok j => Config.ofJson j "/etc/pyle"
  | .error e => .error s!"not JSON: {e}"

/-- Whether reading `clients` fails with a message containing `part`. -/
def refusedWith (clients part : String) (extra : String := "") : Bool :=
  match withClients clients extra with
  | .error e => containsStr e part
  | .ok _ => false

/-- A secret hash, in hexadecimal: the SHA-256 of `"a"` repeated. -/
def hashOf (secret : String) : String := secretHashHex secret

/-- Reading and checking `clients`. -/
def declaredParseTests : IO Unit := do
  group "declared clients: reading the configuration"
  let full := withClients <|
    "{\"files\": {\"name\": \"Files\", \"redirectUris\": [\"https://files.example.org/cb\"], \
      \"postLogoutUris\": [\"https://files.example.org/\"], \
      \"scopes\": [\"openid\", \"email\", \"groups\"], \"rs256\": true, \"minAcr\": \"phr\", \
      \"requireGroups\": [\"sftp\", \"admin\", \"sftp\"], \"secretFile\": \"secrets/files\"}, \
      \"tv\": {\"name\": \"TV\", \"redirectUris\": [\"http://127.0.0.1/cb\"], \"public\": true}, \
      \"zulip\": {\"name\": \"Zulip\", \"redirectUris\": [\"https://chat.example.org/cb\"], \
      \"secretHash\": \"" ++ (hashOf (String.ofList (List.replicate 40 'z'))).toUpper ++ "\"}}"
  match full with
  | .error e => check "a configuration with every field reads" false e
  | .ok c =>
    checkEq "every client is read" (c.clients.map (·.id)) ["files", "tv", "zulip"]
    let some files := c.clients.find? (·.id == "files") | check "files" false
    checkEq "with its fields" (files.name, files.redirectUris, files.postLogoutUris, files.scopes,
        files.rs256, files.minAcr)
      ("Files", ["https://files.example.org/cb"], ["https://files.example.org/"],
        ["openid", "email", "groups"], true, Acr.phr)
    checkEq "the groups once each" files.requiredGroups ["sftp", "admin"]
    check "a secret file relative to the configuration's directory"
      (files.secret == .file ("/etc/pyle" / "secrets/files"))
    let some tv := c.clients.find? (·.id == "tv") | check "tv" false
    check "a public client has no secret" (tv.isPublic && tv.secret == .none)
    checkEq "and the default scopes" tv.scopes defaultScopes
    let some zulip := c.clients.find? (·.id == "zulip") | check "zulip" false
    check "a secret hash, in lower case"
      (zulip.secret == .hash (hashOf (String.ofList (List.replicate 40 'z'))))
    checkEq "not exclusive by default" c.exclusiveClients false
  check "no clients by default" (match withClients "{}" with
    | .ok c => c.clients.isEmpty | .error _ => false)
  check "exclusiveClients is read" (match withClients "{}" ", \"exclusiveClients\": true" with
    | .ok c => c.exclusiveClients | .error _ => false)
  check "exclusiveClients must be true or false"
    (refusedWith "{}" "'exclusiveClients' must be true or false" ", \"exclusiveClients\": 1")
  let ok := "\"name\": \"A\", \"redirectUris\": [\"https://a.example/cb\"], \"public\": true"
  check "clients must be an object" (refusedWith "[]" "'clients' must be an object")
  check "a client must be an object" (refusedWith "{\"a\": 1}" "must be an object")
  check "a client id is checked" (refusedWith ("{\"a b\": {" ++ ok ++ "}}") "is not a client id")
  check "an unknown key is refused"
    (refusedWith ("{\"a\": {" ++ ok ++ ", \"redirectUri\": []}}") "'redirectUri' is not a key")
  check "a name is required"
    (refusedWith "{\"a\": {\"redirectUris\": [\"https://a.example/cb\"], \"public\": true}}"
      "needs a 'name'")
  check "redirect URIs are required"
    (refusedWith "{\"a\": {\"name\": \"A\", \"public\": true}}" "needs 'redirectUris'")
  check "at least one" (refusedWith "{\"a\": {\"name\": \"A\", \"redirectUris\": [], \
    \"public\": true}}" "at least one redirect URI")
  check "a redirect URI is checked as at registration"
    (refusedWith "{\"a\": {\"name\": \"A\", \"redirectUris\": [\"http://a.example/cb\"], \
      \"public\": true}}" "not an acceptable redirect URI")
  check "and a post-logout URI"
    (refusedWith ("{\"a\": {" ++ ok ++ ", \"postLogoutUris\": [\"https://a.example/#x\"]}}")
      "not an acceptable redirect URI")
  check "an unknown scope is refused"
    (refusedWith ("{\"a\": {" ++ ok ++ ", \"scopes\": [\"openid\", \"emails\"]}}")
      "'emails' is not a scope")
  check "scopes include openid"
    (refusedWith ("{\"a\": {" ++ ok ++ ", \"scopes\": [\"profile\"]}}") "include openid")
  check "a level is checked"
    (refusedWith ("{\"a\": {" ++ ok ++ ", \"minAcr\": \"high\"}}") "must be a level")
  check "a group name is checked"
    (refusedWith ("{\"a\": {" ++ ok ++ ", \"requireGroups\": [\"a,b\"]}}") "is not a group name")
  check "a field's type is checked"
    (refusedWith ("{\"a\": {" ++ ok ++ ", \"rs256\": \"yes\"}}") "'rs256' of the client 'a'")
  let conf := "\"name\": \"A\", \"redirectUris\": [\"https://a.example/cb\"]"
  check "a confidential client needs a secret"
    (refusedWith ("{\"a\": {" ++ conf ++ "}}") "needs 'secretFile' or 'secretHash'")
  check "but not two"
    (refusedWith ("{\"a\": {" ++ conf ++ ", \"secretFile\": \"s\", \"secretHash\": \"" ++
      hashOf "x" ++ "\"}}") "both 'secretFile' and 'secretHash'")
  check "a public client has none"
    (refusedWith ("{\"a\": {" ++ ok ++ ", \"secretFile\": \"s\"}}") "is public")
  check "a secret hash is a SHA-256"
    (refusedWith ("{\"a\": {" ++ conf ++ ", \"secretHash\": \"abc\"}}") "is not a SHA-256")
  check "in hexadecimal"
    (refusedWith ("{\"a\": {" ++ conf ++ ", \"secretHash\": \"" ++
      String.ofList (List.replicate 64 'g') ++ "\"}}") "is not a SHA-256")
  checkEq "the hash of a secret is its SHA-256 in hexadecimal" (secretHashHex "abc")
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

/-- `clients` naming a file. -/
def declaredFileTests : IO Unit := IO.FS.withTempDir fun dir => do
  group "declared clients: a clients file"
  IO.FS.writeFile (dir / "clients.json")
    "{\"tv\": {\"name\": \"TV\", \"redirectUris\": [\"http://127.0.0.1/cb\"], \"public\": true}}"
  let base := "{\"issuer\": \"https://auth.example.org\", \"rpId\": \"auth.example.org\", \
    \"origins\": [\"https://auth.example.org\"], \"clients\": "
  IO.FS.writeFile (dir / "pyle.json") (base ++ "\"clients.json\"}")
  let c ← Config.load (dir / "pyle.json")
  checkEq "the clients come from the file it names" (c.clients.map (·.id)) ["tv"]
  IO.FS.writeFile (dir / "bad.json") (base ++ "\"missing.json\"}")
  check "a missing file is an error" (← throws (Config.load (dir / "bad.json")))
  IO.FS.writeFile (dir / "list.json") "[]"
  IO.FS.writeFile (dir / "bad2.json") (base ++ "\"list.json\"}")
  check "and so is one that holds no object" (← throws (Config.load (dir / "bad2.json")))

/-- The entries reconciling wrote. -/
def configEntries (ctx : Ctx) : IO (List (String × String)) :=
  return (← Audit.entries ctx.store).toList.filterMap fun e =>
    if e.clientAddress == "config" then some (e.event, e.detail) else none

/-- A confidential declared client whose secret is in `file`. -/
def filesClient (file : System.FilePath) : DeclaredClient :=
  { id := "files", name := "Files", redirectUris := ["https://files.example.org/cb"],
    requiredGroups := ["sftp"], secret := .file file }

/-- Reconciling: create, leave alone, change, rotate, undeclare, remove. -/
def reconcileTests : IO Unit := withCtx fun ctx _ => IO.FS.withTempDir fun dir => do
  group "declared clients: reconciling"
  let secret1 := "first-secret-that-is-long-enough-0123456789"
  let secret2 := "second-secret-that-is-long-enough-0123456789"
  let zulipSecret := "zulip-secret-that-is-long-enough-0123456789"
  IO.FS.writeFile (dir / "files.secret") (secret1 ++ "\n")
  let zulip : DeclaredClient :=
    { id := "zulip", name := "Zulip", redirectUris := ["https://chat.example.org/cb"],
      scopes := ["openid", "email"], rs256 := true, secret := .hash (secretHashHex zulipSecret) }
  let tv : DeclaredClient :=
    { id := "tv", name := "TV", redirectUris := ["http://127.0.0.1/cb"], minAcr := .phr }
  -- A client registered by hand before.
  discard <| registerClient ctx.store "manual" "Manual" ["https://m.example/cb"] [] true {} 1
  let config := { ctx.config with clients := [filesClient (dir / "files.secret"), zulip, tv] }
  let recs ← reconcileClients ctx.store config 10
  checkEq "the first start registers every declared client" (recs.map (·.event.toString))
    ["client-added", "client-added", "client-added"]
  let some files ← ctx.store.findClient "files" | check "files exists" false
  check "with the secret file's secret, without the newline"
    (files.secretHash == some (tokenHash secret1))
  checkEq "and its groups" ((← ctx.store.clientSettings "files").map (·.requiredGroups))
    (some ["sftp"])
  let some z ← ctx.store.findClient "zulip" | check "zulip exists" false
  check "a hash-only client gets the hash" (z.secretHash == some (tokenHash zulipSecret))
  checkEq "and its settings" ((← ctx.store.clientSettings "zulip").map fun s => s.idTokenAlg)
    (some "RS256")
  let some t ← ctx.store.findClient "tv" | check "tv exists" false
  check "a public client has no secret" t.secretHash.isNone
  checkEq "and its level" ((← ctx.store.clientSettings "tv").map (·.minAcr)) (some Acr.phr)
  check "all three are marked declared" ((← ["files", "zulip", "tv"].allM ctx.store.clientDeclared))
  check "the hand-registered client stays, undeclared"
    ((← ctx.store.findClient "manual").isSome && !(← ctx.store.clientDeclared "manual"))
  let entries ← configEntries ctx
  checkEq "each registration is audited, from config" entries.length 3
  check "saying what it is" (entries.any fun (e, d) => e == "client-added" &&
    d.startsWith "client files: registered from the configuration, confidential" &&
    containsStr d "required groups: sftp")
  -- Nothing changed: nothing done.
  checkEq "a second start with the same configuration changes nothing"
    (← reconcileClients ctx.store config 20).length 0
  checkEq "and records nothing" (← configEntries ctx).length 3
  -- A change.
  let tv2 := { tv with name := "Television", scopes := ["openid", "profile"],
                       postLogoutUris := ["http://127.0.0.1/bye"] }
  IO.FS.writeFile (dir / "files.secret") secret2
  let config := { config with clients := [filesClient (dir / "files.secret"), zulip, tv2] }
  let recs ← reconcileClients ctx.store config 30
  checkEq "a changed configuration changes the clients that differ"
    (recs.map (·.event.toString)) ["client-changed", "client-changed"]
  let some files' ← ctx.store.findClient "files" | check "files exists" false
  check "a secret file's new content is a new secret"
    (files'.secretHash == some (tokenHash secret2))
  checkEq "keeping when it was registered" files'.created files.created
  let some t' ← ctx.store.findClient "tv" | check "tv exists" false
  checkEq "the changed fields are changed" (t'.name, t'.scopes,
      (← ctx.store.clientSettings "tv").map (·.postLogoutRedirectUris))
    ("Television", ["openid", "profile"], some ["http://127.0.0.1/bye"])
  check "the rotation is audited without the secret" ((← configEntries ctx).any fun (_, d) =>
    d == "client files: from the configuration: secret replaced")
  check "a change names the old and the new" ((← configEntries ctx).any fun (_, d) =>
    d.startsWith "client tv: from the configuration: name: \"TV\" -> \"Television\"")
  let all ← Audit.entries ctx.store
  check "no entry contains a secret" (all.all fun e =>
    [secret1, secret2, zulipSecret].all fun s => !containsStr e.detail s)
  -- A public client made confidential, and the other way round.
  let config := { config with clients := [filesClient (dir / "files.secret"),
    { zulip with secret := .none }, { tv2 with secret := .hash (secretHashHex zulipSecret) }] }
  discard <| reconcileClients ctx.store config 40
  check "a client made public loses its secret" ((← ctx.store.findClient "zulip").any
    (·.secretHash.isNone))
  check "a client made confidential gets one" ((← ctx.store.findClient "tv").any
    (·.secretHash == some (tokenHash zulipSecret)))
  -- No longer declared.
  let config := { config with clients := [filesClient (dir / "files.secret")] }
  let recs ← reconcileClients ctx.store config 50
  checkEq "a client taken out of the configuration stays, marked undeclared"
    (recs.map (·.detail.startsWith "client tv: no longer declared") |>.filter id |>.length,
      (← ctx.store.findClient "tv").isSome, ← ctx.store.clientDeclared "tv")
    (1, true, false)
  -- A failure changes nothing.
  IO.FS.writeFile (dir / "files.secret") "short"
  let bad := { config with clients := [filesClient (dir / "files.secret"),
    { tv with id := "new" }] }
  check "a secret file with a short secret stops the start"
    (← throws (reconcileClients ctx.store bad 60))
  check "and changes nothing" ((← ctx.store.findClient "new").isNone)
  let missing := { config with clients := [filesClient (dir / "nope"), { tv with id := "new" }] }
  check "so does a missing secret file" (← throws (reconcileClients ctx.store missing 60))
  check "which registers nothing either" ((← ctx.store.findClient "new").isNone)
  IO.FS.writeFile (dir / "files.secret") (secret2 ++ "\n")
  -- Exclusive.
  let before := (← configEntries ctx).length
  let recs ← reconcileClients ctx.store { config with exclusiveClients := true } 70
  checkEq "exclusiveClients removes every undeclared client" (recs.map (·.event.toString))
    ["client-removed", "client-removed", "client-removed"]
  checkEq "leaving only the declared ones" ((← ctx.store.listClients).toList.map (·.id))
    ["files"]
  check "audited" ((← configEntries ctx).length == before + 3 &&
    (← configEntries ctx).any fun (e, d) => e == "client-removed" &&
      d.startsWith "client manual: removed")
  checkEq "the audit chain is whole" ((← Audit.verify ctx.store).toOption.isSome) true

/-- A declared client is read-only on the administration pages. -/
def declaredAdminTests : IO Unit := withCtx fun ctx _ => IO.FS.withTempDir fun dir => do
  group "declared clients: read-only"
  let root ← ctx.store.addUser "root" ["admin"] 1
  let (rid, _) ← sessionFor ctx root
  IO.FS.writeFile (dir / "s") "a-secret-that-is-long-enough-for-pyle-0123"
  let ctx := { ctx with config := { ctx.config with clients := [filesClient (dir / "s")] } }
  discard <| reconcileClients ctx.store ctx.config 5
  discard <| registerClient ctx.store "manual" "Manual" ["https://m.example/cb"] [] true {} 1
  check "isDeclared says so" ((← isDeclared ctx.store ctx.config "files") &&
    !(← isDeclared ctx.store ctx.config "manual"))
  let u ← adminPost ctx "/admin/clients/update" [("id", "files"), ("name", "Other")] rid
  checkEq "changing it is refused" u.status.toCode 409
  check "saying it is declared in the configuration"
    (containsStr u.bodyText "declared in the configuration file")
  checkEq "and nothing changes" ((← ctx.store.findClient "files").map (·.name)) (some "Files")
  let r ← adminPost ctx "/admin/clients/remove" [("id", "files"), ("confirm", "files")] rid
  checkEq "removing it is refused" r.status.toCode 409
  check "and it stays" ((← ctx.store.findClient "files").isSome)
  let a ← adminPost ctx "/admin/clients/add" [("id", "files"),
    ("redirectUris", toJson ["https://x.example/cb"])] rid
  checkEq "registering it again is refused" a.status.toCode 409
  check "as declared" (containsStr a.bodyText "client_declared")
  -- Declared but not yet reconciled: the configuration alone counts.
  let ctx2 := { ctx with config := { ctx.config with clients := ctx.config.clients ++
    [{ id := "later", name := "Later", redirectUris := ["https://l.example/cb"] }] } }
  checkEq "an id declared but not yet registered is refused too"
    (← adminPost ctx2 "/admin/clients/add" [("id", "later"),
      ("redirectUris", toJson ["https://l.example/cb"])] rid).status.toCode 409
  let m ← adminPost ctx "/admin/clients/update" [("id", "manual"), ("name", "Mine")] rid
  checkEq "a client registered by hand can still be changed" m.status.toCode 204
  let list ← getPage ctx "/admin/clients" rid
  check "the list says where each client is declared" (containsStr list.bodyText
    "<td>configuration</td>" && containsStr list.bodyText "<td>by hand</td>")
  let page ← getPage ctx "/admin/clients/files" rid
  check "its page says it is declared" (containsStr page.bodyText "id=\"client-declared\"")
  check "and offers no form" (!containsStr page.bodyText "id=\"client-save\"" &&
    !containsStr page.bodyText "id=\"client-remove\"")
  check "a hand-registered client's page does"
    (containsStr (← getPage ctx "/admin/clients/manual" rid).bodyText "id=\"client-save\"")

/-- Migration 11 brings a version-10 database forward with every client
undeclared. -/
def declaredMigrationTests : IO Unit := IO.FS.withTempDir fun dir => do
  group "declared clients: migration 11"
  let s ← Store.openFile (dir / "old.db")
  s.run fun c => do
    discard <| currentVersion c
    for m in migrations.take 10 do
      for st in m.statements do discard <| exec c st
      discard <| exec c
        "INSERT INTO schema_version (version, description, applied) VALUES (?, ?, ?)"
        #[m.version, m.description, (1 : Nat)]
    discard <| exec c
      "INSERT INTO clients (id, name, secret_hash, redirect_uris, scopes, created) \
        VALUES ('old', 'Old', NULL, '[\"https://old.example/cb\"]', '[\"openid\"]', 5)"
  checkEq "the database is at version 10" (← s.version) 10
  s.migrate 2
  checkEq "and is brought forward" (← s.version) schemaVersion
  check "its client is there, undeclared" ((← s.findClient "old").isSome &&
    !(← s.clientDeclared "old"))

/-- The declared-client tests. -/
def declaredClientTests : IO Unit := do
  declaredParseTests
  declaredFileTests
  reconcileTests
  declaredAdminTests
  declaredMigrationTests

end PyleTests
