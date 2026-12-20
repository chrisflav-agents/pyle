import PyleTests.Admin

/-!
# Clients restricted to groups

A client that requires groups (`ClientSettings.requiredGroups`) admits only
accounts in one of them: at `/authorize`, signed in already or not, at the
code exchange, on refresh — whose family is revoked once the account has left
the groups — and through the device grant.  Its groups change without its
secret, from `Oidc.setRequiredGroups` and the administration pages, and a
database from before the setting leaves every client admitting everyone.
-/

namespace PyleTests

open Pyle Pyle.Http Pyle.Oidc Pyle.Store
open Lean (Json toJson)

/-- The redirect URI of the restricted test client. -/
def chatRedirect : String := "https://chat.example.org/cb"

/-- Register `chat`, a confidential client admitting members of `zulip` or
`chat`.  Its secret. -/
def addChat (ctx : Ctx) : IO String := do
  let some secret ← registerClient ctx.store "chat" "Chat" [chatRedirect] [] false
      { requiredGroups := ["zulip", "chat", "zulip"] } 1
    | throw (.userError "no secret")
  return secret

/-- Whether a family has been revoked, rather than merely used up. -/
def familyRevoked (ctx : Ctx) (family : ByteArray) : IO Bool := ctx.store.run fun c => do
  return (← queryOne c "SELECT 1 FROM revoked_families WHERE family = ?" #[family]
    (colInt · 0)).isSome

/-- The `client-access-denied` entries, as (account, detail). -/
def accessDenials (ctx : Ctx) : IO (List (Option String × String)) :=
  return (← Audit.entries ctx.store).toList.filterMap fun e =>
    if e.event == "client-access-denied" && e.outcome == "refused" then
      some (e.userName, e.detail) else none

/-- The rule itself. -/
def admitsTests : IO Unit := do
  group "client groups: the rule"
  check "no groups admits every account" (admits {} [] && admits {} ["x"])
  check "one group of several is enough" (admits { requiredGroups := ["a", "b"] } ["c", "b"])
  check "none of them is not" (!admits { requiredGroups := ["a", "b"] } ["c"] &&
    !admits { requiredGroups := ["a"] } [])
  check "names are compared exactly" (!admits { requiredGroups := ["zulip"] } ["Zulip"])

/-- At `/authorize` and `/token`. -/
def clientGroupFlowTests : IO Unit := withCtx fun ctx _ => do
  group "client groups: authorize and token"
  let alice ← ctx.store.addUser "alice" ["zulip"] 1
  let bob ← ctx.store.addUser "bob" ["staff"] 1
  let (appSecret, _) ← addClients ctx
  let secret ← addChat ctx
  checkEq "the groups are stored once each, in order"
    ((← ctx.store.clientSettings "chat").map (·.requiredGroups)) (some ["zulip", "chat"])
  check "a bad group name is refused at registration"
    (← throws (registerClient ctx.store "odd" "Odd" [chatRedirect] [] false
      { requiredGroups := ["a b"] } 1))
  check "and registers nothing" ((← ctx.store.findClient "odd").isNone)
  let url := authorizeUrl "chat" (redirect := chatRedirect)
  -- A member.
  let aliceCookie ← signedIn ctx alice
  let r ← get ctx url aliceCookie
  check "a member gets a code" ((param (location r) "code").isSome)
  let aliceCode := (param (location r) "code").getD ""
  let t ← exchange ctx aliceCode secret "chat" (redirect := chatRedirect)
  checkEq "which exchanges" t.status.toCode 200
  let refresh := (jsonStr t "refresh_token").getD ""
  -- Someone else.
  let bobCookie ← signedIn ctx bob
  let r ← get ctx url bobCookie
  checkEq "an account in none of the groups is sent back to the client" r.status.toCode 303
  check "to its redirect URI" ((location r).startsWith (chatRedirect ++ "?"))
  checkEq "with access_denied" (param (location r) "error") (some "access_denied")
  checkEq "and the state" (param (location r) "state") (some "st4te")
  checkEq "and iss" (param (location r) "iss") (some issuer)
  checkEq "and no code" (param (location r) "code") none
  check "naming no group" (!containsStr (location r) "zulip" &&
    !containsStr (location r) "staff")
  checkEq "the refusal is audited, with the account, the client and the step"
    ((← accessDenials ctx).map (·.1)) [some "bob"]
  check "and the groups, for the administrators"
    ((← accessDenials ctx).any fun (_, d) =>
      d == "client chat: authorize: the account is in none of the groups it requires \
        (zulip, chat)")
  let r ← get ctx (authorizeUrl "chat" [("prompt", "none")] (redirect := chatRedirect)) bobCookie
  checkEq "prompt=none is refused the same way" (param (location r) "error")
    (some "access_denied")
  let r ← get ctx url
  check "without a session the browser still signs in first"
    ((location r).startsWith "/signin?")
  let r ← get ctx (authorizeUrl "app") bobCookie
  check "a client without groups admits bob" ((param (location r) "code").isSome)
  -- Bob joins.
  discard <| ctx.store.setUserGroups bob.id ["staff", "chat"]
  let r ← get ctx url bobCookie
  check "once in one of the groups, bob gets a code, with the same session"
    ((param (location r) "code").isSome)
  -- A code issued to a member who leaves before the exchange.
  let code := (param (location (← get ctx url bobCookie)) "code").getD ""
  discard <| ctx.store.setUserGroups bob.id ["staff"]
  let t ← exchange ctx code secret "chat" (redirect := chatRedirect)
  checkEq "a code exchanged after leaving the groups is refused" (jsonStr t "error")
    (some "invalid_grant")
  checkEq "with the same words" (jsonStr t "error_description") (some notAdmittedDescription)
  -- Refresh after leaving.
  let t ← postForm ctx "/token" [("grant_type", "refresh_token"), ("refresh_token", refresh)]
    (basic "chat" secret)
  checkEq "a member's refresh works" t.status.toCode 200
  let refresh := (jsonStr t "refresh_token").getD ""
  discard <| ctx.store.setUserGroups alice.id ["staff"]
  let t ← postForm ctx "/token" [("grant_type", "refresh_token"), ("refresh_token", refresh)]
    (basic "chat" secret)
  checkEq "after leaving the groups, refresh is refused" (jsonStr t "error")
    (some "invalid_grant")
  check "and the family is revoked" (← familyRevoked ctx (familyOfCode (tokenHash aliceCode)))
  check "audited as a refusal on refresh" ((← accessDenials ctx).any fun (u, d) =>
    u == some "alice" && d.startsWith "client chat: refresh:")
  discard <| ctx.store.setUserGroups alice.id ["zulip"]
  check "joining again does not bring the family back" ((← postForm ctx "/token"
    [("grant_type", "refresh_token"), ("refresh_token", refresh)]
    (basic "chat" secret)).status.toCode != 200)
  -- Other clients are not touched.
  let t ← exchange ctx (← obtainCode ctx bobCookie) appSecret
  checkEq "bob still signs in to app" t.status.toCode 200

/-- Through the device grant. -/
def clientGroupDeviceTests : IO Unit := withCtx fun ctx clock => do
  group "client groups: device grant"
  let alice ← ctx.store.addUser "alice" ["zulip"] 1
  let bob ← ctx.store.addUser "bob" [] 1
  discard <| addClients ctx
  check "the public client cli is restricted" (← setRequiredGroups ctx.store "cli" ["zulip"])
  -- Bob is not offered the client.
  let r ← deviceCodes ctx
  let dc := (jsonStr r "device_code").getD ""
  let uc := (jsonStr r "user_code").getD ""
  let bobCookie ← signedIn ctx bob
  let page ← get ctx s!"/device?{queryString [("user_code", uc)]}" bobCookie
  checkEq "the approval page refuses an account in none of the groups" page.status.toCode 403
  check "saying so, without a decision to make" (containsStr page.bodyText "may not use" &&
    !containsStr page.bodyText "value=\"approve\"")
  let r ← postForm ctx "/device" [("user_code", uc), ("decision", "approve")] sameOrigin
    (cookie := some bobCookie)
  checkEq "an approval posted anyway is refused" r.status.toCode 403
  clock.modify (· + ctx.config.devicePollSeconds)
  checkEq "and recorded as a denial" (jsonStr (← pollDevice ctx dc) "error")
    (some "access_denied")
  check "audited" ((← accessDenials ctx).any fun (u, d) =>
    u == some "bob" && d.startsWith "client cli: device approval:")
  -- Alice approves, then leaves before the device polls.
  let r ← deviceCodes ctx
  let dc := (jsonStr r "device_code").getD ""
  let uc := (jsonStr r "user_code").getD ""
  let aliceCookie ← signedIn ctx alice
  let r ← postForm ctx "/device" [("user_code", uc), ("decision", "approve")] sameOrigin
    (cookie := some aliceCookie)
  checkEq "a member approves" r.status.toCode 200
  discard <| ctx.store.setUserGroups alice.id []
  clock.modify (· + ctx.config.devicePollSeconds)
  let t ← pollDevice ctx dc
  checkEq "the poll after she left is refused" (jsonStr t "error") (some "access_denied")
  check "with no tokens" (jsonStr t "access_token").isNone
  -- A member through to the tokens.
  discard <| ctx.store.setUserGroups alice.id ["zulip"]
  let r ← deviceCodes ctx
  let dc := (jsonStr r "device_code").getD ""
  let uc := (jsonStr r "user_code").getD ""
  discard <| postForm ctx "/device" [("user_code", uc), ("decision", "approve")] sameOrigin
    (cookie := some aliceCookie)
  clock.modify (· + ctx.config.devicePollSeconds)
  checkEq "a member's device gets its tokens" (← pollDevice ctx dc).status.toCode 200

/-- Changing the groups, from code and from the administration pages, and
what the pages show. -/
def clientGroupAdminTests : IO Unit := withCtx fun ctx _ => do
  group "client groups: administration"
  let root ← ctx.store.addUser "root" ["admin"] 1
  let (rid, _) ← sessionFor ctx root
  let secret ← addChat ctx
  let some before ← ctx.store.findClient "chat" | check "chat" false
  check "setRequiredGroups clears them" (← setRequiredGroups ctx.store "chat" [])
  checkEq "to none" ((← ctx.store.clientSettings "chat").map (·.requiredGroups)) (some [])
  check "and sets them again" (← setRequiredGroups ctx.store "chat" ["zulip", "zulip"])
  checkEq "once each" ((← ctx.store.clientSettings "chat").map (·.requiredGroups))
    (some ["zulip"])
  check "a bad name is refused" (← throws (setRequiredGroups ctx.store "chat" ["a,b"]))
  checkEq "and changes nothing" ((← ctx.store.clientSettings "chat").map (·.requiredGroups))
    (some ["zulip"])
  checkEq "an unknown client is false" (← setRequiredGroups ctx.store "nope" ["x"]) false
  let some after ← ctx.store.findClient "chat" | check "chat" false
  check "the secret stays" (after.secretHash == before.secretHash &&
    after.secretHash == some (tokenHash secret))
  -- The administration endpoint.
  let u ← adminPost ctx "/admin/clients/update" [("id", "chat"),
    ("requiredGroups", toJson ["zulip", "ops"])] rid
  checkEq "the pages change the groups" u.status.toCode 204
  let some c ← ctx.store.findClient "chat" | check "chat" false
  let st := (← ctx.store.clientSettings "chat").getD {}
  checkEq "to those given, the rest as it was" (st.requiredGroups, c.name, c.redirectUris)
    (["zulip", "ops"], "Chat", [chatRedirect])
  check "keeping the secret" (c.secretHash == before.secretHash)
  check "audited with the old and the new" (← audited ctx "root" "client-changed" "success"
    "client chat: required groups: zulip -> zulip ops")
  let u ← adminPost ctx "/admin/clients/update" [("id", "chat"), ("name", "Chat!")] rid
  checkEq "a change that leaves them out" u.status.toCode 204
  checkEq "keeps them" ((← ctx.store.clientSettings "chat").map (·.requiredGroups))
    (some ["zulip", "ops"])
  let bad ← adminPost ctx "/admin/clients/update" [("id", "chat"), ("name", "Other"),
    ("requiredGroups", toJson ["no good"])] rid
  checkEq "a bad group name is refused" bad.status.toCode 400
  checkEq "before anything is written" ((← ctx.store.findClient "chat").map (·.name))
    (some "Chat!")
  -- The views.
  let list ← getPage ctx "/admin/clients" rid
  check "the list says whom it admits" (containsStr list.bodyText "members of zulip, ops")
  check "and the page" (containsStr (← getPage ctx "/admin/clients/chat" rid).bodyText
    "admits members of zulip, ops")
  check "with the groups in the field" (containsStr (← getPage ctx "/admin/clients/chat" rid).bodyText
    "id=\"edit-required-groups\" value=\"zulip, ops\"")
  let u ← adminPost ctx "/admin/clients/update" [("id", "chat"),
    ("requiredGroups", toJson ([] : List String))] rid
  checkEq "an empty list" u.status.toCode 204
  checkEq "admits everyone" ((← ctx.store.clientSettings "chat").map (·.requiredGroups))
    (some [])
  check "which the list says" (containsStr (← getPage ctx "/admin/clients" rid).bodyText
    "<td>everyone</td>")
  -- Registering with groups.
  let r ← adminPost ctx "/admin/clients/add" [("id", "files"),
    ("redirectUris", toJson ["https://files.example.org/cb"]),
    ("requiredGroups", toJson ["sftp"])] rid
  checkEq "a client is registered with groups" r.status.toCode 201
  checkEq "which are stored" ((← ctx.store.clientSettings "files").map (·.requiredGroups))
    (some ["sftp"])
  check "and audited" (← audited ctx "root" "client-added" "success" "client files: registered")
  check "naming them" ((← auditBy ctx "root").any fun (_, _, d) =>
    d.startsWith "client files:" && containsStr d "required groups: sftp")
  checkEq "a bad name is refused when registering too"
    (← adminPost ctx "/admin/clients/add" [("id", "x"),
      ("redirectUris", toJson ["https://x.example/"]), ("requiredGroups", toJson ["-x"])]
      rid).status.toCode 400

/-- Migration 10 brings a version-9 database forward: its clients require no
group, and so admit everyone, as before. -/
def clientGroupMigrationTests : IO Unit := IO.FS.withTempDir fun dir => do
  group "client groups: migration 10"
  let s ← Store.openFile (dir / "old.db")
  s.run fun c => do
    discard <| currentVersion c
    for m in migrations.take 9 do
      for st in m.statements do discard <| exec c st
      discard <| exec c
        "INSERT INTO schema_version (version, description, applied) VALUES (?, ?, ?)"
        #[m.version, m.description, (1 : Nat)]
    discard <| exec c
      "INSERT INTO clients (id, name, secret_hash, redirect_uris, scopes, created, min_acr) \
        VALUES ('old', 'Old', ?, '[\"https://old.example/cb\"]', '[\"openid\"]', 5, 'phr')"
      #[.blob (ByteArray.mk #[7, 7])]
  checkEq "the database is at version 9" (← s.version) 9
  s.migrate 2
  checkEq "and is brought forward" (← s.version) schemaVersion
  let some old ← s.findClient "old" | check "the old client is still there" false
  checkEq "the client keeps its name, secret and redirect URIs"
    (old.name, old.secretHash.map (·.bytes.toList), old.redirectUris)
    ("Old", some [7, 7], ["https://old.example/cb"])
  let st := (← s.clientSettings "old").getD {}
  checkEq "and its settings, requiring no group" (st.minAcr, st.requiredGroups) (Acr.phr, [])
  check "so it admits every account" (admits st [])

/-- The client-group tests. -/
def clientGroupTests : IO Unit := do
  admitsTests
  clientGroupFlowTests
  clientGroupDeviceTests
  clientGroupAdminTests
  clientGroupMigrationTests

end PyleTests
