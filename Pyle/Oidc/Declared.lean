import Pyle.Oidc.Client
import Pyle.Audit
import Pyle.Sys

/-!
# Clients declared in the configuration

The configuration's `clients` (`DeclaredClient`) say which OpenID
Connect clients exist and what each is registered with.  When pyle starts,
`reconcileClients` makes the database match, in one transaction:

* a declared client that is missing is registered;
* a declared client that differs is changed to match — name, kind, secret,
  ID-token algorithm, redirect and post-logout URIs, scopes, minimum level
  and required groups — keeping its grants, as `pyle client update` does;
* a declared client whose authentication changes — made public, or given a
  different secret (a `secretFile` with new content, another `secretHash`) —
  also loses its authorization codes, refresh tokens and device codes
  (`revokeGrantsIn`), so that nothing issued to whoever held the old secret
  can be redeemed without it;
* a declared client that matches is left alone, so that a start changes
  nothing and records nothing when the configuration has not changed;
* a client that is not declared stays, and is marked undeclared if it was
  declared before; with `exclusiveClients` it is removed instead, with its
  codes and tokens.

Every change is in the audit log, from `config`, saying what changed; a
secret never is, only that it was replaced.

A confidential client's secret is either a file (`secretFile`, typically
written by sops on the host) holding the secret itself, or its SHA-256
(`secretHash`), which is what the database stores.  The file is read at
start and compared by its hash with what is stored, so changing its content
rotates the secret on the next start.

Before reconciling, the start warns (`startWarnings`) about a client that
was declared and no longer is, which stays registered and usable, and about
a `secretFile` that its group or everyone may read.

A declared client is read-only elsewhere: `pyle client add`, `update` and
`remove` and the administration endpoints refuse it (`declaredMessage`),
since whatever they changed the next start would change back.
-/

namespace Pyle
namespace Oidc

open Store

/-- What `pyle client add`, `update`, `remove` and the administration pages
say when asked to change a declared client. -/
def declaredMessage (id : String) : String :=
  s!"the client '{id}' is declared in the configuration file; change it there, and restart \
    pyle"

/-- The fewest characters a secret in a `secretFile` may have: 32, which a
random secret written in base64 or hexadecimal of 24 bytes or more has. -/
def minSecretLength : Nat := 32

/-- The secret hash `secretHash` names for a secret: the SHA-256 of its UTF-8
bytes, as 64 lower-case hexadecimal digits.  What `pyle client hash-secret`
prints, and the same as `printf %s "$secret" | sha256sum`. -/
def secretHashHex (secret : String) : String :=
  LeanBiscuit.Bytes.toHex (tokenHash secret).bytes

/-- The secret in a `secretFile`, without the white space around it (a
trailing newline, say).  The error never contains the secret. -/
def readSecretFile (id : String) (path : System.FilePath) : IO String := do
  let text ← try IO.FS.readFile path
    catch e => throw (.userError s!"cannot read the secretFile of the client '{id}': {e}")
  let secret := text.trimAscii.toString
  if secret.length < minSecretLength then
    throw (.userError s!"the secretFile of the client '{id}' ({path}) holds fewer than \
      {minSecretLength} characters; write a longer random secret")
  if secret.any fun c => c.isWhitespace || c.toNat < 32 then
    throw (.userError s!"the secretFile of the client '{id}' ({path}) holds white space or \
      control characters inside the secret")
  return secret

/-- A declared client's secret, as the database stores it: `none` for a
public client, and otherwise the hash of the file's secret or the hash
given. -/
def declaredSecretHash (d : DeclaredClient) : IO (Option SecretHash) := do
  match d.secret with
  | .none => return none
  | .file path => return some (tokenHash (← readSecretFile d.id path))
  | .hash hex =>
    match (LeanBiscuit.Bytes.ofHex? hex).filter (·.size == 32) with
    | some b => return some (.ofStored b)
    | none => throw (.userError s!"the secretHash of the client '{d.id}' is not a SHA-256")

/-- A client as the database has it. -/
structure Registered where
  /-- The client. -/
  client : Client
  /-- Its settings. -/
  settings : ClientSettings
  /-- Whether it is marked declared. -/
  declared : Bool

/-- What a declared client is to be: the client row and settings it stands
for, with the secret's hash resolved. -/
structure Wanted where
  /-- The declaration. -/
  decl : DeclaredClient
  /-- The secret's hash, for a confidential client. -/
  secretHash : Option SecretHash

/-- The settings a declaration stands for. -/
def Wanted.settings (w : Wanted) : ClientSettings :=
  { idTokenAlg := if w.decl.rs256 then "RS256" else "ES256",
    postLogoutRedirectUris := w.decl.postLogoutUris, minAcr := w.decl.minAcr,
    requiredGroups := w.decl.requiredGroups }

/-- A list as the audit log shows it: `-` for none. -/
def showList (xs : List String) (sep : String := ", ") : String :=
  if xs.isEmpty then "-" else sep.intercalate xs

/-- A client's kind: confidential, with a secret, or public. -/
def kindOf (h : Option SecretHash) : String := if h.isSome then "confidential" else "public"

/-- What a declared client is registered with, in the audit log's words. -/
def Wanted.summary (w : Wanted) : String :=
  let st := w.settings
  s!"{kindOf w.secretHash}, {st.idTokenAlg}, min-acr {st.minAcr.shortName}; scopes: \
    {showList w.decl.scopes " "}; redirect URIs: {showList w.decl.redirectUris " "}; \
    post-logout URIs: {showList st.postLogoutRedirectUris " "}; required groups: \
    {showList st.requiredGroups " "}"

/-- What differs between a registered client and its declaration, in the
audit log's words, in a fixed order; empty when they match.  A secret is
never shown, only that it changed. -/
def differences (r : Registered) (w : Wanted) : List String :=
  let st := w.settings
  let c := r.client
  (if c.name != w.decl.name then [s!"name: \"{c.name}\" -> \"{w.decl.name}\""] else []) ++
  (match c.secretHash, w.secretHash with
    | none, some _ => ["made confidential, with the configured secret"]
    | some _, none => ["made public: its secret is gone"]
    | some a, some b => if a == b then [] else ["secret replaced"]
    | none, none => []) ++
  (if r.settings.idTokenAlg != st.idTokenAlg then
    [s!"ID tokens: {r.settings.idTokenAlg} -> {st.idTokenAlg}"] else []) ++
  (if c.redirectUris != w.decl.redirectUris then
    [s!"redirect URIs: {showList c.redirectUris " "} -> {showList w.decl.redirectUris " "}"]
    else []) ++
  (if r.settings.postLogoutRedirectUris != st.postLogoutRedirectUris then
    [s!"post-logout URIs: {showList r.settings.postLogoutRedirectUris " "} -> \
      {showList st.postLogoutRedirectUris " "}"] else []) ++
  (if c.scopes != w.decl.scopes then
    [s!"scopes: {showList c.scopes " "} -> {showList w.decl.scopes " "}"] else []) ++
  (if r.settings.minAcr != st.minAcr then
    [s!"min-acr: {r.settings.minAcr.shortName} -> {st.minAcr.shortName}"] else []) ++
  (if r.settings.requiredGroups != st.requiredGroups then
    [s!"required groups: {showList r.settings.requiredGroups " "} -> \
      {showList st.requiredGroups " "}"] else []) ++
  (if r.declared then [] else ["now declared in the configuration"])

/-- Whether making `r` match `w` takes away the authentication its codes and
tokens were issued under: a confidential client made public, or given another
secret.  A public client made confidential gains one, which takes nothing
away. -/
def authenticationReplaced (r : Registered) (w : Wanted) : Bool :=
  match r.client.secretHash, w.secretHash with
  | some a, some b => a != b
  | some _, none => true
  | none, _ => false

/-- One change reconciling makes. -/
inductive Change where
  /-- Register a declared client that is missing. -/
  | create (w : Wanted)
  /-- Change a registered client to match its declaration; what differs, in
  the audit log's words. -/
  | update (w : Wanted) (what : List String)
  /-- Delete a client's authorization codes, refresh tokens and device codes,
  after its authentication changed (`authenticationReplaced`). -/
  | revokeGrants (id : String)
  /-- Mark a client no longer declared, leaving it otherwise as it is. -/
  | undeclare (id : String)
  /-- Remove a client the configuration does not declare (`exclusiveClients`). -/
  | remove (id : String)

/-- The changes that make `registered` match `wanted`, in the order of the
registered clients and then of the declarations, a client's `revokeGrants`
right after its `update`: none when they already match. -/
def plan (registered : List Registered) (wanted : List Wanted) (exclusive : Bool) :
    List Change :=
  let declaredIds := wanted.map (·.decl.id)
  let others := registered.filterMap fun r =>
    if declaredIds.contains r.client.id then none
    else if exclusive then some (Change.remove r.client.id)
    else if r.declared then some (Change.undeclare r.client.id)
    else none
  let ours := wanted.flatMap fun w =>
    match registered.find? (·.client.id == w.decl.id) with
    | none => [Change.create w]
    | some r =>
      let what := differences r w
      if what.isEmpty then []
      else if authenticationReplaced r w then
        [Change.update w what, Change.revokeGrants w.decl.id]
      else [Change.update w what]
  others ++ ours

/-- What `revokeGrantsIn` removed. -/
structure Revoked where
  /-- Refresh-token families revoked. -/
  families : Nat
  /-- Authorization codes deleted. -/
  codes : Nat
  /-- Device codes deleted, pending or approved. -/
  deviceCodes : Nat
  deriving Repr, DecidableEq

/-- The audit record for a change; `revoked`, what a `revokeGrants` removed. -/
def Change.record (revoked : Revoked := ⟨0, 0, 0⟩) : Change → Audit.Record
  | .create w =>
    { event := .clientAdded, outcome := .success, clientAddress := "config",
      detail := s!"client {w.decl.id}: registered from the configuration, {w.summary}" }
  | .update w what =>
    { event := .clientChanged, outcome := .success, clientAddress := "config",
      detail := s!"client {w.decl.id}: from the configuration: {"; ".intercalate what}" }
  | .revokeGrants id =>
    { event := .clientChanged, outcome := .success, clientAddress := "config",
      detail := s!"client {id}: its authentication changed, so {revoked.codes} authorization \
        codes, {revoked.families} refresh-token families and {revoked.deviceCodes} device codes \
        issued under the old one are revoked" }
  | .undeclare id =>
    { event := .clientChanged, outcome := .success, clientAddress := "config",
      detail := s!"client {id}: no longer declared in the configuration; it stays, and may \
        be changed by hand again" }
  | .remove id =>
    { event := .clientRemoved, outcome := .success, clientAddress := "config",
      detail := s!"client {id}: removed with its codes and tokens, as the configuration \
        declares only its own clients (exclusiveClients)" }

/-- Every client in the database, with its settings and mark. -/
def registeredClients (c : SQLite) : IO (List Registered) := do
  let rows ← query c
    s!"SELECT {clientColumns}, id_token_alg, post_logout_redirect_uris, min_acr, \
      required_groups, declared FROM clients ORDER BY id" #[] fun st => do
      return { client := ← readClient st,
               settings := { idTokenAlg := ← colText st 6,
                             postLogoutRedirectUris := ← colList st 7,
                             minAcr := (Acr.ofIdentifier? (← colText st 8)).getD .mfa,
                             requiredGroups := ← colList st 9 },
               declared := (← colInt st 10) == 1 : Registered }
  return rows.toList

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

/-- Make one change on the connection; its audit record. -/
def Change.apply (c : SQLite) (now : Nat) (ch : Change) : IO Audit.Record := do
  match ch with
  | .create w => do
    let st := w.settings
    discard <| exec c
      "INSERT INTO clients (id, name, secret_hash, redirect_uris, scopes, created, id_token_alg, \
        post_logout_redirect_uris, min_acr, required_groups, declared) \
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 1)"
      #[w.decl.id, w.decl.name, Value.opt w.secretHash, encodeList w.decl.redirectUris,
        encodeList w.decl.scopes, now, st.idTokenAlg, encodeList st.postLogoutRedirectUris,
        st.minAcr.identifier, encodeList st.requiredGroups]
  | .update w _ => do
    let st := w.settings
    discard <| exec c
      "UPDATE clients SET name = ?, secret_hash = ?, redirect_uris = ?, scopes = ?, \
        id_token_alg = ?, post_logout_redirect_uris = ?, min_acr = ?, required_groups = ?, \
        declared = 1 WHERE id = ?"
      #[w.decl.name, Value.opt w.secretHash, encodeList w.decl.redirectUris,
        encodeList w.decl.scopes, st.idTokenAlg, encodeList st.postLogoutRedirectUris,
        st.minAcr.identifier, encodeList st.requiredGroups, w.decl.id]
  | .revokeGrants id => return ch.record (← revokeGrantsIn c id now)
  | .undeclare id => discard <| exec c "UPDATE clients SET declared = 0 WHERE id = ?" #[id]
  | .remove id => discard <| exec c "DELETE FROM clients WHERE id = ?" #[id]
  return ch.record

/-- Make the clients in the database match the configuration's `clients`
and `exclusiveClients`, as the module documentation describes: every secret
file read first, then the comparison, the changes and their audit entries in
one transaction, so a failure changes nothing.  The audit records written,
in order; none when everything already matched. -/
def reconcileClients (store : Store) (config : Config) (now : Nat) :
    IO (List Audit.Record) := do
  let wanted ← config.clients.mapM fun d => do
    return { decl := d, secretHash := ← declaredSecretHash d : Wanted }
  store.atomically fun c => do
    let changes := plan (← registeredClients c) wanted config.exclusiveClients
    changes.mapM fun ch => do
      let r ← ch.apply c now
      discard <| Audit.appendIn c now r
      return r

/-- Whether a file's permission bits let its group or everyone read it. -/
def readableByOthers (mode : UInt32) : Bool := mode &&& 0o044 != 0

/-- The warnings for clients `registered` that an earlier start declared and
`config` no longer does: they stay registered and usable, unless
`exclusiveClients` removes them. -/
def undeclaredWarnings (registered : List Registered) (config : Config) : List String :=
  if config.exclusiveClients then [] else
  registered.filterMap fun r =>
    if r.declared && !config.clients.any (·.id == r.client.id) then
      some s!"the client '{r.client.id}' is no longer declared in the configuration, but stays \
        registered and can still sign people in; remove it with `pyle client remove \
        {r.client.id}`, or set exclusiveClients"
    else none

/-- What to warn about when pyle starts, before `reconcileClients`: clients
taken out of the configuration that stay (`undeclaredWarnings`), and each
`secretFile` its group or everyone may read.  A secret file that cannot be
examined is left to `reconcileClients`, which stops the start. -/
def startWarnings (store : Store) (config : Config) : IO (List String) := do
  let gone := undeclaredWarnings (← store.run registeredClients) config
  let files ← config.clients.filterMapM fun d => do
    match d.secret with
    | .file path =>
      let mode ← try pure (some (← Sys.fileMode path.toString)) catch _ => pure none
      return mode.bind fun m =>
        if readableByOthers m then
          some s!"the secretFile of the client '{d.id}' ({path}) is readable by its group or \
            by everyone (mode {String.ofList (Nat.toDigits 8 m.toNat)}); make it 0600 or 0400"
        else none
    | _ => return none
  return gone ++ files

/-- Whether a client may not be changed by hand: it is declared in the
configuration, or marked declared in the database by an earlier start. -/
def isDeclared (store : Store) (config : Config) (id : String) : IO Bool := do
  return config.clients.any (·.id == id) || (← store.clientDeclared id)

end Oidc
end Pyle
