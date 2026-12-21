# pyle

*πύλη, the gate.*  kleis is the key that opens one door for one purpose; the
pylē is where you are first asked who you are.

An identity provider.  People sign in once, with a passkey or a security key,
and the services behind it learn who is asking: through OpenID Connect, through
biscuit tokens they can verify offline and narrow for an agent, or through a
reverse proxy that asks on their behalf.

> [!WARNING]
> **Experimental, LLM-generated, and not reviewed by a human.**
>
> This code is being written by an LLM (Claude). No human has read it line by
> line. It is meant to decide who may sign in to things; read it before
> trusting it with anything you would mind someone else getting into.

See [DESIGN.md](DESIGN.md) for what it does and why it is built the way it is.

## Building

```sh
lake build    # the library and `pyle`
lake test     # the test suite
```

Needs OpenSSL headers (`libssl-dev`).  The library itself is the static one the
Lean toolchain ships, so the binary needs nothing installed where it runs.

## Usage

pyle reads one JSON configuration file, named by `--config`, by
`$PYLE_CONFIG`, or `pyle.json` in the current directory:

```json
{
  "issuer": "https://auth.example.org",
  "rpId": "auth.example.org",
  "origins": ["https://auth.example.org"],
  "database": "pyle.db",
  "rootKeyFile": "root.key"
}
```

Optional keys: `host` (default `127.0.0.1`), `port` (`8420`),
`sessionIdleSeconds` (eight hours), `sessionAbsoluteSeconds` (thirty days),
`trustedProxies` (peer addresses whose `X-Forwarded-For` is believed; none by
default), `allowPasswords` (`false`: whether users may add a password as one of
two factors), `attestationRoots` (DER or PEM files of trust anchors for
`packed` attestation; none), `aaguidAllowList` (the authenticator models
that may be registered, as AAGUIDs; any by default — when set, it needs
`attestationRoots`, and only authenticators with a verified attestation chain
and a listed AAGUID can be registered — which rules out synced platform
passkeys, since those do not send attestation) and `adminGroup` (`admin`: the
group whose members may use the administration pages under `/admin`; a group
name, as below).  Relative paths are relative to the
configuration file.  Unknown keys are an error.

```sh
pyle init --config pyle.json        # create the root key (mode 0600) and the database
pyle serve --config pyle.json       # answer HTTP; put a TLS-terminating proxy in front
pyle user add alice --group admin   # create an account
pyle user add carol --email carol@example.org --display-name "Carol Smith"
pyle user set alice --email alice@example.org --display-name "Alice Liddell"
pyle user set alice --no-email --no-display-name   # clear them again
pyle user list                      # list the accounts, with addresses and display names
pyle user disable alice             # no way in any more, and her sessions and tokens end
pyle user enable alice              # and back
pyle user remove alice --yes        # delete the account and everything that is its
pyle sessions list [--user alice]   # the sessions, everyone's or one account's
pyle sessions revoke --user alice   # end one account's sessions and refresh tokens
pyle sessions revoke --all          # or everyone's
pyle root-key rotate                # replace the root key (see "If a backup leaks")
pyle root-key check                 # check the key file against the database
pyle invite bob --group staff --ttl 7d   # print a link that creates bob's account
pyle invite dan --email dan@example.org --display-name "Dan Brown"   # with both
pyle audit verify                   # check the audit log's hash chain
pyle version
```

An account may have an email address and a display name, for services that
know people by them (the `email` and `profile` scopes below).  Only an
administrator sets them — `user add`, `user set`, or an invitation, which
hands them to the account it creates — and the account page shows them
without offering to change them.  An address is trimmed and checked for its
shape (at most 254 characters, printable ASCII without spaces, one `@` with
something before it and a domain with a dot after it) and stored as given,
but two accounts cannot share one in any case: `Ann@Example.org` and
`ann@example.org` are the same address to pyle.  Addresses must be ASCII
because pyle compares them ignoring ASCII case only, while services compare
them ignoring Unicode case.  A display name is 1 to 128 characters, without
control characters, invisible formatting characters (zero-width and
bidirectional controls and the like), line separators or spaces other than
the ASCII one.  `user set` changes both in one transaction, and the audit
log records each change with the old and the new value (`email: a@x.org ->
b@x.org`); `user add` and `invite` record the address they were given.

> **Warning.**  Services such as Zulip key accounts by email address.  Taking
> an address from one account (`user set --no-email`, or a new `--email`) and
> giving it to another hands the second account everything the first had in
> those services — its messages, its rooms, its admin rights.  Change an
> address only when it is the same person's, and otherwise retire the old
> account in each service first.

Keep a copy of the root key: the secrets sealed under it cannot be read
without it.

### Ending access, disabling and removing accounts

`pyle sessions revoke --user <name>` ends every session of the account,
revokes every refresh-token family it holds — those tied to a session and
those that are not (`offline_access`, the device grant) — and withdraws the
authorization codes, approved device codes and forward-authentication codes
not yet redeemed; `--all` does it for every account.  Access tokens already
issued are biscuits that services verify offline: they live until they
expire (`accessTokenSeconds`, an hour by default), though `/userinfo` and the
kleis attestation refuse a disabled or removed account's at once.

`pyle user disable <name>` does the same and marks the account disabled: it
cannot sign in by any method (passkey, security key, codes, password), its
refresh tokens and device grants are refused even if one survived, `/userinfo`
refuses its access tokens, and forward authentication does not pass it.
`pyle user enable <name>` lets it in again, with what it had.  `pyle user
remove <name> --yes` deletes the account and everything that is its —
authenticators, apps, recovery codes, password, sessions, tokens — and every
pending invitation for its name or its address, and the audit log keeps its
name and email address.  Each of these is one transaction with its audit
entry.

> **These end access to pyle, not to the services behind it.**  They end
> pyle's sessions and the tokens pyle issued; a session a user already has
> at a relying party — Zulip, a wiki — is that service's, and lives on until
> the service ends it.  Deactivate the user in each service too.  And `user
> remove` frees the account's name and email address: an account given
> either afterwards is, to a service that keys accounts by it, the removed
> one (see the warning under [Usage](#usage)).  Retire the account in those
> services before the address is used again.

Access tokens name the account by its subject (its user handle) as well as
its name, so a token of a removed account does not answer at `/userinfo` for
a new account given the same name.  A token issued before pyle stated the
subject is accepted there only if the account existed at the sign-in it
descends from.

Every reply pyle makes carries its security headers (a strict CSP with
`frame-ancestors 'none'`, `nosniff`, `Referrer-Policy: no-referrer`, and
`Strict-Transport-Security` when the issuer is `https://`).  The exception is
the replies `Std.Http` makes on its own before a request reaches pyle — `400`
for a malformed request, `413` for an oversized body — which carry none of
them; have the reverse proxy add the headers if that matters.

### The administration pages

Everything above but the root key and ending everyone's sessions can also be
done in a browser, under `/admin`, by an **administrator**: an enabled
account in the group `adminGroup` names (`admin` unless configured).  The
first one is made on the command line, with an invitation:

```sh
pyle invite alice --group admin    # open the link on a device with a passkey
```

and from then on administrators can invite others from the pages, and give
or take the group there.  Group names are 1 to 64 letters, digits, `-`, `_`
and `.`, starting with a letter or digit: they travel in `Remote-Groups`
(joined with commas), datalog and tokens.  `user add`, `invite` and the pages
refuse any other.

The rule, for every page and endpoint under `/admin`:

* Anyone who is not an administrator — no session, an account outside the
  group, a disabled one — gets `404`, the same `404` as a path that names
  nothing, for every path under `/admin`: pages, endpoints, the pages'
  script, misspelt paths, wrong methods and cross-origin posts alike.  The
  interface does not say it exists, and `/account` links to it only for
  administrators.
* An administrator's session must be at `phr` (a passkey, or a security key
  that verifies the user).  A page sends a weaker session to sign in at
  `phr` and come back (`/signin?return=…&acr=phr`); an endpoint answers `403
  step_up_required`, and the page's script confirms with a passkey and tries
  again.
* Every change also needs a sign-in within the last five minutes, as changes
  to one's own account do: `403 step_up_required` otherwise.  Pages never
  change anything; every change is a JSON `POST` under the same `Origin`
  check as the account endpoints, and rate limited per administrator and
  address: refused requests count, and too many are `429`.  They are counted
  apart from sign-ins, so refused changes never slow down signing in.
* The last enabled administrator who can sign in at `phr` — who has a
  passkey or a security key that verifies them — cannot be disabled, removed
  or taken out of the group, by another administrator or by themselves: `409
  last_administrator`.  An administrator with only an authenticator app could
  not use the pages, and does not count.  The command line is not held to this — it is how a
  deployment that has lost its administrators gets one back
  (`pyle user add` or `pyle invite … --group admin`).

Each change is audited in the transaction that makes it or right after it,
with the administrator as the entry's account and what was changed at the
start of its detail: `user-changed root "account bob: disabled; 2 sessions,
…"`, `client-added root "client wiki: registered, confidential, ES256, …"`.
A client's secret and an invitation's link are in the answer that made them,
shown once on the page, and nowhere else — not in the audit log, not in the
lists; pending invitations are named by the hash of their token.

| Page | |
| --- | --- |
| `GET /admin` | the accounts: name, display name, email address, groups, disabled, authenticators, the level the account can sign in at, created, last active |
| `GET /admin/users/<name>` | one account: email address and display name, groups, disable or enable, end its sessions (each, or all with its tokens), its ways in, remove (typing its name to confirm) |
| `GET /admin/invitations` | make an invitation (name, email address, display name, groups, lifetime) and see its link once; the pending ones, without their tokens, each can be withdrawn |
| `GET /admin/clients`, `GET /admin/clients/<id>` | the OpenID Connect clients (id, name, kind, ID-token algorithm, minimum level, whom it admits, scopes, redirect and post-logout URIs); whether it is declared in the configuration; register one as `client add` does, its secret shown once; change its name, addresses, scopes, minimum level and required groups, keeping its secret; remove it (typing its id) — except a client declared in the configuration, which is shown read-only |
| `GET /admin/audit?page=<n>` | the audit log, newest first, fifty entries a page (a page past the last is the last), and the last check of its chain, with a button for another: viewing does not read the whole log |
| `GET /admin/keys` | the signing keys and their states; rotate one use or all three |
| `GET /admin/assets/admin.js` | the pages' script, for administrators only |

| Endpoint (`POST`) | body | answer |
| --- | --- | --- |
| `/admin/users/contact` | `{"name", "email"?, "displayName"?}` (`null` or `""` clears) | `200` the account; `409 email_taken` |
| `/admin/users/groups` | `{"name", "groups"}` | `200` the account; `409 last_administrator` |
| `/admin/users/disable`, `…/enable` | `{"name"}` | `200 {"sessions", "families", "codes"}` ended; `204` |
| `/admin/users/revoke` | `{"name"}` | `200` as above: sessions, refresh tokens and pending codes, as `sessions revoke --user` |
| `/admin/users/sessions/end` | `{"name", "handle"}` | `204` |
| `/admin/users/remove` | `{"name", "confirm"}`, `confirm` the name again | `200` as above; `400 confirmation_required`; `409 last_administrator` |
| `/admin/invitations/create` | `{"name", "email"?, "displayName"?, "groups"?, "ttl"?}` (`7d` by default, at most `90d`, as for `pyle invite`) | `201 {"url", "name", "expires"}`; `409 name_taken` |
| `/admin/invitations/revoke` | `{"handle"}` | `204` |
| `/admin/clients/add` | `{"id", "name"?, "redirectUris", "postLogoutUris"?, "scopes"?, "public"?, "rs256"?, "minAcr"?, "requiredGroups"?}` | `201 {"id", "secret"?}`; `409 client_exists`: an id is checked and inserted in one transaction, and never replaced, as `pyle client add` replaces it; `409 client_declared` for an id the configuration declares |
| `/admin/clients/update` | `{"id", "name"?, "redirectUris"?, "postLogoutUris"?, "scopes"?, "minAcr"?, "requiredGroups"?}`, what is left out staying, the secret always; scopes given must include `openid` (an empty list is refused, not read as the defaults); `requiredGroups: []` admits every account | `204`; `409 client_declared` for a client declared in the configuration |
| `/admin/clients/remove` | `{"id", "confirm"}`, `confirm` the id again | `204`; `409 client_declared` for a client declared in the configuration |
| `/admin/keys/rotate` | `{"use"?}`: `es256`, `rs256` or `biscuit`, all three without | `{"rotated": [{"use", "promoted", "announced"}]}` |
| `/admin/audit/verify` | `{}` | `{"ok", "entries"}` or `{"ok": false, "error"}`, and an `audit-verified` entry the audit page shows |

`pyle root-key rotate` and `pyle sessions revoke --all` stay on the command
line, and the keys page says so: both reach every account at once, and are
what to do after a leak (see "If a backup leaks"), from a shell on the host.

### Signing in

Accounts are created by invitation: `pyle invite <name>` prints
`<issuer>/invite/<token>` (valid for seven days unless `--ttl` says otherwise, at most ninety;
only the token's hash is stored).  Whoever opens it creates the account's
first passkey, is told the account is ready, and signs in with it from there.

`/account` sums up in plain words how well the account is protected, and asks
for a passkey until it has one, for a second authenticator until it has two,
and for recovery codes when none are left.  Below that, one table lists every
way the account signs in, grouped by kind — passkeys and security keys (synced,
or kept on the key), authenticator apps, the password where `allowPasswords`
is set, and how many recovery codes are left — each with its rename and
remove buttons, and then the sessions, each of which can be ended.  "Add a
sign-in method" leads to `/account/add`, which offers a passkey (recommended),
a security key, an authenticator app, a password and new recovery codes; a
passkey or a security key is registered right there, the others have a page
each.  A removal that would leave the account unable to sign in is refused:
what is left must still reach a level without counting recovery codes, and
must be two authenticators, the apps counting once — so neither the passkey
beside two apps nor the one key that verifies beside touch-only keys can go,
and the password cannot go when it is what makes the sign-in two factors.
Recovery codes are left out because each sign-in spends one: an account that
could sign in only with them would be ten sign-ins from locked out.

An account can have several authenticator apps (TOTP), each with its own
secret and name, added, renamed and removed one by one, up to five.  All of
them together are one authenticator towards the two an account keeps, and one
kind of factor: two codes from two apps do not sign anyone in.  A code
counts for the app it came from, and is good once for that app; the lock after
five wrong codes is the account's, so more apps do not mean more guesses.

A session needs a passkey (WebAuthn with user verification) or two distinct
factors: a security key without user verification, a TOTP code, a recovery
code, a password.  A password, a security key without user verification or a
code alone never signs anyone in.  Adding or removing a way in needs a fresh
authentication within the last five minutes.

### Assurance levels

Every session records the level its sign-in reached.  Lowest first:

| level | `acr` | reached by |
| --- | --- | --- |
| mfa | `https://refeds.org/profile/mfa` ([REFEDS MFA](https://refeds.org/profile/mfa)) | two distinct factors: a security key, a TOTP code, a recovery code, a password |
| phr | `phr` ([OpenID Connect EAP ACR Values 1.0](https://openid.net/specs/openid-connect-eap-acr-values-1_0.html)) | a passkey: WebAuthn with user verification |
| phrh | `phrh` (the same) | a passkey or security key that verifies the user and is not backup-eligible, so its key never leaves the device |

Each level satisfies the ones below it, and `mfa` is the floor: there is no
single-factor level, and REFEDS SFA (`https://refeds.org/profile/sfa`) is a
value pyle does not know.  A service can ask for more — registered for it
(`--min-acr`, or `minAcr` for a forward-auth host), or per request — never
for less.
When the session falls short, pyle sends the browser to sign in again at the
level needed, without ending the session.

Two caveats.  `phrh` rests on the authenticator's own backup-eligible flag:
without `attestationRoots` and an `aaguidAllowList`, nothing proves that the
key really is held in hardware, only that the authenticator says it will not
be synced.  And turning `allowPasswords` off takes the password away as a
factor: an account that signed in with a password and one code, and has no
passkey or security key, can no longer sign in, and needs a new invitation.
Check `pyle user list` (accounts with no authenticators) before switching
passwords off.

Pages, served with no third-party code under a strict CSP:

| | |
| --- | --- |
| `GET /signin?return=<path>[&max_age=<s>][&acr=<level>]` | sign in, or step up the current session, at `level` (`mfa`, `phr`, `phrh`, or an identifier) or better; then `303` to `return`, which must be a path on this origin |
| `GET /account` | the account: its protection, how it signs in, its sessions |
| `GET /account/add` | choose a way to sign in to add; registers a passkey or a security key |
| `GET /account/add/app` | add an authenticator app: name it, scan the QR code or type the key, confirm with a code |
| `GET /account/add/password` | set or change the password, if `allowPasswords` is set |
| `GET /account/add/recovery-codes` | make new recovery codes and show them once |
| `GET /invite/<token>` | register an invited account's first passkey |
| `GET /assets/pyle.js`, `GET /assets/pyle.css` | the pages' script and stylesheet |

The JSON endpoints behind them (`POST`, `Origin` checked, binary values in
base64url):

| | body | answer |
| --- | --- | --- |
| `/signin/webauthn/begin` | `{}` (passkey) or `{"name"}` (security key) | WebAuthn request options |
| `/signin/webauthn/finish` | `{"credential", "totp"?, "recovery"?, "password"?, "return"?, "acr"?}` (second factors are ignored with a passkey that verified the user) | `{"redirect", "amr", "acr"}` and the session cookie |
| `/signin/stepup/begin`, `/signin/stepup/finish` | as above, for the current session | as above |
| `/signin/codes` | `{"name"}` and two of `"password"`, `"totp"`, `"recovery"`; `"return"`?, `"acr"`? | as above |
| `/invite/<token>/begin`, `/invite/<token>/finish` | `{}`; `{"credential", "name"?}` | creation options; `201 {"name"}` |
| `/account/authenticators/register/begin`, `…/finish` | `{"kind"?}` (`passkey`: discoverable, user verification required; or `security-key`: neither required), which `finish` is held to; `{"credential", "name"?}` | creation options; `201 {"id"}` |
| `/account/authenticators/rename`, `…/remove` | `{"id", "name"}`; `{"id"}` | `204` (`409` when it would leave no way in) |
| `/account/totp/begin`, `…/confirm` | `{"name"?}`; `{"pending", "code", "name"?}` | `{"secret", "uri", "qr", "pending", "name"}`; `201 {"id", "name"}`, a new app beside any others (`409` past five) |
| `/account/totp/rename`, `…/remove` | `{"id", "name"}`; `{"id"}` | `204` (`409` when it would leave no way in) |
| `/account/recovery-codes` | `{}` | `{"codes"}`, shown once |
| `/account/password`, `/account/password/remove` | `{"password"}`; `{}` | `204` (`409` when the account could not sign in without it) |
| `/account/sessions/end` | `{"handle"}` | `204` |
| `/logout` | | `204` |

Errors are `{"error", "error_description"}`: `401 authentication_failed` (which
factor was wrong is not said), `401 second_factor_required` and `401
stronger_authentication_required` (the factors cannot reach the `acr` asked
for; nothing is signed in), `401 sign_in_required`, `403 step_up_required`,
`429 rate_limited` with `Retry-After`.  A sign-in's `acr` is the level it
must reach; without one, `mfa`.  Every endpoint that checks a factor is rate limited per client
address and per account, and every attempt is in the audit log, a successful one with the level it
reached.  At `/signin/codes`, where anyone may try any account, an attempt counts against the
account per client address and per network (an IPv6 /48, an IPv4 /24) and against the address,
which back off to fifteen minutes and answer `429`.  Every failed attempt, whichever
factor failed, also counts against the account from every address: after three, its code sign-in
waits up to a minute after each one that is checked.  An attempt in that wait is not answered with
`429` but fails like a wrong password (`401 authentication_failed`, the password still hashed, its
result unused), and is not counted again; so the answer never says which factor was wrong, and one
address cannot keep the owner out for more than a minute after its last checked attempt.  Many
networks together can keep an account's code sign-in failing; passkeys are not affected.  The
per-network count covers everyone in the same IPv6 /48, which may be many customers of one
provider, or IPv4 /24, which may be behind a carrier-grade NAT: any of them can make an account's
code sign-in answer `429` for up to fifteen minutes at a time, so a passkey is the sturdier way
to sign in.  If signing in with codes fails although the factors are right, wait a minute and try
once more (or use a passkey): retrying at once only counts against your own address.  A client
address (an IPv6 client's /64) may have at most twenty WebAuthn ceremonies
begun and not finished at once, its network (an IPv6 /48, an IPv4 /24) two hundred (`429`),
and the server ten thousand (`503`).  A passkey sign-in without a name stores nothing until it
is answered: its challenge is HMAC'd and carries its expiry.  An IPv4 address written as
IPv4-mapped IPv6 (`::ffff:192.0.2.1`) counts as the IPv4 address.

## Signing keys

pyle signs with three keys, each rotated on its own: ES256 for ID tokens,
RS256 for the clients registered with `--rs256`, and an Ed25519 key that is the
root of every biscuit.  Each is created the first time it is needed, and is
stored sealed under a key derived from the root key.

```sh
pyle keys list                  # every key: use, state, kid, created
pyle keys rotate                # all three uses
pyle keys rotate es256 biscuit  # or some of them
```

A key is published from the moment it is announced as `next`, signs once it is
`current`, and stays published as `previous`; `rotate` promotes the waiting
next key and announces a fresh one.  So the first `rotate` only announces:
run it, let clients and services fetch the new key, then run it again.
`pyle root-key rotate` re-seals every signing key under the new root key and
changes nothing else about them: the same key pairs, `kid`s and states.

## OpenID Connect

```sh
pyle client add taxis --redirect https://taxis.example.org/callback \
  --name Taxis --post-logout https://taxis.example.org/ [--scope openid --scope groups] [--rs256] \
  [--min-acr mfa|phr|phrh] [--require-group <group>]...
pyle client add taxis-cli --public --redirect http://127.0.0.1/callback
pyle client update zulip --require-group zulip [--require-group <group>]...
pyle client update zulip --no-require-group
pyle client list
pyle client remove taxis
pyle client hash-secret < secret-file
```

Clients can also be declared in the configuration file instead (see [Clients
declared in the configuration](#clients-declared-in-the-configuration)).
`client add` prints a confidential client's secret once; pyle keeps only its
hash.  Run again with an id already registered, it replaces that client and
its secret (the administration pages refuse instead).  Scopes default to `openid profile groups`, and must be ones pyle knows
(`openid`, `profile`, `email`, `groups`, `offline_access`, `kleis`); `profile` releases the
`name` claim (the account's display name, or its name if it has none) and
`preferred_username` (always the account name); `email` releases `email` and
`email_verified` — always `true`, since only an administrator sets an
address, never the user — for an account that has an address, and neither
claim for one that has none; `groups` releases the `groups` claim;
`offline_access` keeps refresh tokens alive after the user signs out of pyle;
`kleis` lets a client's tokens obtain kleis attestations.  `email` is not a
default: a client that is to learn addresses is registered with the scopes
named, which replace the defaults (`--scope openid --scope profile --scope
email`, plus `--scope groups` if it wants them).  A service such as Zulip,
which matches accounts by `email` and refuses a login whose `email_verified`
is false, needs both the scope and an address on every account that signs in
to it.  `--min-acr` is the lowest level a session must
reach to sign in to the client (a short name or an identifier); it defaults
to `mfa`, and `client list` shows it.

**Restricting a client to groups.**  `--require-group <group>`, repeatable,
admits only accounts that are members of at least one of the groups named;
without it, as for every client registered before the option existed, every
account is admitted.  `client update <id> --require-group <group>…` replaces a
client's groups and `--no-require-group` clears them, leaving its secret and
everything else as they are; `client list` shows them as `requires: a,b`
(`-` for none).  Membership is read afresh at every step: an account in none of
the groups is sent back from `/authorize` to the client with
`error=access_denied` (and its `state`) before any code is issued, a code it
was issued before it left is refused at `/token`, its refresh tokens are
refused there (`invalid_grant`) and their family revoked, and the device
grant's page refuses it and its poll answers `access_denied`.  Each refusal is
audited as `client-access-denied` with the account, the client and the groups;
the client is told only that the account may not use it.  This is how a
service that would create an account for every pyle login — Zulip with
`auto_signup` — is limited to a group of people:

```sh
pyle client add zulip --name Zulip --redirect https://chat.example.org/complete/oidc/ \
  --scope openid --scope profile --scope email --require-group zulip
pyle user add alice --group zulip
```

Access tokens already issued stay valid until they expire (`accessTokenSeconds`,
an hour by default).

> **Warning.**  Services such as Zulip key accounts by the `email` claim, so
> moving an address from one pyle account to another hands the second the
> first's account in those services (see `user set` under Usage).  And taking
> `email` away from a client — registering it again without the scope — does
> not reach grants it already has: refresh-token families granted earlier
> keep their scope, and go on releasing the address in ID tokens and at
> `/userinfo` until they expire or are revoked (`client remove` revokes them
> all).

| Endpoint | |
| --- | --- |
| `GET /.well-known/openid-configuration` | discovery |
| `GET /jwks` | the ID-token keys: next, current, previous |
| `GET /authorize` (`POST` is redirected to `GET`) | `response_type=code`, `client_id`, `redirect_uri` (exact match), `scope` (with `openid`), `state`, `nonce`, `code_challenge` + `code_challenge_method=S256` (required), `prompt` (`none`, `login`), `max_age`, `acr_values`, `claims` (its `id_token.acr`) |
| `POST /token` | `authorization_code` (`code`, `redirect_uri`, `code_verifier`), `refresh_token` (`refresh_token`, optional narrower `scope`), `urn:ietf:params:oauth:grant-type:device_code` (`device_code`); client authentication `client_secret_basic`, `client_secret_post` or `none` |
| `GET`/`POST /userinfo` | `Authorization: Bearer <access token>`; `sub`, `pyle_account_acr`, and `name` / `preferred_username` / `email` / `email_verified` / `groups` as the scope allows, read from the account as it is now |
| `GET`/`POST /end_session` | RP-initiated logout: `id_token_hint`, `client_id`, `post_logout_redirect_uri` (registered with `--post-logout`), `state`; asks before signing out (`POST /end_session/confirm`), then shows a link back to the registered address |

The authorization response carries `code`, `state` and `iss` (RFC 9207).
Codes live 60 seconds and are good once; a code presented a second time
revokes the refresh-token family its first use began, but not the ID token and
access token already issued, which are self-contained and short-lived.  Refresh
tokens rotate on every use; presenting one twice revokes its family.  A family
expires `refreshTokenSeconds` after it began, however often it rotates, and —
unless the grant included `offline_access` — when the pyle session it came
from ends.  ID tokens carry `iss sub aud exp iat auth_time nonce amr acr
pyle_account_acr`, plus `name` and `preferred_username` with the `profile`
scope, `email` and `email_verified` with the `email` scope (when the account
has an address), and `groups` with the `groups` scope; `sub` is the account's random handle in base64url, `amr` the
RFC 8176 methods (`hwk`/`swk`, `user`, `otp`, `pwd`, `mfa`, and `rec` for a
recovery code), `acr` the session's level, and `pyle_account_acr` the
strongest level the account could sign in at with what it has registered
(absent if it could not sign in again) — so a service can tell an account
that has no passkey from one that chose not to use it.

**Asking for a level.**  The session must reach the client's `--min-acr`
(`mfa` by default), and a request may ask for more:

- `acr_values`: a space-separated list in order of preference.  pyle reads
  the three identifiers, the bare `mfa` (an alias kept from earlier versions)
  and REFEDS MFA 2.0's `https://refeds.org/profile/mfa/phr` (as `phr`), and
  ignores anything else, REFEDS SFA included; any listed level will do, so the session must reach
  the weakest of them.  `acr_values=phr` asks for a passkey.
- `claims`, with `{"id_token": {"acr": {"essential": true, "values": […]}}}`
  (OpenID Connect Core §5.5): read the same way, and since the claim is
  essential the ID token's `acr` is then the first listed value the session
  meets — `https://refeds.org/profile/mfa` for a passkey session asked for
  `["https://refeds.org/profile/mfa"]`, as the REFEDS MFA Profile requires — and
  a request none of whose values pyle knows is refused with
  `unmet_authentication_requirements`.  When `claims` asks about `acr`,
  `acr_values` is not read.

Otherwise the ID token's `acr` is the session's own level, which may be more
than was asked.  `/token` checks the client's minimum again, as it is at the
time: a code or refresh token whose sign-in is below it gets `invalid_grant`,
and a refresh token's whole family is revoked.  Discovery lists the three
identifiers in `acr_values_supported`.

A request that needs a signed-in user sends the browser to
`/signin?return=<path>`, with `max_age=` when it needs a recent sign-in and
`acr=<level>` for the level it needs; the sign-in page offers only the ways in
that reach it.  Under `prompt=none` the client gets `login_required` instead
(no session, or one too old) or `interaction_required` (a level too low).
`max_age=0` is `prompt=login`; when the authentication is too old, the way back
carries `pyle_auth_after=<time>` instead of `prompt` and `max_age`, so it
cannot loop.

### Clients declared in the configuration

Rather than registering clients by hand, a deployment can declare them in
`pyle.json`, under `clients` — an object from client ids to clients — or in a
file that `clients` names (`"clients": "clients.json"`, relative to the
configuration's directory, holding the same object).  Every field:

```json
{
  "clients": {
    "zulip": {
      "name": "Zulip",
      "redirectUris": ["https://chat.example.org/complete/oidc/"],
      "postLogoutUris": ["https://chat.example.org/"],
      "scopes": ["openid", "profile", "email"],
      "rs256": false,
      "minAcr": "mfa",
      "requireGroups": ["zulip"],
      "secretFile": "/run/secrets/pyle-zulip"
    },
    "files": {
      "name": "Files",
      "redirectUris": ["https://files.example.org/oauth/callback"],
      "secretHash": "3735e4f38c39f873617432f95dde1fbffbae8faab494e71c57589445f7bef889"
    },
    "taxis-cli": {
      "name": "Taxis CLI",
      "redirectUris": ["http://127.0.0.1/callback"],
      "public": true
    }
  },
  "exclusiveClients": false
}
```

| Field | | |
| --- | --- | --- |
| `name` | required | shown on the sign-in and consent pages |
| `redirectUris` | required | at least one; compared byte for byte, `http` only for the loopback (as `--redirect`) |
| `postLogoutUris` | optional, none | as `--post-logout` |
| `scopes` | optional, `openid profile groups` | ones pyle knows, `openid` among them (as `--scope`) |
| `public` | optional, `false` | a public client: PKCE only, and no secret |
| `rs256` | optional, `false` | sign its ID tokens with RS256 (as `--rs256`) |
| `minAcr` | optional, `mfa` | `mfa`, `phr`, `phrh` or an identifier (as `--min-acr`) |
| `requireGroups` | optional, none | admit only members of one of these groups (as `--require-group`) |
| `secretFile` | one of these two, for a confidential client | a file holding the secret itself (at least 32 characters, the white space around it ignored), read at each start and never logged — with sops-nix, a secret's path |
| `secretHash` | | the SHA-256 of a long random secret, in hexadecimal, which is what pyle stores, so the configuration holds no secret at all |

Each client is checked when the configuration is read, by the rules `client
add` follows, and so is every key: an unknown one (a misspelt
`redirectUri`) is refused, and so is a confidential client with neither or
both of `secretFile` and `secretHash`.  The hash of a secret is what `pyle
client hash-secret` prints for the secret given on its standard input, and the
same as `sha256sum` prints.  The hash is unsalted and the configuration may be
readable by anyone on the host (the Nix store is), so it is only as good as
the secret is unguessable: use a random secret of at least 32 characters, as
below; `client hash-secret` refuses a shorter one.

```sh
openssl rand -base64 32 > files.secret        # give the service this secret
pyle client hash-secret < files.secret        # and pyle this hash
printf %s "$(cat files.secret)" | sha256sum   # the same
```

When `pyle serve` starts, it makes the database match, in one transaction: a
declared client that is missing is registered, one that differs is changed
to match (its grants stay, as with `client update`), and one that matches is
left alone, so a restart with the same configuration changes nothing.  Each
change is printed and audited from `config`, saying what changed — for a
secret only `secret replaced`.  Changing the content of a `secretFile` (or a
`secretHash`) therefore rotates the client's secret at the next start.  When
a client's secret is replaced, or a confidential client is made public, the
same transaction also deletes its authorization codes, refresh tokens and
device codes — whoever held the old secret could otherwise still redeem them —
and audits how many, never a secret; the people using the client sign in to it
again.  A public client made confidential keeps them.  A secret file that
cannot be read, or holds too short a secret, stops the start with the client
named and nothing changed.

Before that, the start warns on the standard error about a `secretFile` its
group or everyone may read (make it `0600` or `0400`, owned by pyle's user),
and about a client an earlier start declared that is no longer in `clients`:
it stays registered and can still sign people in until it is removed, by
`client remove` or `exclusiveClients`.

A declared client is read-only everywhere else: `client add`, `client update`
and `client remove` refuse it, and so do the administration pages and their
endpoints (`409 client_declared`), saying it is declared in the configuration
file.  `client list` ends each line with `declared: yes` or `declared: no`,
and the pages show where each client is declared.  Clients registered by hand
stay, and remain changeable; a client taken out of `clients` stays too, no
longer read-only.  With `"exclusiveClients": true` every client the
configuration does not declare is removed at start instead, with its codes
and tokens, each removal audited.

## Access tokens

The `access_token` is a biscuit signed by the biscuit root key, whose authority
block is

```
user("alice");
amr("hwk"); amr("user");
acr("phrh");
account_acr("phrh");
auth_time(2026-10-25T10:00:00Z);
group("admin");
client("taxis");
scope("openid"); scope("groups");
check if time($t), $t < 2026-10-25T11:00:00Z;
check if audience($a), {"pyle", "taxis"}.contains($a);
```

A service verifies it offline against the keys of `GET /biscuit/keys`
(`{"keys": [{"kid", "state", "public_key": "ed25519/<hex>"}]}`) with
`Pyle/Token/Verify.lean`, which depends only on `lean-biscuit` and can be copied
as it is:

```lean
match Pyle.Token.verify roots "taxis" now token "allow if group(\"admin\");" with
| .ok identity => -- identity.user, .amr, .acr, .accountAcr, .groups, .client, .authTime
| .error why => -- refuse
```

`acr` is the level of the sign-in and `account_acr` the account's strongest,
as identifiers, when the token was issued.  Holders may attenuate it (append a
block of checks); the identity is read from the authority block only.

## Device grant (RFC 8628)

`POST /device_authorization` (`client_id`, `scope`; confidential clients
authenticate as at `/token`) answers `device_code`, `user_code` (`XXXX-XXXX`),
`verification_uri` (`<issuer>/device`), `verification_uri_complete`,
`expires_in` and `interval`.  The user approves or denies at `/device`, which
needs a session at `phr` or better — signed in with a passkey or a security key
that verifies the user — or at the client's `--min-acr` if that is higher, and
the poll checks the approving session's level against it once more.  The tokens state the approving session's `amr` and
level.  The client polls
`/token` with the device-code grant and gets `authorization_pending`,
`slow_down` (which adds five seconds to the interval), `access_denied`,
`expired_token`, or its tokens once; another client's poll changes nothing.
Its refresh tokens are not tied to the browser session that approved them.
A client address may have at most ten device authorizations pending, its
network (an IPv6 /48, an IPv4 /24) a hundred (`429 slow_down`), and the server
five thousand (`503`).

## kleis attestation

`POST /kleis/attest` with `Authorization: Bearer <access token>` — a token
granted the scope `kleis`, which a client must be registered for
(`--scope openid --scope kleis`) — or
`POST /kleis/attest/session` from a signed-in browser, takes a form with
`request`, a kleis biscuit's third-party block request in base64url, and
answers `{"block": <third-party block contents, base64url>, "public_key":
"ed25519/<hex>", "expires": <unix time>}`.  The block states `user`, `amr`,
`acr` and `group` facts and expires after `attestationSeconds` (five minutes).
pyle attests only a sign-in at `kleisMinAcr` or better (`mfa` by default; a
token from before levels counts as `mfa`), and answers `403 insufficient_acr`
otherwise, so a grant that trusts pyle's `user` is never met by a password
alone.  Append
it to the kleis token, and a kleis grant can name the user:

```
check if user($u), ["alice"].contains($u) trusting ed25519/<hex from /biscuit/keys>;
```

The key is the biscuit root key: rotating it (`pyle keys rotate biscuit`)
changes what such grants must trust.

## Forward authentication

For Caddy's `forward_auth` or Traefik's `forwardAuth`:

```json
"trustedProxies": ["127.0.0.1"],
"forwardAuthSecret": "<32 random characters>",
"forwardAuthHosts": {
  "grafana.example.org": "allow if group(\"ops\");",
  "wiki.example.org": "deny if path($p), $p.starts_with(\"/admin\");\nallow if user($u);",
  "vault.example.org": {"policy": "allow if group(\"ops\");", "minAcr": "phr"}
}
```

```
grafana.example.org {
  route {
    request_header -Remote-User
    request_header -Remote-Groups
    forward_auth 127.0.0.1:8420 {
      uri /forward-auth
      header_up X-Pyle-Forward-Auth "<the forwardAuthSecret>"
      copy_headers Remote-User Remote-Groups
    }
    reverse_proxy 127.0.0.1:3000
  }
}
```

`GET /forward-auth` believes `X-Forwarded-Host`, `-Uri`, `-Method` and
`-Proto` only from `trustedProxies`, and answers only requests carrying
`forwardAuthSecret` in `X-Pyle-Forward-Auth`; a configuration with
`forwardAuthHosts` and no secret is refused.  Keep `/forward-auth` off the
public virtual host as well (see [Deployment](#deployment)): pyle answers it,
and `/forward-auth/grant`, only at exactly that path, so a proxy rule on the
path cannot be dodged by spelling it `//forward-auth` or `/forward-auth/`.

Each policy is datalog over `user($u)`, `group($g)`, `host($h)`, `path($p)`,
`method($m)`, and how the session signed in: `acr($a)` (its level, as an
identifier), `amr($m)` (one per RFC 8176 value) and `account_acr($a)` (the
account's strongest level); a host not listed, or no matching `allow`, is
refused.  A host is a policy, or `{"policy", "minAcr"}` with the lowest level a
session must reach (`mfa`, `phr`, `phrh`); a plain policy has the `mfa`
floor.  A session below a host's minimum is sent round the grant to sign in
again at that level (a non-`GET` request gets `401`), before the policy is
asked.  `acr` facts are exact: say "at least" with `minAcr`.  `path` is
the normalised path, without the query: escapes of unreserved characters
decoded, `//` collapsed, `.` and `..` segments removed — so `//admin`,
`/./admin`, `/x/../admin` and `/%61dmin` are all `/admin`.  A path with a
backslash, a control character (escaped or not), `%2F` or `%5C`, or a `..`
left after that is refused with `400`.  Allowed requests get `200` with
`Remote-User` and `Remote-Groups`.

A browser without the host's cookie is sent (`302`) to
`<issuer>/forward-auth/grant?rd=<original URL>&state=…`, and given a
short-lived `__Host-pyle-forward-state` cookie on the protected host.  Once
signed in, the grant returns it through `https://<host>/.pyle/forward-auth?code=…`;
the proxy passes that request to pyle too, and pyle answers it — only for the
browser holding the matching state cookie — by setting the host's own
`__Host-pyle-forward` cookie and going back to the original path, which must
begin with exactly one `/`.  The cookie is tied to the pyle session: signing
out ends it.  It is MACed under a key derived from the root key, so `pyle
root-key rotate` ends every one of them at once; the browser goes round the
grant again, unnoticed while its pyle session lives.

The cookie lives `forwardAuthCookieSeconds` and is renewed while it is used.
Once less than half of that is left, an allowed request gets a fresh cookie
for the same session and host, never expiring after the session's absolute
timeout (`sessionAbsoluteSeconds`); a session that has ended or idled out
renews nothing.  Caddy and Traefik hand a `302` from pyle to the browser but
drop the headers of a `200`, so pyle renews where it can on a `302`: a
top-level `GET` navigation — `Sec-Fetch-Mode: navigate`, which every current
browser sends and the proxy passes on with the rest of the request's headers —
is answered with a `302` back to the same address, exactly as the proxy sent it
in `X-Forwarded-Uri`, that sets the fresh cookie, one round trip on the host
that the user does not see.  An address that does not begin with exactly one
`/` is not redirected to.  A fetch, a subresource or a `POST` is never
redirected for this: it is let through with the fresh cookie in the `200`'s
`Set-Cookie`, which reaches the browser only if the proxy is told to pass it:

- **Caddy** has no way to; the next page load renews the cookie.  A single-page
  application that runs for longer than `forwardAuthCookieSeconds` without one
  still has to be reloaded.
- **Traefik 3**: `addAuthCookiesToResponse: ["__Host-pyle-forward"]` in the
  `forwardAuth` middleware.
- **nginx**: `auth_request` accepts only `200`, `401` and `403` from pyle and
  turns a `302` into a `500`, so set `"forwardAuthRenewByRedirect": false` —
  every renewal is then a `200` with `Set-Cookie` — and add
  `auth_request_set $pyle_cookie $upstream_http_set_cookie;` and
  `add_header Set-Cookie $pyle_cookie;` next to `auth_request`.  The `302`s of
  the sign-in itself (to the grant, and back with the first cookie) fail the
  same way, so a browser without the host's cookie cannot sign in through
  nginx: pyle's sign-in for protected hosts is made for Caddy and Traefik.

## Configuration for the protocols

Optional, with their defaults: `accessTokenSeconds` (3600), `idTokenSeconds`
(600), `refreshTokenSeconds` (thirty days), `deviceCodeSeconds` (600),
`devicePollSeconds` (5), `attestationSeconds` (300), `kleisMinAcr` (`mfa`),
`forwardAuthHosts` (none),
`forwardAuthCookieSeconds` (eight hours; the first cookie, like every renewed
one, never outlives the session's absolute timeout, and it is renewed while in
use, see [Forward authentication](#forward-authentication)),
`forwardAuthRenewByRedirect` (`true`; `false` behind nginx, see there) and
`forwardAuthSecret` (none; at least 16 characters, and required when
`forwardAuthHosts` is set), `clients` (none) and `exclusiveClients`
(`false`; see [Clients declared in the
configuration](#clients-declared-in-the-configuration)).



## Deployment

pyle speaks plain HTTP on the loopback and expects a reverse proxy in front
that terminates TLS.  The examples are for **Caddy 2.11.2 or later**: from
2.10.0 until 2.11.2, `forward_auth`'s `copy_headers` let a header the client
sent through when the auth service did not set it
([GHSA-7r4p-vjf4-gxv4](https://github.com/caddyserver/caddy/security/advisories/GHSA-7r4p-vjf4-gxv4)).
pyle sends no `Remote-Groups` for a user in no group, so on an affected Caddy
such a user could send `Remote-Groups: admin` and have it believed.  The
examples strip both headers before `forward_auth` themselves, which makes
them safe on older releases too.

For pyle at `auth.example.org` and a service it protects at
`wiki.example.org`, with this `pyle.json`:

```json
{
  "issuer": "https://auth.example.org",
  "rpId": "auth.example.org",
  "origins": ["https://auth.example.org"],
  "database": "/var/lib/pyle/pyle.db",
  "rootKeyFile": "/var/lib/pyle/root.key",
  "trustedProxies": ["127.0.0.1"],
  "forwardAuthSecret": "<32 random characters>",
  "forwardAuthHosts": {
    "wiki.example.org": "allow if group(\"staff\");"
  }
}
```

```
auth.example.org {
  # The check is for the proxy alone, in every spelling of its path.
  # /forward-auth/grant, where the browser goes to sign in, stays public.
  @fa path_regexp ^/+forward-auth/*$
  respond @fa 404
  reverse_proxy 127.0.0.1:8420
}

wiki.example.org {
  route {
    # Whatever the client sent under these names never reaches the service.
    request_header -Remote-User
    request_header -Remote-Groups
    # Every request is asked about, /.pyle/forward-auth?code=… included: pyle
    # answers that one itself, with a 302 that sets the host's cookie, and
    # Caddy hands the 302 to the browser.
    forward_auth 127.0.0.1:8420 {
      uri /forward-auth
      header_up X-Pyle-Forward-Auth "<the forwardAuthSecret>"
      copy_headers Remote-User Remote-Groups
    }
    reverse_proxy 127.0.0.1:3000
  }
}
```

**Keep it in a `route`.**  Outside one, Caddy orders directives itself, not
as written: `rewrite`, `uri` and `try_files` always run before
`forward_auth`, so pyle would judge the rewritten path, and a rewrite could
turn `/.pyle/forward-auth` into something else; `handle_path` strips its
prefix after it, so the service sees a different path from the one pyle
judged.  Inside a `route` directives run in the order written: put the strips
and `forward_auth` first, and any rewriting of the service's after them.

**`trustedProxies`** names Caddy's address as pyle sees it, as exact
addresses: no CIDR ranges.  pyle believes `X-Forwarded-For` and the
`X-Forwarded-Host`, `-Uri`, `-Method` and `-Proto` of forward
authentication only from those addresses.  If it is wrong, forward
authentication refuses everything, and every client shares Caddy's address
as its rate-limit key, so one person's failed sign-ins slow down everyone's.

**Services with an API of their own.**  A service whose API scripts call with
its own bearer tokens can let those requests past pyle, on the API's paths
and with a `Bearer` credential only:

```
api.example.org {
  @api {
    path /api/v1/*
    header Authorization "Bearer *"
  }
  handle @api {
    request_header -Remote-User
    request_header -Remote-Groups
    reverse_proxy 127.0.0.1:8090
  }
  handle {
    route { … as for wiki.example.org … }
  }
}
```

Anyone can send `Authorization: Bearer x`.  On the bypassed paths the
service's own authentication is then the only barrier, so list only paths
that refuse every request without a valid token of the service's, never a
login endpoint or anything open for reading, and never bypass in front of a
service that trusts `Remote-User`.

### First run

```sh
pyle init                          # the root key (mode 0600) and the database
pyle keys rotate                   # announce the first ES256, RS256 and biscuit keys…
pyle keys rotate                   # …and make them current
pyle invite alice --group admin    # open the link it prints, on a device with a passkey
pyle client add wiki --name Wiki --redirect https://wiki.example.org/oauth/callback \
  --post-logout https://wiki.example.org/
```

The keys are made on first use if this is skipped; rotating twice up front
only means the first clients find a `next` key in `/jwks` already.  `client
add` prints the secret once.  Then have alice add a second passkey or a
security key from `/account`, so that losing a phone does not lock her out.  As a
member of `admin` she can then invite others and register clients from
`/admin` as well (see "The administration pages").

### Upgrading

pyle migrates its database when it opens it, and refuses one written by a
newer pyle.  Migration 6 makes room for several authenticator apps per
account: an account's one TOTP secret becomes its app named "Authenticator
app", which goes on working with the same codes, and its failed-code count
and lock carry over to the account.  The first code it accepts re-seals its
secret for its row.  Its last use is shown when the step it
last accepted came more than a minute after it was set up, and as not used
otherwise.  There is no way back to an older pyle after it, short of a backup.

Migration 8 adds an optional email address and display name to accounts and
invitations, with a unique index over the lower-cased address.  Existing
accounts and pending invitations get neither, so ID tokens and `/userinfo`
say what they said before (`name` is still the account name) plus the new
`preferred_username`; give accounts their addresses with `pyle user set
<name> --email …` before pointing a service that needs them at pyle.  An
older pyle refuses the migrated database.

Migration 9 adds a table for the fingerprint of the root key (an HKDF output
of it, never the key) and the user handle with an invitation's challenge.
The first pyle that opens the migrated database with its key records the
fingerprint — after checking that the key opens what the database has sealed
— and from then on every start refuses a key file that does not match.  So
the first start after the upgrade must be with the right key file, which it
will be unless the files were mixed up.

Clients are held to tighter rules than before, when they are registered or
changed and when pyle starts with clients declared in the configuration: a
name of at most 128 characters with no control or formatting characters, and
at most 16 redirect URIs and 16 post-logout URIs, each at most 512 characters.
A declared client that breaks one of them stops pyle from starting, with an
error that names the client and the rule (`the client 'wiki': a client's name
has at most 128 characters (this one has 140)`); shorten it in the
configuration before upgrading.  A client registered earlier with `pyle client`
keeps working; any change to it, even one that leaves its name and addresses
alone (its scopes, say, or its minimum level), must bring the whole client
within the rules first.

### Docker

`docker/Dockerfile` builds an image with `pyle` alone, published as
`ghcr.io/chrisflav/pyle` (`latest` from master, and each commit's full sha).
It runs as uid 991, reads `PYLE_CONFIG=/pyle/config/pyle.json`, and keeps its
state in the volume `/pyle/data`; the health check asks `/healthz` on port
8420.  The configuration must say `"host": "0.0.0.0"` and name the state by
absolute path (`/pyle/data/pyle.db`, `/pyle/data/root.key`):

```sh
docker volume create pyle-data
docker run --rm -v pyle-data:/pyle/data -v "$PWD/config:/pyle/config:ro" \
  ghcr.io/chrisflav/pyle init
docker run -d --name pyle -p 127.0.0.1:8420:8420 \
  -v pyle-data:/pyle/data -v "$PWD/config:/pyle/config:ro" ghcr.io/chrisflav/pyle
docker exec pyle pyle invite alice --group admin
docker exec pyle pyle root-key rotate    # the running server follows at once
```

Run the commands as the image's user, as `docker exec` does by default: a
root key written by `docker exec -u root` would be root's, and the server
could not read it.

With Caddy on the host and the port published like this, pyle sees Caddy's
connections coming from the bridge's gateway, not from `127.0.0.1`: put that
address in `trustedProxies` (`docker network inspect bridge`, usually
`172.17.0.1`).  With Caddy in a container too, give both a user-defined
network with fixed addresses and name Caddy's.

### Backups

Two files are the whole state: the database and the root key.  The database
holds the accounts, credentials, sessions, clients and the audit log; the
root key encrypts the signing keys and the TOTP secrets inside it, so a
database without its root key is useless.  Copy the root key, offline, when
it is made and again after every `pyle root-key rotate`: a database belongs
to the key it was sealed under, and pyle refuses to start with any other.
Back the database up with SQLite rather than by copying the file under a
running server, and keep the copy private:

```sh
umask 077
sqlite3 /var/lib/pyle/pyle.db ".backup '/backup/pyle-$(date +%F).db'"
```

The image has no `sqlite3`.  Stop the container, copy, and start it again:

```sh
docker stop pyle
docker run --rm -v pyle-data:/pyle/data:ro -v /backup:/backup debian:bookworm-slim \
  sh -c 'umask 077 && cp /pyle/data/pyle.db "/backup/pyle-$(date +%F).db"'
docker start pyle
```

To restore, put both back — a database with the key from the same time —
check them with `pyle root-key check` and `pyle audit verify`, and start the
server.  A restored database brings back sessions and refresh tokens as they
were; `pyle sessions revoke --all` ends them if that is not wanted.

**If a backup leaks.**  The database alone gives away hashes (of sessions,
refresh tokens, client secrets, recovery codes and passwords) and secrets
sealed under the root key, none of them usable as they are.  The database
*with* the root key gives away more: whoever has both can make
forward-authentication cookies for every session still alive, read every
TOTP secret, search the recovery codes (50 bits each) against their HMACs,
and sign tokens with the keys they held.  Then:

```sh
pyle keys rotate                # announce fresh signing keys (a waiting next one leaked too)
pyle keys rotate                # make them current: the leaked ones only verify now…
pyle keys rotate                # …and then retire them: what they sign no longer verifies
pyle root-key rotate            # a new root key; the leaked one opens nothing any more
pyle sessions revoke --all      # end every session and refresh token
```

(and end the sessions in the services behind pyle, which these do not reach),

and take a fresh backup.  `root-key rotate` re-seals the signing keys and the
authenticator apps' secrets under a new random key in one transaction, and
zeroes the old key file's bytes — as far as the filesystem allows: a
copy-on-write filesystem, an SSD, a snapshot or a volume backup may keep
them, and a key file that is not writable (mode 0400) is left as it was, with
a warning.  So destroy every other copy of the old key yourself, in backups
too: a backup of the database together with the old key is the very leak
this is for.  Forward-authentication cookies made with the old
key stop verifying, so protected hosts send their users round the grant once
more, and recovery codes are deleted, because their HMACs are keyed by the
old key (each account page asks for new ones).  It cannot change what the
leak already gave away: the TOTP secrets themselves are the same, re-sealed,
so ask everyone to remove their authenticator apps and add them again, and
access tokens signed before keep verifying until they expire (an hour by
default).  A running server picks up the new key with its next request; a
request under way at that moment may fail once and can be retried, and an
authenticator app being set up has to be begun again.  The steps are one
transaction and one rename, under a lock on `<rootKeyFile>.lock`, so an
interruption at any point leaves either the old key or the new one in force:
the next `pyle` command or start finishes an interrupted rotation from the
pending file `<rootKeyFile>.new-<fingerprint>`, and refuses a key file that
belongs to neither (DESIGN.md §6.4).  The key file's directory must be
writable by pyle's user for the rotation, the lock and the pending file.

### Verifying access tokens in a service

A service in Lean copies `Pyle/Token/Verify.lean`, which needs only
`lean-biscuit`, fetches the root keys from `GET /biscuit/keys` (every one
listed, `next` and `previous` too) and refreshes them now and then, for
instance when a token fails under all of them:

```lean
open LeanBiscuit in
def roots (keys : List String) : List PublicKey :=  -- each "ed25519/<hex>"
  keys.filterMap fun k => do
    let hex ← k.dropPrefix? "ed25519/"
    return { algorithm := .ed25519, key := ← Bytes.ofHex? hex.toString }

match Pyle.Token.verify (roots published) "wiki" now bearer "allow if group(\"staff\");" with
| .ok who => -- who.subject, who.user, who.groups, who.amr, who.client, who.authTime, who.scopes
| .error why => -- 401
```

The service name is the client id the token was issued to: the token checks
that it is used there or at pyle and nowhere else.  A service in another
language verifies it with any biscuit library, giving the facts
`time(<now>)` and `audience("<client id>")` and reading `user`, `group` and
`amr` from the authority block only.  One that would rather not verify
anything asks `GET /userinfo` with the token.

Identify the user by the `subject` fact (`who.subject`, the account's
stable handle, the same as the ID token's `sub`), not by `user`: a name is
given again once `pyle user remove` frees it, and the next account of that
name is someone else.  Tokens issued before pyle stated `subject` lack it.

### diff-reviewer, taxis and orchestra

None of the three reads `Remote-User` or speaks OpenID Connect yet, so pyle
in front of them is a second gate, not single sign-on: their own sign-in
stays, and a pyle session alone does not sign anyone in to them.

- **diff-reviewer.**  Put the host behind `forward_auth`, with a policy such
  as `allow if group("admin");`, and bypass `/api/v1/*` and `/api/agent/v1/*`
  with `Bearer` as above: the API token (scripts, orchestra) and the agent
  token (injected by kleis) keep working, and on those paths they are the
  only barrier.  The password login, `POST /api/login`, is then behind pyle
  for anyone coming through Caddy, but still answers on diff-reviewer's own
  port (`127.0.0.1:8090` by default) to anything on that machine.  Add
  Caddy's address to `--trusted-proxy` as before.
- **taxis.**  Run it in private mode (`auth.private`): open mode answers reads
  with no credential, which would make any bypass a way to read everything.
  Bypass `/api/*` and `/mcp` with `Bearer` for bots, but not `/api/auth/*`,
  where the password and OAuth sign-ins are (add `not path /api/auth/*` to
  the matcher); on the bypassed paths, taxis's API tokens are the only
  barrier.  For sign-in through pyle, taxis needs an OpenID Connect provider
  of its own; the client for it would be `pyle client add taxis --name Taxis
  --redirect https://taxis.example.org/auth/pyle/callback --post-logout
  https://taxis.example.org/`, with the `groups` claim feeding
  `auth.readGroups`.
- **orchestra.**  The dashboard (`orchestrad dashboard`) takes its password
  as a cookie or as `Authorization: Bearer`, which the `orchestra` CLI and
  orchestra-app send.  Bypass `/api/v1/*` and `/sse/v1/*` with `Bearer` for
  them; there the bearer *is* the password, so every request on those paths
  is a guess at it that pyle never sees, and the password's length is the
  only barrier.  `POST /api/login` stays behind pyle.  A browser's SSE stream
  that reconnects after the forward-auth cookie has expired
  (`forwardAuthCookieSeconds`, eight hours, renewed by page loads) gets a
  redirect instead of events, and the page must be reloaded.