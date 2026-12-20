#!/usr/bin/env bash
# End to end: a real `pyle serve` on a free port, driven over HTTP.
#
# Everything happens in a temporary directory, over plain HTTP on localhost --
# which pyle accepts as an issuer for development -- so the test needs no
# certificate and touches nothing of the invoking user's.  The administrative
# steps are the real commands; the browser, the passkey, the OpenID Connect
# clients, the device and the reverse proxy are scripts/e2e.py, which uses the
# Python standard library only.
set -uo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
WORK="$(mktemp -d)"
PYLE="$ROOT/.lake/build/bin/pyle"

PASS=0; FAIL=0
ok()   { PASS=$((PASS+1)); printf '  ok   %s\n' "$1"; }
bad()  { FAIL=$((FAIL+1)); printf '  FAIL %s\n' "$1"; [ $# -gt 1 ] && printf '       %s\n' "$2"; }
check(){ if [ "$1" = "0" ]; then ok "$2"; else bad "$2" "${3:-}"; fi; }

cleanup() {
  [ -n "${PYLE_PID:-}" ] && kill "$PYLE_PID" 2>/dev/null
  rm -rf "$WORK"
}
trap cleanup EXIT

free_port() { python3 -c 'import socket;s=socket.socket();s.bind(("127.0.0.1",0));print(s.getsockname()[1]);s.close()'; }

echo "== build"
(cd "$ROOT" && lake build pyle) > "$WORK/build.log" 2>&1
check $? "lake build pyle" "$(tail -20 "$WORK/build.log")"
[ -x "$PYLE" ] || { echo "no pyle binary at $PYLE"; exit 1; }

PORT="$(free_port)"
ISSUER="http://localhost:$PORT"
FA_HOST="app.localhost"
FA_OTHER="wiki.localhost"
FA_SECRET="forward-auth-secret-$(head -c 8 /dev/urandom | od -An -tx1 | tr -d ' \n')"
REDIRECT="http://127.0.0.1:9/callback"
BYE="http://127.0.0.1:9/bye"
export PYLE_CONFIG="$WORK/pyle.json"

# ---------------------------------------------------------------- config
cat > "$PYLE_CONFIG" <<EOF
{
  "issuer": "$ISSUER",
  "rpId": "localhost",
  "origins": ["$ISSUER"],
  "port": $PORT,
  "database": "data/pyle.db",
  "rootKeyFile": "data/root.key",
  "trustedProxies": ["127.0.0.1"],
  "devicePollSeconds": 1,
  "forwardAuthSecret": "$FA_SECRET",
  "forwardAuthHosts": {
    "$FA_HOST": "deny if path(\$p), \$p.starts_with(\"/admin\");\nallow if group(\"admin\");",
    "$FA_OTHER": "allow if user(\$u);"
  }
}
EOF

echo
echo "== first run"
grep -v '"forwardAuthSecret"' "$PYLE_CONFIG" > "$WORK/nosecret.json"
OUT="$("$PYLE" user list --config "$WORK/nosecret.json" 2>&1)"
[ $? -ne 0 ] && grep -q "needs 'forwardAuthSecret'" <<< "$OUT"
check $? "forward-auth hosts without the proxy's secret are refused" "$OUT"
"$PYLE" init > "$WORK/init.log" 2>&1
check $? "pyle init" "$(cat "$WORK/init.log")"
MODE="$(stat -c '%a' "$WORK/data/root.key" 2>/dev/null)"
[ "$MODE" = "600" ]; check $? "the root key is mode 0600" "got $MODE"
SIZE="$(stat -c '%s' "$WORK/data/root.key" 2>/dev/null)"
[ "$SIZE" = "32" ]; check $? "and 32 bytes" "got $SIZE"
"$PYLE" init > "$WORK/init2.log" 2>&1
[ $? -ne 0 ]; check $? "a second init does not replace it" "$(cat "$WORK/init2.log")"
MODE="$(stat -c '%a' "$WORK/data/pyle.db" 2>/dev/null)"
[ "$MODE" = "600" ]; check $? "the database is mode 0600" "got $MODE"

"$PYLE" keys rotate > "$WORK/rotate.log" 2>&1
check $? "pyle keys rotate" "$(cat "$WORK/rotate.log")"
"$PYLE" keys list > "$WORK/keys.log" 2>&1
for use in es256 rs256 biscuit; do
  grep -q "^$use	current" "$WORK/keys.log"
  check $? "a current $use key" "$(cat "$WORK/keys.log")"
done

INVITE="$("$PYLE" invite alice --group admin --ttl 1h 2>"$WORK/invite.err")"
check $? "pyle invite alice --group admin" "$(cat "$WORK/invite.err")"
case "$INVITE" in "$ISSUER/invite/"*) ok "the link is on the issuer";; *) bad "the link is on the issuer" "$INVITE";; esac

"$PYLE" client add app --name App --redirect "$REDIRECT" --post-logout "$BYE" \
  > "$WORK/client.log" 2>&1
check $? "pyle client add app" "$(cat "$WORK/client.log")"
SECRET="$(tail -1 "$WORK/client.log")"
[ -n "$SECRET" ] && ! grep -qF -- "$SECRET" "$WORK/data/pyle.db"
check $? "the secret is printed and only its hash kept"
"$PYLE" client add tv --public --name TV --redirect "http://127.0.0.1/cb" > "$WORK/tv.log" 2>&1
check $? "pyle client add tv --public" "$(cat "$WORK/tv.log")"
"$PYLE" client add vault --name Vault --redirect "$REDIRECT" --min-acr phr > "$WORK/vault.log" 2>&1
check $? "pyle client add vault --min-acr phr" "$(cat "$WORK/vault.log")"
for LEVEL in gold sfa https://refeds.org/profile/sfa; do
  OUT="$("$PYLE" client add odd --redirect "$REDIRECT" --min-acr "$LEVEL" 2>&1)"
  [ $? -ne 0 ] && grep -q "is not a level" <<< "$OUT"
  check $? "--min-acr $LEVEL is refused" "$OUT"
done
CLIENTS="$("$PYLE" client list 2>&1)"
grep -q "^app	confidential	ES256	min-acr: mfa" <<< "$CLIENTS"
check $? "pyle client list, with the mfa floor by default" "$CLIENTS"
grep -q "^vault	confidential	ES256	min-acr: phr" <<< "$CLIENTS"
check $? "and the minimum given" "$CLIENTS"

# ---------------------------------------------------------------- the server
"$PYLE" serve > "$WORK/pyle.log" 2>&1 &
PYLE_PID=$!
for _ in $(seq 100); do
  curl -s -o /dev/null "http://127.0.0.1:$PORT/healthz" && break
  sleep 0.1
done

echo
echo "== the server"
OUT="$(curl -s "http://127.0.0.1:$PORT/healthz")"
[ "$OUT" = '{"status":"ok"}' ]; check $? "/healthz answers" "$OUT"
grep -q "listening on 127.0.0.1:$PORT as $ISSUER" "$WORK/pyle.log"
check $? "pyle serve says where it listens" "$(cat "$WORK/pyle.log")"
HDRS="$(curl -s -D - -o /dev/null "http://127.0.0.1:$PORT/healthz")"
grep -qi "^content-security-policy: .*frame-ancestors 'none'" <<< "$HDRS"
check $? "every reply carries the CSP" "$HDRS"
grep -qi "^referrer-policy: no-referrer" <<< "$HDRS"
check $? "and Referrer-Policy" "$HDRS"
CODE="$(curl -s -o /dev/null -w '%{http_code}' "http://127.0.0.1:$PORT/nothing-here")"
[ "$CODE" = "404" ]; check $? "an unknown path is 404" "got $CODE"
for P in /forward-auth/ //forward-auth /forward-auth// /forward-auth/grant/; do
  CODE="$(curl -s -o /dev/null -w '%{http_code}' --path-as-is -H "X-Pyle-Forward-Auth: $FA_SECRET" \
    -H "X-Forwarded-Host: $FA_HOST" -H "X-Forwarded-Uri: /" "http://127.0.0.1:$PORT$P")"
  [ "$CODE" = "404" ]; check $? "$P is not the forward-auth check" "got $CODE"
done
CODE="$(curl -s -o /dev/null -w '%{http_code}' -X POST -H "Origin: http://evil.example" \
  "http://127.0.0.1:$PORT/logout")"
[ "$CODE" = "403" ]; check $? "a cross-origin POST is refused" "got $CODE"
CODE="$(curl -s -o /dev/null -w '%{http_code}' -X POST -H "Origin: $ISSUER" \
  -H 'Content-Type: application/json' --data-binary @<(head -c 100000 /dev/zero | tr '\0' a) \
  "http://127.0.0.1:$PORT/signin/webauthn/begin")"
[ "$CODE" = "413" ]; check $? "an oversized body is refused" "got $CODE"

python3 -I "$ROOT/scripts/e2e.py" --port "$PORT" --issuer "$ISSUER" --invite "$INVITE" \
  --user alice --client app --secret="$SECRET" --redirect "$REDIRECT" --post-logout "$BYE" \
  --public-client tv --fa-host "$FA_HOST" --fa-other "$FA_OTHER" \
  --fa-secret="$FA_SECRET" --counts "$WORK/counts" \
  --pyle "$PYLE" --root-key "$WORK/data/root.key"
if [ -f "$WORK/counts" ]; then
  read -r P F < "$WORK/counts"
  PASS=$((PASS+P)); FAIL=$((FAIL+F))
else
  bad "scripts/e2e.py reported its counts"
fi

echo
echo "== afterwards"
USERS="$("$PYLE" user list 2>&1)"
# Her passkey, and the one of her two authenticator apps the run left.
grep -q "^alice	groups: admin	authenticators: 2" <<< "$USERS"
check $? "pyle user list shows alice, her passkey and her authenticator app" "$USERS"
grep -q "^alice	.*	email: -	display name: -" <<< "$USERS"
check $? "and no email address or display name yet" "$USERS"
OUT="$("$PYLE" user set alice --email Alice@Example.org --display-name "Alice Example" 2>&1)"
check $? "pyle user set alice --email --display-name" "$OUT"
USERS="$("$PYLE" user list 2>&1)"
grep -q "^alice	.*	email: Alice@Example.org	display name: Alice Example$" <<< "$USERS"
check $? "pyle user list shows them" "$USERS"
OUT="$("$PYLE" user add bob --email alice@example.ORG 2>&1)"
[ $? -ne 0 ] && grep -q "already used by the account 'alice'" <<< "$OUT"
check $? "another account cannot have her address in another case" "$OUT"
OUT="$("$PYLE" user set alice --email a@b.org --no-email 2>&1)"
[ $? -eq 2 ]; check $? "--email and --no-email together are refused" "$OUT"
OUT="$("$PYLE" user set alice --email not-an-address 2>&1)"
[ $? -ne 0 ] && grep -q "not an acceptable email address" <<< "$OUT"
check $? "so is an address without an @" "$OUT"
OUT="$("$PYLE" user set alice --no-display-name 2>&1)"
check $? "pyle user set alice --no-display-name" "$OUT"
grep -q "^alice	.*	email: Alice@Example.org	display name: -$" <<< "$("$PYLE" user list 2>&1)"
check $? "clears only the display name"
OUT="$("$PYLE" user set alice --email "alice@exÄmple.org" 2>&1)"
[ $? -ne 0 ] && grep -q "email addresses must be ASCII" <<< "$OUT"
check $? "a non-ASCII address is refused" "$OUT"
OUT="$("$PYLE" user set alice --email alice@new.example.org --display-name $'Al‮ice' 2>&1)"
[ $? -ne 0 ] && grep -q "^alice	.*	email: Alice@Example.org	display name: -$" \
  <<< "$("$PYLE" user list 2>&1)"
check $? "a bad display name beside a good address changes neither" "$OUT"
for ARGS in "user add bob --no-email" "invite bob --no-display-name" \
    "user list --email a@b.org" "client list --display-name x"; do
  OUT="$("$PYLE" $ARGS 2>&1)"
  [ $? -eq 2 ]; check $? "pyle $ARGS is refused" "$OUT"
done
for G in "a,b" "a b" "-x"; do
  OUT="$("$PYLE" invite bob --group "$G" 2>&1)"
  [ $? -eq 2 ] && grep -q "is not a group name" <<< "$OUT"
  check $? "pyle invite --group '$G' is refused" "$OUT"
done
OUT="$("$PYLE" invite bob --ttl 91d 2>&1)"
[ $? -eq 2 ] && grep -q "an invitation lives at most 90 days" <<< "$OUT"
check $? "pyle invite --ttl 91d is refused" "$OUT"
OUT="$("$PYLE" client add odd --redirect "$REDIRECT" --scope openid --scope emails 2>&1)"
[ $? -ne 0 ] && grep -q "'emails' is not a scope pyle knows" <<< "$OUT" &&
  ! grep -q "^odd	" <<< "$("$PYLE" client list 2>&1)"
check $? "pyle client add with an unknown scope is refused" "$OUT"
grep -q "^app	confidential	ES256	min-acr: mfa	requires: -	" <<< "$("$PYLE" client list 2>&1)"
check $? "pyle client list: a client without groups admits everyone"
OUT="$("$PYLE" client add chat --redirect "$REDIRECT" --require-group zulip --require-group chat 2>&1)"
check $? "pyle client add --require-group" "$OUT"
grep -q "^chat	.*	requires: zulip,chat	" <<< "$("$PYLE" client list 2>&1)"
check $? "pyle client list shows the groups"
chat_hash() { python3 -I -c 'import sqlite3,sys;print(sqlite3.connect(sys.argv[1]).execute("SELECT hex(secret_hash) FROM clients WHERE id = ?", ("chat",)).fetchone()[0])' "$WORK/data/pyle.db"; }
HASH_BEFORE="$(chat_hash)"
OUT="$("$PYLE" client update chat --no-require-group 2>&1)"
[ $? -eq 0 ] && grep -q "admits every account" <<< "$OUT" &&
  grep -q "^chat	.*	requires: -	" <<< "$("$PYLE" client list 2>&1)"
check $? "pyle client update --no-require-group" "$OUT"
OUT="$("$PYLE" client update chat --require-group zulip 2>&1)"
[ $? -eq 0 ] && grep -q "^chat	.*	requires: zulip	" <<< "$("$PYLE" client list 2>&1)"
check $? "pyle client update --require-group" "$OUT"
[ -n "$HASH_BEFORE" ] && [ "$HASH_BEFORE" = "$(chat_hash)" ]
check $? "and the client keeps its secret"
grep -aqF "client chat: required groups: zulip,chat -> -" "$WORK"/data/pyle.db*
check $? "the audit log records the change"
for ARGS in "client update chat" "client update chat --require-group a --no-require-group" \
    "client list --require-group a" "user add bob --require-group a" \
    "client add x --redirect $REDIRECT --no-require-group" "client update chat --require-group a,b"; do
  OUT="$("$PYLE" $ARGS 2>&1)"
  [ $? -eq 2 ]; check $? "pyle $ARGS is refused" "$OUT"
done
OUT="$("$PYLE" client update nope --require-group a 2>&1)"
[ $? -eq 1 ] && grep -q "there is no client nope" <<< "$OUT"
check $? "pyle client update of an unknown client is refused" "$OUT"
"$PYLE" user set alice --email alice@new.example.org > /dev/null 2>&1
grep -aqF "email: none -> Alice@Example.org" "$WORK"/data/pyle.db* &&
  grep -aqF "email: Alice@Example.org -> alice@new.example.org" "$WORK"/data/pyle.db* &&
  grep -aqF 'display name: "Alice Example" -> none' "$WORK"/data/pyle.db*
check $? "the audit log records the old and the new values"

echo
echo "== the root key file"
KEY="$WORK/data/root.key"
pending() { ls "$KEY".new-* 2>/dev/null; }
cp "$KEY" "$WORK/key.current"
head -c 32 /dev/urandom > "$KEY.new-0123456789abcdef"
OUT="$("$PYLE" root-key check 2>&1)"
[ $? -eq 0 ] && cmp -s "$KEY" "$WORK/key.current"
check $? "a stray pending key from a rotation that never committed is ignored" "$OUT"
OUT="$("$PYLE" root-key rotate 2>&1)"
check $? "and the next rotation removes it" "$OUT"
[ -z "$(pending)" ] && ! cmp -s "$KEY" "$WORK/key.current"
check $? "leaving only the new key" "$(pending)"
grep -q "zeroed, as far as the filesystem allows" <<< "$OUT"
check $? "saying the old key's zeroing is best effort" "$OUT"
# Committed, not installed: the database records the key now pending under
# its fingerprint, and the key file still holds the one before.
FP="$("$PYLE" root-key check 2>&1 | sed -n 's/.*(fingerprint \([0-9a-f]*\)).*/\1/p')"
[ -n "$FP" ]; check $? "pyle root-key check shows the fingerprint" "$FP"
cp "$KEY" "$WORK/key.committed"
mv "$KEY" "$KEY.new-$FP"
cp "$WORK/key.current" "$KEY"
OUT="$("$PYLE" root-key check 2>&1)"
[ $? -eq 0 ] && cmp -s "$KEY" "$WORK/key.committed" && [ -z "$(pending)" ]
check $? "a rotation that committed and stopped is finished by the next command" "$OUT"
grep -q "finished an interrupted root-key rotation" <<< "$OUT"
check $? "saying so" "$OUT"
cp "$WORK/key.current" "$KEY"
OUT="$("$PYLE" keys rotate es256 2>&1)"
[ $? -ne 0 ] && grep -q "is not the one this database is sealed under" <<< "$OUT"
check $? "a key file that is not the database's is refused" "$OUT"
cp "$WORK/key.committed" "$KEY"
"$PYLE" root-key check > /dev/null 2>&1
check $? "and accepted again once the right one is back"
CODE="$(curl -s -o /dev/null -w '%{http_code}' "http://127.0.0.1:$PORT/healthz")"
[ "$CODE" = "200" ]; check $? "the server followed every rotation" "got $CODE"

echo
echo "== removing an account"
OUT="$("$PYLE" user remove alice 2>&1)"
[ $? -eq 2 ] && grep -q -- "--yes" <<< "$OUT"
check $? "pyle user remove asks for --yes" "$OUT"
OUT="$("$PYLE" user remove alice --yes 2>&1)"
check $? "pyle user remove alice --yes" "$OUT"
! grep -q "^alice	" <<< "$("$PYLE" user list 2>&1)"
check $? "and she is gone"
OUT="$("$PYLE" user list --yes 2>&1)"
[ $? -eq 2 ]; check $? "--yes elsewhere is refused" "$OUT"
for EVENT in root-key-rotated sessions-revoked user-removed; do
  grep -aqF "$EVENT" "$WORK"/data/pyle.db*
  check $? "the audit log records $EVENT"
done
grep -aqF "email: alice@new.example.org; " "$WORK"/data/pyle.db*
check $? "the removal is recorded with her address"

echo
echo "== clients declared in the configuration"
# A second deployment of its own, so that its clients are the only ones.
D="$WORK/declared"
mkdir -p "$D/secrets"
D_PORT="$(free_port)"
D_SECRET="declared-secret-$(head -c 16 /dev/urandom | od -An -tx1 | tr -d ' \n')"
printf '%s\n' "$D_SECRET" > "$D/secrets/files"
sha() { printf '%s' "$1" | sha256sum | cut -d' ' -f1; }
OUT="$(printf '%s\n' "$D_SECRET" | "$PYLE" client hash-secret 2>&1)"
[ "$OUT" = "$(sha "$D_SECRET")" ]
check $? "pyle client hash-secret prints the SHA-256 of the secret, as sha256sum does" "$OUT"
OUT="$(printf 'too-short\n' | "$PYLE" client hash-secret 2>&1)"
[ $? -ne 0 ] && grep -q "fewer than 32 characters" <<< "$OUT" && ! grep -q "too-short" <<< "$OUT"
check $? "pyle client hash-secret refuses a short secret, without showing it" "$OUT"
HASH_SECRET="hashed-secret-$(head -c 16 /dev/urandom | od -An -tx1 | tr -d ' \n')"
HASH="$(printf '%s' "$HASH_SECRET" | "$PYLE" client hash-secret)"
cat > "$D/clients.json" <<EOF
{
  "files": {"name": "Files", "redirectUris": ["$REDIRECT"], "postLogoutUris": ["$BYE"],
            "scopes": ["openid", "email"], "rs256": true, "minAcr": "phr",
            "requireGroups": ["sftp"], "secretFile": "secrets/files"},
  "zulip": {"name": "Zulip", "redirectUris": ["$REDIRECT"], "secretHash": "$HASH"},
  "tv": {"name": "TV", "redirectUris": ["http://127.0.0.1/cb"], "public": true}
}
EOF
d_config() {
  cat > "$D/pyle.json" <<EOF
{
  "issuer": "http://localhost:$D_PORT",
  "rpId": "localhost",
  "origins": ["http://localhost:$D_PORT"],
  "port": $D_PORT,
  "database": "pyle.db",
  "rootKeyFile": "root.key",
  "clients": "clients.json"$1
}
EOF
}
# Start the second server, wait until it answers (or stops), and stop it.
d_serve() {
  "$PYLE" serve --config "$D/pyle.json" > "$D/serve.log" 2>&1 &
  D_PID=$!
  for _ in $(seq 100); do
    curl -s -o /dev/null "http://127.0.0.1:$D_PORT/healthz" && break
    kill -0 "$D_PID" 2>/dev/null || break
    sleep 0.1
  done
  kill "$D_PID" 2>/dev/null; wait "$D_PID" 2>/dev/null
}
dp() { "$PYLE" "$@" --config "$D/pyle.json"; }
d_hash() { python3 -I -c 'import sqlite3,sys;print(sqlite3.connect(sys.argv[1]).execute("SELECT lower(hex(secret_hash)) FROM clients WHERE id = ?", (sys.argv[2],)).fetchone()[0])' "$D/pyle.db" "$1"; }
d_config ""
dp init > "$D/init.log" 2>&1
check $? "pyle init with declared clients" "$(cat "$D/init.log")"
dp client add manual --public --redirect "$REDIRECT" > /dev/null 2>&1
check $? "a client registered by hand alongside"
d_serve
grep -q "pyle: client files: registered from the configuration, confidential, RS256, min-acr phr" \
  "$D/serve.log"
check $? "pyle serve registers the declared clients and says so" "$(cat "$D/serve.log")"
chmod 644 "$D/secrets/files"
d_serve
grep -q "pyle: warning: the secretFile of the client 'files' .* is readable by its group or by everyone (mode 644)" \
  "$D/serve.log"
check $? "pyle serve warns about a secret file others may read" "$(cat "$D/serve.log")"
chmod 600 "$D/secrets/files"
CLIENTS="$(dp client list 2>&1)"
grep -q "^files	confidential	RS256	min-acr: phr	requires: sftp	.*	declared: yes$" <<< "$CLIENTS" &&
  grep -q "^zulip	confidential	.*	declared: yes$" <<< "$CLIENTS" &&
  grep -q "^tv	public	.*	declared: yes$" <<< "$CLIENTS" &&
  grep -q "^manual	public	.*	declared: no$" <<< "$CLIENTS"
check $? "pyle client list marks the declared clients" "$CLIENTS"
[ "$(d_hash files)" = "$(sha "$D_SECRET")" ] && [ "$(d_hash zulip)" = "$HASH" ]
check $? "a secret file's secret and a secret hash are stored as the same hash"
for ARGS in "client add files --redirect $REDIRECT" "client update files --no-require-group" \
    "client remove files"; do
  OUT="$(dp $ARGS 2>&1)"
  [ $? -eq 1 ] && grep -q "the client 'files' is declared in the configuration file" <<< "$OUT"
  check $? "pyle $ARGS is refused" "$OUT"
done
[ "$(d_hash files)" = "$(sha "$D_SECRET")" ]
check $? "and the secret stays"
d_serve
! grep -q "pyle: client" "$D/serve.log" && ! grep -q "warning" "$D/serve.log"
check $? "a second start with the same configuration changes nothing" "$(cat "$D/serve.log")"
D_SECRET2="declared-secret-$(head -c 16 /dev/urandom | od -An -tx1 | tr -d ' \n')"
printf '%s' "$D_SECRET2" > "$D/secrets/files"
d_serve
grep -q "pyle: client files: from the configuration: secret replaced$" "$D/serve.log" &&
  [ "$(d_hash files)" = "$(sha "$D_SECRET2")" ]
check $? "a new secret file rotates the secret on the next start" "$(cat "$D/serve.log")"
grep -q "pyle: client files: its authentication changed, so 0 authorization codes, 0 refresh-token families and 0 device codes issued under the old one are revoked$" \
  "$D/serve.log"
check $? "and revokes what was issued under the old one" "$(cat "$D/serve.log")"
cp "$D/clients.json" "$D/clients.json.all"
python3 -I -c 'import json,sys;p=sys.argv[1];c=json.load(open(p));del c["tv"];json.dump(c,open(p,"w"))' \
  "$D/clients.json"
d_serve
grep -q "pyle: warning: the client 'tv' is no longer declared in the configuration, but stays registered" \
  "$D/serve.log" && grep -q "pyle: client tv: no longer declared" "$D/serve.log" &&
  grep -q "^tv	public	.*	declared: no$" <<< "$(dp client list 2>&1)"
check $? "a client taken out of the configuration stays, with a warning" "$(cat "$D/serve.log")"
mv "$D/clients.json.all" "$D/clients.json"
d_config ', "exclusiveClients": true'
d_serve
grep -q "pyle: client manual: removed" "$D/serve.log" &&
  ! grep -q "^manual	" <<< "$(dp client list 2>&1)"
check $? "exclusiveClients removes the client registered by hand" "$(cat "$D/serve.log")"
for S in "$D_SECRET" "$D_SECRET2" "$HASH_SECRET"; do
  ! grep -aqF -- "$S" "$D"/pyle.db* "$D/serve.log"
  check $? "no secret is in the database, its audit log or the server's output"
done
OUT="$(dp audit verify 2>&1)"
check $? "the audit log of the reconciliations is an unbroken chain" "$OUT"
printf 'short\n' > "$D/secrets/files"
"$PYLE" serve --config "$D/pyle.json" > "$D/serve.log" 2>&1
[ $? -ne 0 ] && grep -q "the secretFile of the client 'files'" "$D/serve.log" &&
  ! grep -q "short$" "$D/serve.log"
check $? "a secret file that is too short stops the start, without showing it" \
  "$(cat "$D/serve.log")"
sed -i 's/"redirectUris"/"redirectUri"/' "$D/clients.json"
OUT="$(dp client list 2>&1)"
[ $? -ne 0 ] && grep -q "'redirectUri' is not a key of a client" <<< "$OUT"
check $? "an unknown key in a client is refused" "$OUT"

kill -0 "$PYLE_PID" 2>/dev/null
check $? "the server is still running"
# Only the oversized body above may have failed a connection.
CONN="$(grep "pyle: connection" "$WORK/pyle.log" | grep -v "Entity too large")"
[ -z "$CONN" ]; check $? "and logged no connection failures" "$CONN"
OUT="$("$PYLE" audit verify 2>&1)"
check $? "pyle audit verify" "$OUT"
grep -q "form an unbroken chain" <<< "$OUT"
check $? "the audit log is an unbroken chain" "$OUT"
grep -qF -- "$SECRET" "$WORK/data/pyle.db"
[ $? -ne 0 ]; check $? "the database never contains the client secret"

echo
if [ "$FAIL" -eq 0 ]; then
  echo "$PASS checks passed"
  exit 0
else
  echo "$PASS passed, $FAIL FAILED"
  echo "--- pyle log ---"; tail -30 "$WORK/pyle.log"
  exit 1
fi