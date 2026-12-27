#!/usr/bin/env bash
# Tests the .env that scripts/init-env.sh writes: a new .env holds a random admin token and a random
# app key (sk-app- and 48 hex digits), mode 600, and neither is printed; an older .env without
# PROVANT_APP_KEY gets that one line added and every other byte kept; a .env that has one is left as
# it is; two runs never give the same key.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
fail() { echo "FAIL $*"; exit 1; }

mkdir "$work/a"
out=$(scripts/init-env.sh "$work/a")
key=$(sed -n 's/^PROVANT_APP_KEY=//p' "$work/a/.env")
tok=$(sed -n 's/^PROVANT_ADMIN_TOKEN=//p' "$work/a/.env")
[[ "$key" =~ ^sk-app-[0-9a-f]{48}$ ]] || fail "the app key is not sk-app- and 48 hex digits"
[ ${#tok} -eq 48 ] || fail "the admin token is not 48 hex digits"
[ "$(stat -c %a "$work/a/.env")" = 600 ] || fail ".env is not mode 600"
for v in PROVANT_ADMIN_TOKEN PROVANT_STATE_SECRET PROVANT_WEBHOOK_SECRET POSTGRES_PASSWORD; do
  grep -q "^$v=." "$work/a/.env" || fail "$v missing"
done
grep -qF "$key" <<<"$out" && fail "the app key was printed"
grep -qF "$tok" <<<"$out" && fail "the admin token was printed"
grep -q 'sk-app-' "provant.example.json" "provant.mock.json" && fail "a shipped config holds a literal app key"
echo "PASS new .env: random admin token and app key (sk-app- + 48 hex), mode 600, nothing printed"

mkdir "$work/b"
printf 'PROVANT_ADMIN_TOKEN=old-token\nPROVANT_STATE_SECRET=old-state\nPOSTGRES_PASSWORD=old-pg' >"$work/b/.env"
cp "$work/b/.env" "$work/b/before"
out=$(scripts/init-env.sh "$work/b")
key2=$(sed -n 's/^PROVANT_APP_KEY=//p' "$work/b/.env")
[[ "$key2" =~ ^sk-app-[0-9a-f]{48}$ ]] || fail "no app key added to the older .env"
[ "$key2" != "$key" ] || fail "two runs gave the same key"
head -n 3 "$work/b/.env" | cmp -s - <(cat "$work/b/before"; echo) || fail "the older .env's lines changed"
[ "$(wc -l <"$work/b/.env")" = 4 ] || fail "more than the app key line was added"
grep -qF "$key2" <<<"$out" && fail "the added app key was printed"
echo "PASS older .env without PROVANT_APP_KEY: the key added, every other line kept"

cp "$work/b/.env" "$work/b/after1"
scripts/init-env.sh "$work/b" >/dev/null
cmp -s "$work/b/.env" "$work/b/after1" || fail "a .env with an app key was changed"
echo "PASS .env with PROVANT_APP_KEY: unchanged"
