#!/usr/bin/env bash
# The restore test: a database with data (scripts/fill.sh, then more traffic after a restart), the
# core's report and every counter read through a running gateway, a backup taken while it serves, a
# restore into a fresh database, a gateway started on the restored one: the report and the counters
# are the same.
#
#   scripts/test-backup-restore.sh sqlite
#   scripts/test-backup-restore.sh postgres postgres://user:pw@127.0.0.1:8400/postgres?sslmode=disable
#
# The gateway listens on 127.0.0.1:PORT_GW and the mock provider on PORT_MOCK (scripts/ports.sh);
# both are stopped when it ends.
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$(pwd)
. scripts/ports.sh
. scripts/fill.sh
kind=$1
base=${2:-}
GW=127.0.0.1:$PORT_GW
MOCK=127.0.0.1:$PORT_MOCK
work=$(mktemp -d)
pids=()
cleanup() {
  for p in "${pids[@]}"; do kill "$p" 2>/dev/null || true; done
  wait 2>/dev/null || true
  if [ "$kind" = postgres ]; then
    for d in provant_bk_a provant_bk_b; do psql_do "DROP DATABASE IF EXISTS $d WITH (FORCE)" >/dev/null 2>&1 || true; done
  fi
  rm -rf "$work"
}
trap cleanup EXIT
umask 077
TOKEN=$(head -c 18 /dev/urandom | od -An -tx1 | tr -d ' \n')
echo "mock-provider-key" >"$work/mock.key"
sed -e "s#MOCK_URL#http://$MOCK#g" -e "s#MOCK_KEY_FILE#$work/mock.key#" -e "s#\"listen\": \"127.0.0.1:0\"#\"listen\": \"$GW\"#" -e "s#HOOK_URL##" \
  internal/gateway/testdata/e2e.json >"$work/provant.json"

psql_do() { # one statement on the base database
  if command -v psql >/dev/null 2>&1; then psql -q -v ON_ERROR_STOP=1 "$base" -c "$1"
  else docker run --rm --name "${ACCEPT_NAME_PREFIX:-provant-}psql-$$-$RANDOM" --network host postgres:16-alpine psql -q -v ON_ERROR_STOP=1 "$base" -c "$1"; fi
}
db_url() { echo "$base" | sed -E "s#/[^/?]+(\?|$)#/$1\1#"; }

MOCK_LISTEN=$MOCK dist/mockupstream >"$work/mock.log" 2>&1 &
pids+=($!)

start_gw() { # db url
  # The config uses sk-app-e2e: allowed on loopback with PROVANT_ALLOW_EXAMPLE_KEYS=1.
  PROVANT_DB="$1" PROVANT_ADMIN_TOKEN="$TOKEN" PROVANT_LOG_LEVEL=warn PROVANT_ALLOW_EXAMPLE_KEYS=1 \
    dist/provant "$work/provant.json" >>"$work/gw.log" 2>&1 &
  GWPID=$!
  pids+=($GWPID)
  for _ in $(seq 1 60); do curl -fsS "http://$GW/readyz" >/dev/null 2>&1 && return 0; sleep 0.5; done
  echo "gateway did not become ready"; tail -20 "$work/gw.log"; return 1
}
stop_gw() { kill "$GWPID"; wait "$GWPID" 2>/dev/null || true; }
admin() { curl -fsS "http://$GW$1" -H "Authorization: Bearer $TOKEN" "${@:2}"; }
# The core's report by user, by account and by day, and each user's usage (the counters as the
# core reads them), over everything.
snapshot() {
  for by in user account day route deployment; do admin "/v1/admin/reports/spend?by=$by&from=0&to=4102444800"; echo; done
  for u in alice bob carol dave erin; do admin "/v1/admin/users/$u/usage?at=$1"; echo; done
  admin "/v1/admin/balances/user:erin" | python3 -c 'import json,sys; d=json.load(sys.stdin); print(d["balance_exact"])'
}

case "$kind" in
  sqlite)
    A="sqlite:$work/a.db"; B="sqlite:$work/b.db"
    ;;
  postgres)
    [ -n "$base" ] || { echo "postgres needs a base URL" >&2; exit 2; }
    for d in provant_bk_a provant_bk_b; do psql_do "DROP DATABASE IF EXISTS $d WITH (FORCE)"; psql_do "CREATE DATABASE $d"; done
    A=$(db_url provant_bk_a); B=$(db_url provant_bk_b)
    ;;
  *) echo "usage: $0 sqlite | postgres BASE_URL" >&2; exit 2 ;;
esac

start_gw "$A"
fill
stop_gw
start_gw "$A"
# more traffic after the restart
for i in 1 2 3; do
  curl -fsS -o /dev/null "http://$GW/v1/chat/completions" -H 'Authorization: Bearer sk-app-e2e' -H 'content-type: application/json' \
    -d "{\"model\":\"default\",\"max_tokens\":100,\"user\":\"bob\",\"messages\":[{\"role\":\"user\",\"content\":\"before backup $i tokens:3000\"}]}"
done
at=$(date +%s)
snapshot "$at" >"$work/before.txt"
./scripts/backup.sh "$A" "$work/backup.bin"
stop_gw
./scripts/restore.sh "$B" "$work/backup.bin"
start_gw "$B"
snapshot "$at" >"$work/after.txt"
stop_gw
if ! cmp -s "$work/before.txt" "$work/after.txt"; then
  echo "report differs after restore:"; diff "$work/before.txt" "$work/after.txt" | head -20; exit 1
fi
rows=$(grep -o '"requests":[0-9]*' "$work/before.txt" | head -1)
echo "PASS backup/restore on $kind: report by user/account/day/route/deployment, 5 users' usage and a balance equal before the backup and after the restore into a fresh database ($rows in the first group, $(wc -c <"$work/before.txt") bytes compared)"
