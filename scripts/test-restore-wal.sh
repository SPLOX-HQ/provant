#!/usr/bin/env bash
# scripts/restore.sh on SQLite sets the old database aside as PATH.before-restore, with every
# committed charge in it, also those that were only in its -wal file.
#
# A gateway on a SQLite database serves charges; it is killed (-9) while its last commits are
# still only in the -wal (checked: the main file alone lacks them); a backup taken before them is
# restored over it. The kept PATH.before-restore, copied alone (no -wal, no -shm) and opened, has
# every ledger row of before the kill, and a gateway on it answers the same report.
#
#   scripts/test-restore-wal.sh
#
# The gateway listens on 127.0.0.1:PORT_GW and the mock provider on PORT_MOCK (scripts/ports.sh);
# both are stopped when it ends.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/ports.sh
. scripts/fill.sh
GW=127.0.0.1:$PORT_GW
MOCK=127.0.0.1:$PORT_MOCK
work=$(mktemp -d)
pids=()
cleanup() {
  for p in "${pids[@]}"; do kill -9 "$p" 2>/dev/null || true; done
  wait 2>/dev/null || true
  rm -rf "$work"
}
trap cleanup EXIT
umask 077
TOKEN=$(head -c 18 /dev/urandom | od -An -tx1 | tr -d ' \n')
echo "mock-provider-key" >"$work/mock.key"
sed -e "s#MOCK_URL#http://$MOCK#g" -e "s#MOCK_KEY_FILE#$work/mock.key#" -e "s#\"listen\": \"127.0.0.1:0\"#\"listen\": \"$GW\"#" -e "s#HOOK_URL##" \
  internal/gateway/testdata/e2e.json >"$work/provant.json"
MOCK_LISTEN=$MOCK dist/mockupstream >"$work/mock.log" 2>&1 &
pids+=($!)

start_gw() { # db url
  PROVANT_DB="$1" PROVANT_ADMIN_TOKEN="$TOKEN" PROVANT_LOG_LEVEL=warn PROVANT_ALLOW_EXAMPLE_KEYS=1 \
    dist/provant "$work/provant.json" >>"$work/gw.log" 2>&1 &
  GWPID=$!
  pids+=($GWPID)
  for _ in $(seq 1 60); do curl -fsS "http://$GW/readyz" >/dev/null 2>&1 && return 0; sleep 0.5; done
  echo "gateway did not become ready"; tail -20 "$work/gw.log"; return 1
}
admin() { curl -fsS "http://$GW$1" -H "Authorization: Bearer $TOKEN"; }
report() { for by in user day deployment; do admin "/v1/admin/reports/spend?by=$by&from=0&to=4102444800"; echo; done; }
rows() { # ledger rows of the file $1 opened alone (a copy of it in a directory of its own)
  local d
  d=$(mktemp -d -p "$work")
  cp "$1" "$d/db"
  python3 -c 'import sqlite3,sys; c=sqlite3.connect(sys.argv[1]); print(c.execute("SELECT count(*) FROM ledger").fetchone()[0])' "$d/db"
}

DB=$work/live.db
start_gw "sqlite:$DB"
fill
kill "$GWPID" # a clean stop folds the -wal in: from here on it holds only what comes next
wait "$GWPID" 2>/dev/null || true
start_gw "sqlite:$DB"
./scripts/backup.sh "sqlite:$DB" "$work/backup.bin" >/dev/null
for i in $(seq 1 40); do
  curl -fsS -o /dev/null "http://$GW/v1/chat/completions" -H 'Authorization: Bearer sk-app-e2e' -H 'content-type: application/json' \
    -d "{\"model\":\"default\",\"max_tokens\":100,\"user\":\"bob\",\"messages\":[{\"role\":\"user\",\"content\":\"after the backup $i\"}]}"
done
report >"$work/before.txt"
n_before=$(python3 -c 'import sqlite3,sys; c=sqlite3.connect(sys.argv[1]); print(c.execute("SELECT count(*) FROM ledger").fetchone()[0])' "$DB")
kill -9 "$GWPID"
wait "$GWPID" 2>/dev/null || true
n_main=$(rows "$DB")
wal=$(stat -c %s "$DB-wal" 2>/dev/null || echo 0)
echo "ledger rows before the kill: $n_before; in the main file alone after kill -9: $n_main; -wal: $wal bytes"
if [ "$n_main" -ge "$n_before" ]; then
  echo "FAIL the charges were checkpointed before the kill: the test needs them in the -wal only"; exit 1
fi
./scripts/restore.sh "sqlite:$DB" "$work/backup.bin"
n_kept=$(rows "$DB.before-restore")
n_restored=$(rows "$DB")
echo "after restore.sh: PATH.before-restore opened alone has $n_kept rows; the restored PATH $n_restored"
if [ "$n_kept" -ne "$n_before" ]; then
  echo "FAIL PATH.before-restore lost $((n_before - n_kept)) committed charges"; exit 1
fi
mkdir "$work/kept"
cp "$DB.before-restore" "$work/kept/alone.db"
start_gw "sqlite:$work/kept/alone.db"
report >"$work/kept.txt"
kill "$GWPID"
wait "$GWPID" 2>/dev/null || true
if ! cmp -s "$work/before.txt" "$work/kept.txt"; then
  echo "FAIL the report of the kept copy differs:"; diff "$work/before.txt" "$work/kept.txt" | head -20; exit 1
fi
echo "PASS restore.sh on SQLite: $((n_before - n_main)) charges committed only in the -wal at the kill are in PATH.before-restore opened alone ($n_kept rows, as before the kill); a gateway on it answers the same report by user, day and deployment"
