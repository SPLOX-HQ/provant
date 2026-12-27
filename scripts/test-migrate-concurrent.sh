#!/usr/bin/env bash
# Three provant processes start at once on one fresh Postgres database (`provant migrate`, the
# same migration run as a serving start): all three succeed, each migration is applied exactly
# once (one "migration applied" log line per version over the three), schema_version lists each
# version once, in order.
#
#   scripts/test-migrate-concurrent.sh postgres://user:pw@127.0.0.1:8400/postgres?sslmode=disable
set -euo pipefail
cd "$(dirname "$0")/.."
base=$1
db=provant_mig_$$
work=$(mktemp -d)
psql_do() { psql -q -v ON_ERROR_STOP=1 "$base" -c "$1"; }
url=$(echo "$base" | sed -E "s#/[^/?]+(\?|$)#/$db\1#")
cleanup() { psql_do "DROP DATABASE IF EXISTS $db WITH (FORCE)" >/dev/null 2>&1 || true; rm -rf "$work"; }
trap cleanup EXIT
psql_do "CREATE DATABASE $db"
for i in 1 2 3; do
  PROVANT_DB="$url" dist/provant migrate >"$work/out$i" 2>"$work/err$i" &
done
fail=0
for j in $(jobs -p); do wait "$j" || fail=1; done
[ $fail = 0 ] || { cat "$work"/err*; exit 1; }
n=$(ls internal/store/migrations/postgres/*.sql | wc -l)
applied=$(cat "$work"/err* | grep -o '"msg":"migration applied","version":[0-9]*' | grep -o '[0-9]*$' | sort -n)
echo "migration applied lines over the 3 processes: $(echo $applied)"
[ "$(echo "$applied" | wc -l)" = "$n" ] && [ "$(echo "$applied" | uniq | wc -l)" = "$n" ]
for i in 1 2 3; do
  echo "process $i: $(grep -c 'migration applied' "$work/err$i" || true) applied, schema_version $(python3 -c 'import json,sys; print([v["version"] for v in json.load(open(sys.argv[1]))["schema_version"]])' "$work/out$i")"
done
rows=$(psql -At "$url" -c "SELECT string_agg(version::text, ',' ORDER BY version) FROM schema_version")
expect=$(seq -s, 1 "$n")
[ "$rows" = "$expect" ]
echo "PASS 3 processes at once: each of $n migrations applied once, schema_version = [$rows]"
