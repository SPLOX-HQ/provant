#!/usr/bin/env bash
# Backs up provant's database (docs/OPERATIONS.md).
#
#   scripts/backup.sh [DB_URL] FILE
#
# DB_URL defaults to $PROVANT_DB.
#   postgres://...   pg_dump --format=custom (one consistent snapshot; the gateway keeps serving).
#                    Uses the host's pg_dump when its major version is the server's or newer, else
#                    pg_dump of the postgres:16-alpine image (docker, host network).
#   sqlite:PATH      a consistent copy while the gateway serves: sqlite3 .backup when the sqlite3
#                    CLI exists, else `provant backup` (VACUUM INTO) of $PROVANT_BIN (default
#                    dist/provant).
# The file is written with mode 0600: it holds the ledger, users and key hashes.
set -euo pipefail
cd "$(dirname "$0")/.."
if [ $# -eq 2 ]; then url=$1; out=$2; elif [ $# -eq 1 ]; then url=${PROVANT_DB:?PROVANT_DB or a DB_URL}; out=$1; else
  echo "usage: $0 [DB_URL] FILE" >&2; exit 2; fi
[ ! -e "$out" ] || { echo "$out exists" >&2; exit 1; }
umask 077
case "$url" in
  postgres://*|postgresql://*)
    if command -v pg_dump >/dev/null 2>&1 && pg_dump --format=custom --no-owner --no-privileges -f "$out" "$url" 2>"$out.err"; then
      rm -f "$out.err"
    else
      echo "host pg_dump unavailable or older than the server ($(head -c 200 "$out.err" 2>/dev/null)); using postgres:16-alpine" >&2
      rm -f "$out" "$out.err"
      docker run --rm --name "${ACCEPT_NAME_PREFIX:-provant-}pg_dump-$$" --network host postgres:16-alpine pg_dump --format=custom --no-owner --no-privileges "$url" >"$out"
    fi
    ;;
  sqlite:*)
    path=${url#sqlite:}
    [ -f "$path" ] || { echo "no database at $path" >&2; exit 1; }
    if command -v sqlite3 >/dev/null 2>&1; then
      sqlite3 "$path" ".timeout 10000" ".backup '$out'"
    else
      PROVANT_DB="$url" "${PROVANT_BIN:-dist/provant}" backup "$out" >/dev/null
    fi
    ;;
  *) echo "database url must start with postgres:// or sqlite:" >&2; exit 2 ;;
esac
chmod 600 "$out"
echo "backup of $(echo "$url" | sed -E 's#//[^@/]*@#//***@#') written to $out ($(du -h "$out" | cut -f1))"
