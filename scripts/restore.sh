#!/usr/bin/env bash
# Restores a backup of scripts/backup.sh (docs/OPERATIONS.md). Stop every gateway replica on the
# target database first; start them again after: they apply any newer migration at start.
#
#   scripts/restore.sh [DB_URL] FILE
#
# DB_URL defaults to $PROVANT_DB.
#   postgres://...   pg_restore into that database, one transaction: --clean --if-exists drops
#                    provant's tables first, so the target may be empty or a previous copy. Uses
#                    the host's pg_restore, else the postgres:16-alpine image's.
#   sqlite:PATH      the file becomes PATH. An existing PATH is kept as PATH.before-restore unless
#                    FORCE=1 overwrites it: its -wal is checkpointed into it first (sqlite3, else
#                    python3), and its -wal and -shm move with it (PATH.before-restore-wal, -shm), so
#                    the kept copy holds every charge committed before the gateway stopped, even
#                    after a kill -9 or a crash left the last commits only in the -wal.
set -euo pipefail
cd "$(dirname "$0")/.."
if [ $# -eq 2 ]; then url=$1; in=$2; elif [ $# -eq 1 ]; then url=${PROVANT_DB:?PROVANT_DB or a DB_URL}; in=$1; else
  echo "usage: $0 [DB_URL] FILE" >&2; exit 2; fi
[ -r "$in" ] || { echo "no backup at $in" >&2; exit 1; }
case "$url" in
  postgres://*|postgresql://*)
    if command -v pg_restore >/dev/null 2>&1 && pg_restore --list "$in" >/dev/null 2>&1; then
      pg_restore --clean --if-exists --no-owner --no-privileges --single-transaction --exit-on-error -d "$url" "$in"
    else
      docker run --rm -i --name "${ACCEPT_NAME_PREFIX:-provant-}pg_restore-$$" --network host postgres:16-alpine \
        pg_restore --clean --if-exists --no-owner --no-privileges --single-transaction --exit-on-error -d "$url" <"$in"
    fi
    ;;
  sqlite:*)
    path=${url#sqlite:}
    if [ -e "$path" ]; then
      if [ -n "${FORCE:-}" ]; then
        rm -f "$path" "$path-wal" "$path-shm"
      else
        # The last commits may be only in the -wal: checkpoint them into the file.
        if command -v sqlite3 >/dev/null 2>&1; then
          sqlite3 "$path" ".timeout 10000" "PRAGMA wal_checkpoint(TRUNCATE);" >/dev/null
        elif command -v python3 >/dev/null 2>&1; then
          python3 -c 'import sqlite3,sys; c=sqlite3.connect(sys.argv[1], timeout=10); c.execute("PRAGMA wal_checkpoint(TRUNCATE)").fetchall(); c.close()' "$path"
        else
          echo "no sqlite3 nor python3: the -wal and -shm are kept beside $path.before-restore, unmerged" >&2
        fi
        mv "$path" "$path.before-restore"
        for s in -wal -shm; do
          if [ -e "$path$s" ]; then mv "$path$s" "$path.before-restore$s"; fi
        done
      fi
    fi
    umask 077
    cp "$in" "$path.tmp" && mv "$path.tmp" "$path"
    ;;
  *) echo "database url must start with postgres:// or sqlite:" >&2; exit 2 ;;
esac
echo "restored $in into $(echo "$url" | sed -E 's#//[^@/]*@#//***@#')"
