#!/usr/bin/env bash
# The table of every environment variable stays complete (docs/OPERATIONS.md, "Environment
# variables"). Lists every PROVANT_* name in the code of the shipped binary (the non-test Go files
# of the packages dist/provant is built from, comment lines left out) and fails when one is in
# neither that table nor, for an exporter variable, the table of docs/EXPORT.md's "Configuration".
# A _FILE form counts by its base name. A name the table lists that no code reads fails too.
set -euo pipefail
cd "$(dirname "$0")/.."
ops=docs/OPERATIONS.md
exp=docs/EXPORT.md
table_names() { # file, heading: the PROVANT_* names of the first column of the tables under it
  H="$2" awk '$0 == ENVIRON["H"] { on = 1; next } on && /^## / { exit } on && /^\| `PROVANT_/' "$1" |
    cut -d'|' -f2 | grep -oE 'PROVANT_[A-Z0-9_]*[A-Z0-9]' | sort -u
}
documented=$( (table_names $ops '## Environment variables'; table_names $exp '## Configuration') | sort -u)
[ "$(wc -l <<<"$documented")" -ge 30 ] || { echo "FAIL the tables were not found ($(wc -l <<<"$documented") names)"; exit 1; }
files=$(go list -deps -f '{{if not .Standard}}{{$d := .Dir}}{{range .GoFiles}}{{$d}}/{{.}} {{end}}{{range .CgoFiles}}{{$d}}/{{.}} {{end}}{{end}}' ./cmd/provant)
# shellcheck disable=SC2086
read_names=$(grep -h -v -E '^[[:space:]]*//' $files | grep -oE 'PROVANT_[A-Z0-9_]*[A-Z0-9]' | sort -u)
missing=()
for v in $read_names; do
  if grep -qxF "$v" <<<"$documented"; then continue; fi
  if [[ $v == *_FILE ]] && grep -qxF "${v%_FILE}" <<<"$documented"; then continue; fi
  missing+=("$v")
done
stale=()
for v in $documented; do
  grep -qxF "$v" <<<"$read_names" || grep -qxF "${v}_FILE" <<<"$read_names" || [ "$v" = PROVANT_APP_KEY ] || stale+=("$v")
done
echo "names in the shipped binary's code: $(wc -w <<<"$read_names"); in the tables: $(wc -l <<<"$documented")"
# PROVANT_APP_KEY is read through the config ("env:PROVANT_APP_KEY"), not by name in the code.
if [ ${#missing[@]} -gt 0 ]; then
  echo "FAIL read by the code, missing from the table of every variable: ${missing[*]}"
  exit 1
fi
if [ ${#stale[@]} -gt 0 ]; then
  echo "FAIL in the table, read by no code: ${stale[*]}"
  exit 1
fi
# The limits an operator sizes a host by are in the table with their defaults.
row() { grep -E "^\| \`$1\` \|" $ops | head -1; }
bad=()
for want in "PROVANT_CORE_CONCURRENCY|2 × GOMAXPROCS" "PROVANT_CORE_STACK_MB|4096" \
            "PROVANT_DB_TIMEOUT_MS|5000" "PROVANT_MAX_UPSTREAM_BODY_MB|64"; do
  v=${want%%|*} d=${want#*|}
  r=$(row "$v")
  if [ -z "$r" ] || ! grep -qF -- "$d" <<<"$r"; then bad+=("$v (default $d)"); fi
done
if [ ${#bad[@]} -gt 0 ]; then
  echo "FAIL not in docs/OPERATIONS.md's table with its default: ${bad[*]}"
  exit 1
fi
echo "PASS PROVANT_CORE_CONCURRENCY, PROVANT_CORE_STACK_MB, PROVANT_DB_TIMEOUT_MS and PROVANT_MAX_UPSTREAM_BODY_MB are in the table with their defaults"
echo "PASS every PROVANT_* variable the shipped binary reads is in docs/OPERATIONS.md's table (exporter ones in docs/EXPORT.md's), and the table names no variable the code does not read"
