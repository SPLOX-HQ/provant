#!/usr/bin/env bash
# Shows that scripts/check-docs.sh fails on a broken document: runs it on a throw-away copy of the
# files of the repository, as they are and with one change at a time, and looks for the line that
# names the fault. It must still pass on links it cannot or need not follow (another site, code).
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
ROOT=$(pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/base"
git ls-files -z --cached --others --exclude-standard | while IFS= read -r -d '' f; do
  if [ -e "$f" ]; then printf '%s\0' "$f"; fi
done | tar --null -T - -cf - | tar -xf - -C "$tmp/base"
run() { "$ROOT/scripts/check-docs.sh" "$tmp/c" >"$tmp/out" 2>&1; }
append() { printf '\n%s\n' "$2" >>"$1"; }

fail=0
# alter NAME EXPECT PATTERN COMMAND...: COMMAND run in a fresh copy, then the check, which must
# answer EXPECT (PASS, or FAIL with a line matching PATTERN)
alter() {
  local name=$1 expect=$2 pat=$3; shift 3
  rm -rf "$tmp/c"; cp -r "$tmp/base" "$tmp/c"
  (cd "$tmp/c" && "$@") || { echo "$name: the alteration did not apply"; fail=1; return; }
  if run; then
    if [ "$expect" = PASS ]; then echo "$name: PASS, as it must"; else echo "$name: the check PASSED (expected FAIL)"; fail=1; fi
  elif [ "$expect" = FAIL ] && grep -q -- "$pat" "$tmp/out"; then
    echo "$name: FAILS ($(grep -m1 -- "$pat" "$tmp/out" | sed 's/^ *//' | cut -c1-150))"
  else
    echo "$name: unexpected answer (expected $expect)"; cat "$tmp/out"; fail=1
  fi
}

last=$(find internal/store/migrations/postgres -name '*.sql' -printf '%f\n' | sort | tail -1)
table=$(sed -nE 's/^CREATE TABLE IF NOT EXISTS (\w+).*/\1/p' "internal/store/migrations/postgres/"*.sql | tail -1)
new_migration() { for d in postgres sqlite; do echo 'CREATE TABLE IF NOT EXISTS brand_new (id TEXT);' >"internal/store/migrations/$d/999_brand_new.sql"; done; }

alter "untouched copy" PASS "" true
alter "a migration is not in docs/OPERATIONS.md" FAIL "$last is not in a table of docs/OPERATIONS.md" \
  sed -i "/$last/d" docs/OPERATIONS.md
alter "docs/OPERATIONS.md lists a migration that does not exist" FAIL "lists $last, which does not exist" \
  rm "internal/store/migrations/postgres/$last" "internal/store/migrations/sqlite/$last"
alter "a migration for one database only" FAIL "$last exists for one of Postgres and SQLite only" \
  rm "internal/store/migrations/sqlite/$last"
alter "a new migration is in no document" FAIL "999_brand_new.sql is not in a table" new_migration
alter "the storage section lacks a new table" FAIL "does not name .brand_new." new_migration
alter "the storage section lacks an old table" FAIL "does not name .$table." \
  sed -i "s/\`$table\`/\`other\`/g" docs/REFERENCE.md
alter "a link to a file that does not exist" FAIL "docs/no-such-page.md leads to no file" \
  append README.md 'See [this page](docs/no-such-page.md).'
alter "a link to a heading that does not exist" FAIL "docs/SECURITY.md has no such heading" \
  append README.md 'See [this section](docs/SECURITY.md#no-such-heading).'
alter "a link to a heading of the same document that does not exist" FAIL "core/README.md has no such heading" \
  append core/README.md 'See [above](#no-such-heading).'
alter "a link out of the repository" FAIL "leads out of the repository" \
  append CONTRIBUTING.md 'See [the other project](../other/README.md).'
alter "an openapi command with a config that does not exist" FAIL "there is no no-such-config.json" \
  append docs/REFERENCE.md '`dist/provant openapi no-such-config.json`'
alter "init.sh leaves provant.json readable by all" FAIL "provant.json 644" \
  sed -i -e 's/umask 077 && //' -e '/chmod 600 provant.json/d' scripts/init.sh
alter "links that are not followed, and an anchor of a repeated heading" PASS "" \
  append SECURITY.md $'[a site](https://example.org/x#y) `[code](nowhere.md)`\n\n```\n[code](nowhere.md)\n```\n\n## Twice\n\n## Twice\n\n[the second](#twice-1)'

[ $fail = 0 ] && echo "PASS check-docs.sh fails on each broken document and passes on the allowed change"
exit $fail
