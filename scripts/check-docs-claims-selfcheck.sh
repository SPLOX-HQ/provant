#!/usr/bin/env bash
# Shows that scripts/check-docs-claims.sh fails on a broken document: runs it on a throw-away copy of
# the files it reads, as they are and with one change at a time (a made-up law, lemma or theorem, a
# proof claimed without its name, an estimate formula or its field missing). It must still pass on a
# real law named as proved, on a claim that is negated and on an API field beside the word theorem.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
ROOT=$(pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
copy() {
  rm -rf "$tmp/c"; mkdir -p "$tmp/c"
  cp --parents README.md docs/*.md core/README.md core/Critic/Claims.lean core/Critic/Holds.lean core/Final.lean \
    core/Spec/ReportFacts.lean core/Spec/MergeFacts.lean "$tmp/c/"
  find internal -name '*.go' -exec cp --parents -t "$tmp/c/" {} +
}
run() { "$ROOT/scripts/check-docs-claims.sh" "$tmp/c" >"$tmp/out" 2>&1; }

# sub FILE OLD NEW: every occurrence of OLD (whitespace-insensitive) replaced; fails when there is none
sub() {
  python3 - "$@" <<'PY'
import re, sys
p, old, new = sys.argv[1:4]
s = open(p).read()
rx = r"\s+".join(map(re.escape, old.split()))
if not re.search(rx, s):
    sys.exit("no match: " + old)
open(p, "w").write(re.sub(rx, lambda m: new, s))
PY
}
# append FILE TEXT
append() { printf '\n%s\n' "$2" >>"$1"; }

fail=0
# alter NAME EXPECT PATTERN COMMAND...: COMMAND run in a fresh copy, then the check, which must
# answer EXPECT (PASS, or FAIL with a line matching PATTERN)
alter() {
  local name=$1 expect=$2 pat=$3; shift 3
  copy
  (cd "$tmp/c" && "$@") || { echo "$name: the alteration did not apply"; fail=1; return; }
  if run; then
    if [ "$expect" = PASS ]; then echo "$name: PASS, as it must"; else echo "$name: the check PASSED (expected FAIL)"; fail=1; fi
  elif [ "$expect" = FAIL ] && grep -q -- "$pat" "$tmp/out"; then
    echo "$name: FAILS ($(grep -m1 -- "$pat" "$tmp/out" | sed 's/^ *//' | cut -c1-150))"
  else
    echo "$name: unexpected answer (expected $expect)"; cat "$tmp/out"; fail=1
  fi
}

copy
if run; then echo "untouched copy: PASS"; else echo "untouched copy: FAIL (expected PASS)"; cat "$tmp/out"; fail=1; fi

alter "README.md cites a made-up law" FAIL "ReportSumsCounters is cited as a proof" \
  append README.md 'The law ReportSumsCounters is proved in Critic.holds.'
alter "README.md cites a made-up theorem" FAIL "Final.complete is cited and does not exist" \
  append README.md 'The implementation is complete (`Final.complete`, a theorem).'
alter "docs/SECURITY.md cites a made-up lemma" FAIL "no_such_lemma_here. is cited as a lemma" \
  append docs/SECURITY.md 'The lemma `no_such_lemma_here` covers it.'
alter "docs/OPERATIONS.md claims a proof without its name" FAIL "docs/OPERATIONS.md: \"is proved\"" \
  append docs/OPERATIONS.md 'Every charge is proved.'
alter "docs/REFERENCE.md without the output formula" FAIL "docs/REFERENCE.md lacks ceil(forwarded" \
  sub docs/REFERENCE.md 'ceil(forwarded content bytes / bytes_per_token)' 'the bytes forwarded'
alter "docs/OPERATIONS.md without estimated_parts" FAIL "docs/OPERATIONS.md lacks estimated_parts" \
  sub docs/OPERATIONS.md 'estimated_parts' 'the parts'
alter "README.md names a real law as proved" PASS "" \
  append README.md 'The law ReportedWins is proved in Critic.holds.'
alter "README.md says something is not proved" PASS "" \
  append README.md 'The Go gateway is not proved.'
alter "README.md has an API field beside the word theorem" PASS "" \
  append README.md 'No theorem speaks of `previous_response_id` in the database.'

[ $fail = 0 ] && echo "PASS check-docs-claims.sh fails on each broken document and passes on the allowed changes"
exit $fail
