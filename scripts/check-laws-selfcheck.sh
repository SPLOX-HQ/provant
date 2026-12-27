#!/usr/bin/env bash
# Shows that scripts/check-laws.sh fails on a broken document: runs it on a throw-away copy of the
# files it reads, as they are and with one change at a time. It must fail, naming what broke it, on
#   - a made-up law written as proved, in README.md, in docs/ and in a description of openapi.yaml;
#   - core/docs/LAWS.md with two laws swapped, and with one law left out;
#   - a wrong number of laws;
# and pass on a real law named as proved in a new sentence.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
ROOT=$(pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
copy() {
  rm -rf "$tmp/c"; mkdir -p "$tmp/c"
  cp --parents README.md openapi.yaml docs/*.md core/README.md core/Critic/Claims.lean core/docs/LAWS.md "$tmp/c/"
}
run() { "$ROOT/scripts/check-laws.sh" "$tmp/c" >"$tmp/out" 2>&1; }
append() { printf '\n%s\n' "$2" >>"$1"; }
# openapi_desc TEXT: TEXT appended to the first description string of openapi.yaml
openapi_desc() {
  python3 - "$1" <<'PY'
import re, sys
p = "openapi.yaml"
s = open(p).read()
m = re.search(r'("description"\s*:\s*")((?:[^"\\]|\\.)*)(")', s)
if not m:
    sys.exit("no description")
open(p, "w").write(s[:m.end(2)] + " " + sys.argv[1] + s[m.end(2):])
PY
}
# laws_md swap|drop: the names of the first two rows of core/docs/LAWS.md swapped, or the first row removed
laws_md() {
  python3 - "$1" <<'PY'
import re, sys
p = "core/docs/LAWS.md"
lines = open(p).read().split("\n")
a, b = [i for i, l in enumerate(lines) if re.match(r"^\|\s*\d+\s*\|\s*`", l)][:2]
if sys.argv[1] == "swap":
    na = re.search(r"`([A-Za-z0-9_]+)`", lines[a]).group(1)
    nb = re.search(r"`([A-Za-z0-9_]+)`", lines[b]).group(1)
    lines[a] = lines[a].replace("`%s`" % na, "`%s`" % nb, 1)
    lines[b] = lines[b].replace("`%s`" % nb, "`%s`" % na, 1)
else:
    del lines[a]
open(p, "w").write("\n".join(lines))
PY
}

fail=0
# alter NAME EXPECT PATTERN COMMAND...: COMMAND run in a fresh copy, then the check, which must
# answer EXPECT (PASS, or FAIL with a line matching PATTERN)
alter() {
  local name=$1 expect=$2 pat=$3; shift 3
  copy
  (cd "$tmp/c" && "$@") || { echo "$name: the alteration did not apply"; fail=1; return; }
  if run; then
    if [ "$expect" = PASS ]; then echo "$name: PASS, as it must"; else echo "$name: the check PASSED (expected FAIL)"; cat "$tmp/out"; fail=1; fi
  elif [ "$expect" = FAIL ] && grep -q -- "$pat" "$tmp/out"; then
    echo "$name: FAILS ($(grep -m1 -- "$pat" "$tmp/out" | sed 's/^ *//' | cut -c1-150))"
  else
    echo "$name: unexpected answer (expected $expect)"; cat "$tmp/out"; fail=1
  fi
}

copy
if run; then echo "untouched copy: PASS"; else echo "untouched copy: FAIL (expected PASS)"; cat "$tmp/out"; fail=1; fi

alter "README.md names a made-up law as proved" FAIL "README.md:[0-9]*: MadeUpLaw" \
  append README.md 'The law `MadeUpLaw` is proved in Critic.holds.'
alter "docs/SECURITY.md names a made-up law as proved" FAIL "docs/SECURITY.md:[0-9]*: ChargesNeverNegative" \
  append docs/SECURITY.md 'Charges are never negative (the proved law ChargesNeverNegative).'
alter "an openapi.yaml description names a made-up law" FAIL "openapi.yaml:[0-9]*: LedgerNeverLies" \
  openapi_desc 'The core proves it (law LedgerNeverLies).'
alter "core/docs/LAWS.md with two laws swapped" FAIL "core/docs/LAWS.md does not list" laws_md swap
alter "core/docs/LAWS.md with one law left out" FAIL "missing: " laws_md drop
alter "README.md gives a wrong number of laws" FAIL "README.md:[0-9]*: says 7" \
  append README.md 'The specification satisfies the 7 laws of `Critic.Laws`.'
alter "README.md names a real law as proved" PASS "" \
  append README.md 'The law `UsageCost` is proved in Critic.holds.'

[ $fail = 0 ] && echo "PASS check-laws.sh fails on each broken document and passes on the allowed change"
exit $fail
