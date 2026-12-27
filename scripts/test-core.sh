#!/usr/bin/env bash
# The command line tests of the core: runs every core/tests/*.py against the `app` binary.
#
#   scripts/test-core.sh [APP]      APP: the binary (default: core/app, built by `make core`)
#
# They send requests on stdin and check the answers; they need python3 and no Lean. Every script is
# run, also after a failure. Prints PASS or FAIL per script and exits non-zero on any FAIL.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
app=$(realpath -e "${1:-core/app}") || { echo "no core binary: run make core first" >&2; exit 1; }
rc=0
for t in core/tests/*.py; do
  echo "== $t"
  if python3 "$t" "$app"; then echo "PASS $t"; else echo "FAIL $t"; rc=1; fi
done
exit $rc
