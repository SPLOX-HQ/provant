#!/usr/bin/env bash
# Shows that scripts/check-glue-copy.sh fails when corelib/Glue.lean is not Main's glue: runs it on
# a throw-away copy as it is, then with one change at a time.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fresh() { rm -rf "$tmp"/*; mkdir -p "$tmp/core"; cp -r scripts corelib "$tmp/"; cp core/Main.lean "$tmp/core/"; }

fresh
(cd "$tmp" && ./scripts/check-glue-copy.sh >/dev/null) || { echo "the check fails on the unchanged files" >&2; exit 1; }
echo "unchanged files pass"
# rejects <what> <message> <file> <sed expression>
rejects() {
  fresh
  sed -i "$4" "$tmp/$3"
  if out=$(cd "$tmp" && ./scripts/check-glue-copy.sh 2>&1) || ! grep -qF -- "$2" <<<"$out"; then
    echo "not refused as expected: $1" >&2; echo "$out" >&2; exit 1
  fi
  echo "refused: $1"
}
rejects "a definition changed in Glue.lean" "differ from Main.lean" corelib/Glue.lean 's/^def strs /def altered /'
rejects "a definition changed in Main.lean" "differ from Main.lean" core/Main.lean 's/^def shown /def altered /'
rejects "a header without the line ranges" "does not name two ranges" corelib/Glue.lean 's/Main\.lean lines/lines/g'
rejects "another definition outside the ranges" "hold more than emit and stream" core/Main.lean 's/^def emit /def other /'
