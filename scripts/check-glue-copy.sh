#!/usr/bin/env bash
# Checks that corelib/Glue.lean holds core/Main.lean's glue word for word: its header names the
# ranges ("Main.lean lines A-B are Glue.lean lines C-D", twice), and each named range of Glue.lean
# is byte-identical to the named range of Main.lean. Also that the two ranges together are every
# line of Main.lean from its first definition to the end of `shown` except `emit` and `stream`
# (the printing of `app stream`, which the library answers with `emitText` and the stream steps of
# Export.lean), so that no definition of Main's glue is left out.
set -euo pipefail
cd "$(dirname "$0")/.."
M=core/Main.lean
G=corelib/Glue.lean
mapfile -t R < <(grep -oE 'Main\.lean lines [0-9]+-[0-9]+ are Glue\.lean lines [0-9]+-[0-9]+' "$G" | grep -oE '[0-9]+')
[ "${#R[@]}" = 8 ] || { echo "the header of $G does not name two ranges (found ${#R[@]} numbers)" >&2; exit 1; }
for k in 0 4; do
  a=${R[$k]} b=${R[$((k + 1))]} c=${R[$((k + 2))]} d=${R[$((k + 3))]}
  [ $((b - a)) = $((d - c)) ] || { echo "Main.lean $a-$b and Glue.lean $c-$d are not the same length" >&2; exit 1; }
  if ! cmp -s <(sed -n "${a},${b}p" "$M") <(sed -n "${c},${d}p" "$G"); then
    echo "Glue.lean lines $c-$d differ from Main.lean lines $a-$b:" >&2
    diff <(sed -n "${a},${b}p" "$M") <(sed -n "${c},${d}p" "$G") | head -20 >&2
    exit 1
  fi
  echo "Glue.lean lines $c-$d == Main.lean lines $a-$b ($((b - a + 1)) lines, byte for byte)"
done
# What lies outside the ranges in Main.lean, from its first definition to the end of `shown`:
first=$(grep -m1 -n '^def ' "$M" | cut -d: -f1)
shown=$(grep -n '^def shown ' "$M" | cut -d: -f1)
end=$(awk -v s="$shown" 'NR > s && /^$/ { print NR - 1; exit }' "$M")
[ "${R[0]}" = "$first" ] || { echo "the first range starts at Main.lean line ${R[0]}, its first definition is at $first" >&2; exit 1; }
[ "${R[5]}" = "$end" ] || { echo "the second range ends at Main.lean line ${R[5]}, shown ends at $end" >&2; exit 1; }
left=$(sed -n "$((R[1] + 1)),$((R[4] - 1))p" "$M" | grep -E '^(def|partial def|structure|inductive|abbrev|instance|theorem) ' | awk '{print $2 == "def" ? $3 : $2}' | tr '\n' ' ')
[ "$left" = "emit stream " ] || { echo "Main.lean lines $((R[1] + 1))-$((R[4] - 1)) hold more than emit and stream: $left" >&2; exit 1; }
echo "left out of the copy: Main.lean lines $((R[1] + 1))-$((R[4] - 1)) (${left% }: the printing of app stream)"
