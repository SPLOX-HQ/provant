#!/usr/bin/env bash
# Tests how the "bench targets" step decides. Load on the machine only adds time, so
# scripts/bench-judge.py judges a benchmark on its fastest run, not on the median.
# scripts/testdata/bench-targets-busy.txt holds 7 runs made on a busy machine: ledger_step's median
# is 51,500 ns/op, its fastest 44,319, and its target 50,000. The judge must pass them, print every
# run, and fail the same runs when the fastest misses the target. Then the rounds of
# scripts/bench-targets.sh are tested, with a fake benchmark command.
set -euo pipefail
cd "$(dirname "$0")/.."
f=scripts/testdata/bench-targets-busy.txt
median=$(grep '^BenchmarkLedgerStepLibHandle-' "$f" | awk '{print $3}' | sort -n | sed -n 4p)
[ "$median" -gt 50000 ] || { echo "FAIL the recorded runs' median is $median: the test needs one over the target" >&2; exit 1; }
out=$(python3 scripts/bench-judge.py "$f" AdmitLibHandle=200000 LedgerStepLibHandle=50000) ||
  { echo "$out"; echo "FAIL the fastest-run judge refuses the recorded runs" >&2; exit 1; }
echo "$out"
[ "$(echo "$out" | grep -c ' run [0-9]*: ')" = 14 ] || { echo "FAIL not every run printed" >&2; exit 1; }
slow=$(mktemp)
trap 'rm -f "$slow"' EXIT
sed 's/44319 ns\/op/50100 ns\/op/; s/47212 ns\/op/50200 ns\/op/; s/49870 ns\/op/50300 ns\/op/' "$f" > "$slow"
if python3 scripts/bench-judge.py "$slow" LedgerStepLibHandle=50000 > /dev/null; then
  echo "FAIL the judge passes runs whose fastest is 50,100 ns/op" >&2; exit 1
fi
echo "control: the same runs with the fastest at 50,100 ns/op: the judge says FAIL"

# The rounds of scripts/bench-targets.sh: a fake benchmark command prints, at round k, the
# runs of line k of $plan (ledger_step's fastest of 7, ns/op); the load average is read from $la.
tmp=$(mktemp -d)
trap 'rm -f "$slow"; rm -rf "$tmp"' EXIT
cat > "$tmp/fake.sh" <<'EOF'
#!/usr/bin/env bash
n=$(( $(cat "$1/n" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$1/n"
best=$(sed -n "${n}p" "$1/plan")
for i in 1 2 3 4 5 6 7; do printf 'BenchmarkAdmitLibHandle-12   \t    2000\t     %d ns/op\n' $((47000 + i * 100)); done
for i in 1 2 3 4 5 6; do printf 'BenchmarkLedgerStepLibHandle-12   \t    2000\t     %d ns/op\n' $((best + i * 1000)); done
printf 'BenchmarkLedgerStepLibHandle-12   \t    2000\t     %d ns/op\n' "$best"
EOF
chmod +x "$tmp/fake.sh"
rounds_case() { # name, load average, expected exit, expected rounds, ledger_step fastest per round...
  local name=$1 la=$2 want=$3 want_rounds=$4 rc out rounds
  shift 4
  printf '%s\n' "$@" > "$tmp/plan"; rm -f "$tmp/n"
  echo "$la $la $la 1/100 1" > "$tmp/la"
  rc=0
  out=$(BENCH_LOADAVG="$tmp/la" BENCH_NPROC=12 BENCH_QUIET_WAIT_S=0 ./scripts/bench-targets.sh "$tmp/log" \
    AdmitLibHandle=200000 LedgerStepLibHandle=50000 -- "$tmp/fake.sh" "$tmp") || rc=$?
  rounds=$(cat "$tmp/n")
  if [ "$rc" != "$want" ] || [ "$rounds" != "$want_rounds" ]; then
    echo "$out"; echo "FAIL rounds: $name: exit $rc after $rounds round(s), want exit $want after $want_rounds" >&2; exit 1
  fi
  echo "rounds: $name: exit $rc after $rounds round(s): $(echo "$out" | grep -E 'LedgerStepLibHandle: fastest|FAIL$' | tail -1)"
}
rounds_case "load 34.5 on 12 CPUs, 64,346 then 42,959" 34.5 0 2 64346 42959
rounds_case "load 2.1 on 12 CPUs, 64,346: no second round" 2.1 1 1 64346 42959
rounds_case "load 34.5 on 12 CPUs, every round over 50,000" 34.5 1 4 64346 61000 58000 50100
rounds_case "load 34.5 on 12 CPUs, 44,319 at once" 34.5 0 1 44319
echo "PASS the fastest run decides (recorded: median 51.5 us, fastest 44.3 us, target 50 us); a round missed on a busy machine is followed by another, at most 4 in all; one missed on a machine not busy fails at once"
