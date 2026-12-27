#!/usr/bin/env bash
# The "bench targets" step of scripts/acceptance.sh: runs CMD (the benchmarks, 7 runs each) in
# rounds, appending its output to LOG, and judges the targets on the fastest run of all the runs so
# far (scripts/bench-judge.py, every run printed).
#
#   bench-targets.sh LOG NAME=TARGET_NS... -- CMD...
#
# The machine is shared, and load only adds time. One round is enough when it meets the targets.
# A round that misses a target while the machine is busy (a 1-minute load average of at least half
# its CPUs) is followed by another, once the load has fallen under that or after
# BENCH_QUIET_WAIT_S seconds (default 300), up to BENCH_ROUNDS rounds in all (default 4). A round
# that misses while the machine is not busy fails the step at once: then the code is slow. (Other
# jobs can slow even the fastest of 7 runs by half.)
#
# For its test (scripts/test-bench-judge.sh): BENCH_LOADAVG is the file the load average is read
# from (default /proc/loadavg) and BENCH_NPROC the number of CPUs (default nproc).
set -uo pipefail
cd "$(dirname "$0")/.."
log=${1:?usage: bench-targets.sh LOG NAME=TARGET_NS... -- CMD...}
shift
targets=()
while [ $# -gt 0 ] && [ "$1" != "--" ]; do targets+=("$1"); shift; done
[ "${1:-}" = "--" ] && shift
[ ${#targets[@]} -gt 0 ] && [ $# -gt 0 ] || { echo "usage: bench-targets.sh LOG NAME=TARGET_NS... -- CMD..." >&2; exit 2; }
rounds=${BENCH_ROUNDS:-4}
quiet_wait=${BENCH_QUIET_WAIT_S:-300}
loadavg=${BENCH_LOADAVG:-/proc/loadavg}
ncpu=${BENCH_NPROC:-$(nproc)}
load() { cut -d' ' -f1-3 "$loadavg"; }
busy() { awk -v half="$((ncpu / 2))" '{ exit !($1 >= half) }' "$loadavg"; }

: > "$log"
for ((round = 1; round <= rounds; round++)); do
  if [ "$round" -gt 1 ]; then
    if ! busy; then
      echo "round $((round - 1)) missed a target with the machine not busy (load average $(load), $ncpu CPUs): FAIL"
      exit 1
    fi
    waited=0
    while busy && [ "$waited" -lt "$quiet_wait" ]; do sleep 10; waited=$((waited + 10)); done
  fi
  echo "round $round: load average $(load), $ncpu CPUs"
  "$@" >> "$log" 2>&1 || { echo "round $round: the benchmarks failed (log: $log)"; exit 1; }
  if python3 scripts/bench-judge.py "$log" "${targets[@]}"; then
    exit 0
  fi
done
echo "every round of $rounds missed a target: FAIL"
exit 1
