#!/usr/bin/env bash
# What a core slot costs: admit, charge and ledger_step through lib+handle, each call made
# on the calling thread on a slot's stack against the same call made on the calling thread's own
# stack, in 11 alternating pairs of 1-second benchmarks. Load on the machine only adds time, so
# each side is judged on its best run: for each command the fastest slot run must be at most 1.03 x
# the fastest direct run, and the process CPU time per call (getrusage, user + system) of the slot
# path's best run at most 1.05 x the direct path's (nothing spins). Prints every run, then the
# table (internal/core/slot_test.go TestSlotCost); BENCH_SLOTS_TABLE=FILE also writes it there.
set -euo pipefail
cd "$(dirname "$0")/.."
PROVANT_SLOT_BENCH=1 PROVANT_SLOT_BENCH_TABLE="${BENCH_SLOTS_TABLE:-}" \
  go test -count=1 -timeout 30m -v -run '^TestSlotCost$' ./internal/core/
