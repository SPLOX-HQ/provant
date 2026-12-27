#!/usr/bin/env bash
# The core's slots: every lib-mode core call runs on the calling OS thread, on a slot's stack,
# switched to by a small assembly trampoline. Checks, from the source:
#   - internal/core's C and assembly create no thread and use no futex, no pause or yield loop, no
#     sched_yield, makecontext or swapcontext;
#   - lib.go reaches the core's entry points only through a job run on a slot (libSlots.run ->
#     env_slot_run), the direct call on the thread's own stack only behind the benchmark and test
#     hook (SetDirectForBench);
#   - both trampolines assemble with the Lean toolchain's clang, the amd64 one for x86_64 and the
#     arm64 one for aarch64 (--target=aarch64-linux-gnu), each defining env_stack_call. The arm64
#     one is only assembled, never run: provant is built and tested on amd64.
set -euo pipefail
cd "$(dirname "$0")/.."
fail() { echo "FAIL $*" >&2; exit 1; }
src=$(ls internal/core/*.c internal/core/*.h internal/core/*.S)
# Code only: C and assembly comments stripped before the search.
strip() { sed -e 's://.*$::' -e 's:/\*.*\*/::g' "$1"; }
for f in $src; do
  hits=$(strip "$f" | grep -nE '\b(pthread_create|thrd_create|clone|fork|futex|SYS_futex|sched_yield|pthread_yield|makecontext|swapcontext|getcontext|setcontext|pthread_cond_wait|pthread_spin_lock|_mm_pause|__builtin_ia32_pause|pause|yield|wfe|sevl)\b' || true)
  [ -z "$hits" ] || fail "$f: $hits"
done
echo "internal/core's C and assembly ($(echo $src | wc -w) files): no thread created, no futex, no pause/yield loop, no sched_yield, makecontext or swapcontext"
direct=$(grep -nE 'C\.env_(call|session_line|json_check|stream_open|stream_step|stream_close)\(' internal/core/lib.go || true)
[ -z "$direct" ] || fail "lib.go calls core entry points outside a slot job: $direct"
runs=$(grep -c 'C\.env_job_run(' internal/core/lib.go)
slot=$(grep -c 'C\.env_slot_run(' internal/core/lib.go)
[ "$runs" = 1 ] && [ "$slot" = 1 ] || fail "lib.go: $runs env_job_run calls, $slot env_slot_run calls (want 1 and 1)"
awk '/^func \(s \*libSlots\) run\(/ {inrun=1} inrun && /C\.env_job_run\(/ {found=1} inrun && /^}/ {inrun=0} END {exit !found}' internal/core/lib.go ||
  fail "the direct call is not inside libSlots.run"
grep -B2 'C\.env_job_run(' internal/core/lib.go | grep -q 'direct.Load()' || fail "the direct call is not behind the SetDirectForBench hook"
echo "lib.go: every core call is a job run by libSlots.run on a slot (env_slot_run); the thread's own stack only behind SetDirectForBench (tests, benchmark)"
tc=$(cd core && lean --print-prefix 2>/dev/null || true)
[ -n "$tc" ] && [ -x "$tc/bin/clang" ] || tc=$(ls -d "$HOME"/.elan/toolchains/*"$(sed 's/.*://' core/lean-toolchain)" 2>/dev/null | head -1)
clang="$tc/bin/clang"
[ -x "$clang" ] || fail "no clang in the Lean toolchain ($tc)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for a in "amd64 x86_64-linux-gnu" "arm64 aarch64-linux-gnu"; do
  set -- $a
  "$clang" --target="$2" -c "internal/core/trampoline_$1.S" -o "$tmp/$1.o" || fail "trampoline_$1.S does not assemble for $2"
  file "$tmp/$1.o" | grep -q "$( [ "$1" = arm64 ] && echo 'ARM aarch64' || echo 'x86-64')" || fail "trampoline_$1.o: $(file "$tmp/$1.o")"
  readelf -s "$tmp/$1.o" | grep -qE 'GLOBAL +DEFAULT +[0-9]+ env_stack_call$' || fail "trampoline_$1.o defines no env_stack_call"
  echo "trampoline_$1.S assembles with $(basename "$tc")'s clang for $2: $(file -b "$tmp/$1.o" | cut -d, -f1-2), env_stack_call defined ($(readelf -s "$tmp/$1.o" | awk '$8 == "env_stack_call" {print $3}') bytes)"
done
echo "PASS slots: calls on the calling thread through the trampolines; the arm64 trampoline assembled, not run"
