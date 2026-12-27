//go:build cgo

// The core's slots (lib mode). Every call into the Lean core runs on the calling OS thread, on a
// stack of its own: one of PROVANT_CORE_CONCURRENCY slots, handed out one caller at a time by
// lib.go (a Go channel: a caller waits for a slot in Go, never in C). A thread's own stack (8 MiB
// for a cgo thread) is not enough for core functions whose stack use grows with their input (a
// long stream's charge, deeply nested tool-call arguments, a request of very many messages); a
// slot's is.
//
// Each slot's stack is PROVANT_CORE_STACK_MB of reserved address space (mmap MAP_NORESERVE,
// between two PROT_NONE guard pages): pages are committed only when a call touches them, and an
// overflow faults on the guard page below it instead of running into other memory.
//
// env_slot_run switches the thread's stack pointer to the top of the slot's stack, calls the job
// there and switches back (env_stack_call: trampoline_amd64.S, trampoline_arm64.S). No thread is
// created; nothing waits, loops on a flag or makes a system call on the way in or out. The
// calling thread is registered with the Lean runtime (lean_initialize_thread) before its first
// call, lazily, once. After a call that may have gone deep (one longer than DEEP_NS by the CPU's
// counter, and every CHECK_EVERY calls anyway), the slot's stack below its top KEEP_BYTES is given
// back to the kernel when any of it is resident (mincore, then madvise MADV_DONTNEED), so the
// process's RSS does not keep a deep call's high-water mark.
#define _GNU_SOURCE
#include <errno.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#include "lib.h"

#define KEEP_BYTES (16UL << 20)   // the top of a stack that stays resident
#define PROBE_BYTES (64UL << 10)  // the window just below it looked at after a call
#define CHUNK_PAGES 16384         // mincore in steps of 64 MiB (4 KiB pages)
#define DEEP_NS 200000ULL         // a call this long may have gone deep: look at its stack
#define CHECK_EVERY 1024          // and look after every 1024th call anyway

// The trampoline: calls fn(arg) with the stack pointer at top (16-byte aligned) and returns on the
// caller's stack. env_stack_call_end marks the end of its code (the probe checks return addresses).
void env_stack_call(void* arg, void (*fn)(void*), void* top);
extern const char env_stack_call_end[];

typedef struct {
  char* map;       // the mapping: a guard page, the stack, a guard page
  size_t map_len;
  char* lo;        // the lowest stack byte (just above the lower guard page)
  char* hi;        // one past the highest stack byte: the stack grows down from it
  uint64_t calls;  // written only by the slot's holder (lib.go hands a slot to one caller at a time)
  char pad[24];    // one slot per 64-byte line: holders on different CPUs do not share a line
} env_slot;

static env_slot* slots;
static int nslots;
static size_t page_size;
static _Atomic uint64_t released_bytes;
static _Atomic uint64_t releases;

static uint64_t deep_ticks;  // DEEP_NS in ticks of the CPU's counter (env_slots_start)

// The CPU's own counter, read with one instruction (no system call, and no memory: a clock read
// through the vDSO after a long call misses the cache on the clock's page): the time-stamp counter
// on amd64, the virtual counter on arm64.
static inline uint64_t ticks(void) {
#if defined(__x86_64__)
  uint32_t lo, hi;
  __asm__ volatile("rdtsc" : "=a"(lo), "=d"(hi));
  return ((uint64_t)hi << 32) | lo;
#elif defined(__aarch64__)
  uint64_t v;
  __asm__ volatile("isb; mrs %0, cntvct_el0" : "=r"(v));
  return v;
#else
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
#endif
}

static uint64_t mono_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

// DEEP_NS in counter ticks: the counter's frequency (arm64: cntfrq_el0; amd64: measured against
// the monotonic clock over 2 ms, once, at start).
static uint64_t deep_threshold(void) {
#if defined(__aarch64__)
  uint64_t f;
  __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(f));
  return f / (1000000000ULL / DEEP_NS);
#elif defined(__x86_64__)
  uint64_t m0 = mono_ns(), t0 = ticks();
  struct timespec d = {0, 2000000};
  nanosleep(&d, NULL);
  uint64_t m1 = mono_ns(), t1 = ticks();
  if (m1 <= m0 || t1 <= t0) return DEEP_NS * 4;  // a counter that does not run: about 4 GHz
  return (uint64_t)((double)(t1 - t0) * (double)DEEP_NS / (double)(m1 - m0));
#else
  return DEEP_NS;
#endif
}

// Tests: a recursion of 4 KiB frames, `left` bytes deep (not a tail call: each frame is used after
// its callee returns), holding the deepest frame for hold_us microseconds.
static int __attribute__((noinline)) touch_deep(size_t left, long hold_us) {
  volatile char buf[4096];
  buf[0] = (char)left;
  buf[sizeof(buf) - 1] = 1;
  if (left <= sizeof(buf)) {
    if (hold_us > 0) usleep((useconds_t)hold_us);
    return buf[0];
  }
  return touch_deep(left - sizeof(buf), hold_us) + buf[sizeof(buf) - 1];
}

// Tests: run on a slot, checks that every frame from here up to the switch is 16-byte aligned and
// walks the frame-pointer chain: each saved frame pointer lies above the last one on the slot's
// stack, until one leaves it; that one must be the trampoline's frame on the thread's own stack
// (just below the address env_slot_run noted before switching), entered from inside
// env_stack_call, and its own saved frame pointer must lie further up that stack.
static int __attribute__((noinline)) probe_walk(env_job* j) {
  uintptr_t lo = 0, hi = 0;
  if (j->slot >= 0 && j->slot < nslots) {
    lo = (uintptr_t)slots[j->slot].lo;
    hi = (uintptr_t)slots[j->slot].hi;
  }
  uintptr_t* fp = (uintptr_t*)__builtin_frame_address(0);
  int on_slot = (uintptr_t)fp >= lo && (uintptr_t)fp < hi;
  int aligned = ((uintptr_t)fp & 15) == 0;
  int frames = 0, back = 0, ret_in_tramp = 0, chain_continues = 0;
  uintptr_t last = (uintptr_t)fp;
  while (on_slot && frames < 64) {
    uintptr_t next = fp[0];
    uintptr_t ret = fp[1];
    frames++;
    if (next >= lo && next < hi) {
      if (next <= last) break;  // a chain on the slot's stack only goes up
      aligned &= (next & 15) == 0;
      last = next;
      fp = (uintptr_t*)next;
      continue;
    }
    // The first frame pointer off the slot's stack.
    uintptr_t mark = (uintptr_t)j->thread_sp;
    back = next < mark && mark - next <= 4096;
    ret_in_tramp = ret > (uintptr_t)env_stack_call && ret <= (uintptr_t)env_stack_call_end;
    chain_continues = back && ((uintptr_t*)next)[0] > next;
    aligned &= (next & 15) == 0;
    break;
  }
  char msg[200];
  int n = snprintf(msg, sizeof(msg), "on_slot=%d aligned=%d frames=%d back=%d ret_in_trampoline=%d chain_continues=%d",
                   on_slot, aligned, frames, back, ret_in_tramp, chain_continues);
  j->r.out = malloc((size_t)n + 1);
  memcpy(j->r.out, msg, (size_t)n + 1);
  j->r.out_len = (size_t)n;
  return n;
}

// The probe walks from three frames down (none of them a tail call), so the chain it follows
// crosses frames of its own on the slot's stack before the switch.
static int __attribute__((noinline)) probe_at(env_job* j, volatile int depth) {
  if (depth == 0) return probe_walk(j);
  return probe_at(j, depth - 1) + depth;
}

static void probe(env_job* j) { probe_at(j, 3); }

// What one job does: the plain entry points of lib.c, on the stack it runs on.
void env_job_run(env_job* j) {
  switch (j->kind) {
    case ENV_JOB_CALL: env_call(j->a, j->an, j->b, j->bn, j->chars, &j->r); break;
    case ENV_JOB_SESSION_LINE: env_session_line(j->a, j->an, &j->r); break;
    case ENV_JOB_JSON_CHECK: env_json_check(j->a, j->an, &j->r); break;
    case ENV_JOB_STREAM_OPEN: env_stream_open(j->a, j->an, &j->r); break;
    case ENV_JOB_STREAM_STEP: env_stream_step(j->state, j->a, j->an, &j->r); break;
    case ENV_JOB_STREAM_CLOSE: env_stream_close(j->state); break;
    case ENV_JOB_SLEEP: usleep((useconds_t)j->chars); break;  // tests: hold a slot
    case ENV_JOB_TOUCH: touch_deep((size_t)j->chars, j->hold); break;  // tests: use the stack deep
    case ENV_JOB_PROBE: probe(j); break;  // tests: alignment and the frame-pointer chain
  }
}

static void run_job(void* j) { env_job_run((env_job*)j); }

// After a call: when pages below the kept top of the stack are resident, give them back. The
// stack is used from the top down, so the window just below the kept part is what a call that
// went deeper touched first; the resident pages are counted 64 MiB at a time downwards until a
// step with none.
static void release_deep(env_slot* s) {
  if ((size_t)(s->hi - s->lo) <= KEEP_BYTES + PROBE_BYTES) return;
  char* edge = s->hi - KEEP_BYTES;
  unsigned char vec[CHUNK_PAGES];
  if (mincore(edge - PROBE_BYTES, PROBE_BYTES, vec) != 0) return;
  int any = 0;
  for (size_t i = 0; i < PROBE_BYTES / page_size; i++) any |= vec[i] & 1;
  if (!any) return;
  size_t resident = 0;
  char* low = edge;
  for (char* top = edge; top > s->lo;) {
    size_t len = (size_t)CHUNK_PAGES * page_size;
    char* bot = (size_t)(top - s->lo) < len ? s->lo : top - len;
    if (mincore(bot, (size_t)(top - bot), vec) != 0) break;
    size_t c = 0;
    for (size_t i = 0; i < (size_t)(top - bot) / page_size; i++) c += vec[i] & 1;
    if (c == 0) break;
    resident += c;
    low = bot;
    top = bot;
  }
  if (low < edge && madvise(low, (size_t)(edge - low), MADV_DONTNEED) == 0) {
    atomic_fetch_add(&released_bytes, (uint64_t)resident * page_size);
    atomic_fetch_add(&releases, 1);
  }
}

// Runs j on the slot's stack, on this thread, and returns when it is answered. The caller holds
// the slot (lib.go hands each slot to one caller at a time).
void env_slot_run(int slot, env_job* j) {
  env_slot* s = &slots[slot];
  env_thread_init();  // this thread is a Lean thread before its first call (once, lazily)
  char here;
  j->slot = slot;
  j->thread_sp = &here;
  uint64_t c0 = ticks();
  env_stack_call(j, run_job, s->hi);
  if (ticks() - c0 > deep_ticks || ++s->calls % CHECK_EVERY == 0) release_deep(s);
}

// Reserves n stacks of stack_mb MiB each. 0, or -1 with err set (what failed, naming the
// variables to change); nothing stays reserved after a failure.
int env_slots_start(int n, long stack_mb, char* err, size_t errlen) {
  page_size = (size_t)sysconf(_SC_PAGESIZE);
  deep_ticks = deep_threshold();
  if (n < 1 || stack_mb < 1) {
    snprintf(err, errlen, "core slots: PROVANT_CORE_CONCURRENCY (%d) and PROVANT_CORE_STACK_MB (%ld) must be positive", n, stack_mb);
    return -1;
  }
  if ((unsigned long)stack_mb > (SIZE_MAX >> 21)) {
    snprintf(err, errlen,
             "core slots: a stack of PROVANT_CORE_STACK_MB=%ld MiB is beyond the address space (PROVANT_CORE_CONCURRENCY=%d); lower it",
             stack_mb, n);
    return -1;
  }
  size_t stack = (size_t)stack_mb << 20;
  env_slot* ss = NULL;
  if (posix_memalign((void**)&ss, 64, (size_t)n * sizeof(env_slot)) != 0) ss = NULL;
  if (ss != NULL) memset(ss, 0, (size_t)n * sizeof(env_slot));
  if (ss == NULL) {
    snprintf(err, errlen, "core slots: out of memory for %d slots (PROVANT_CORE_CONCURRENCY)", n);
    return -1;
  }
  for (int i = 0; i < n; i++) {
    env_slot* s = &ss[i];
    s->map_len = stack + 2 * page_size;
    s->map = mmap(NULL, s->map_len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_STACK, -1, 0);
    int e = errno;
    if (s->map != MAP_FAILED && (mprotect(s->map, page_size, PROT_NONE) != 0 ||
                                 mprotect(s->map + page_size + stack, page_size, PROT_NONE) != 0)) {
      e = errno;
      munmap(s->map, s->map_len);
      s->map = MAP_FAILED;
    }
    if (s->map == MAP_FAILED) {
      snprintf(err, errlen,
               "core slots: reserving the stack of slot %d of %d failed (%s): PROVANT_CORE_STACK_MB=%ld x "
               "PROVANT_CORE_CONCURRENCY=%d of address space; lower them, or raise the address-space limit (ulimit -v)",
               i + 1, n, strerror(e), stack_mb, n);
      for (int k = 0; k < i; k++) munmap(ss[k].map, ss[k].map_len);
      free(ss);
      return -1;
    }
    s->lo = s->map + page_size;
    s->hi = s->lo + stack;
  }
  slots = ss;
  nslots = n;
  return 0;
}

int env_slots(void) { return nslots; }
unsigned long long env_slot_released_bytes(void) { return atomic_load(&released_bytes); }
unsigned long long env_slot_releases(void) { return atomic_load(&releases); }
uintptr_t env_slot_stack_lo(int slot) { return (uintptr_t)slots[slot].lo; }
uintptr_t env_slot_stack_hi(int slot) { return (uintptr_t)slots[slot].hi; }

// The bytes of the slot's stack resident now (mincore over the whole stack).
size_t env_slot_stack_resident(int slot) {
  env_slot* s = &slots[slot];
  unsigned char* vec = malloc(CHUNK_PAGES);
  size_t resident = 0;
  for (char* bot = s->lo; bot < s->hi;) {
    size_t len = (size_t)CHUNK_PAGES * page_size;
    if ((size_t)(s->hi - bot) < len) len = (size_t)(s->hi - bot);
    if (mincore(bot, len, vec) == 0) {
      for (size_t i = 0; i < len / page_size; i++) resident += vec[i] & 1;
    }
    bot += len;
  }
  free(vec);
  return resident * page_size;
}
