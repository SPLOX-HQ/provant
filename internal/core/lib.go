//go:build cgo

package core

/*
#cgo CFLAGS: -I${SRCDIR}/../../core/lib/include -O2 -fno-omit-frame-pointer
#cgo LDFLAGS: ${SRCDIR}/../../core/lib/libprovantcore.a -L${SRCDIR}/../../core/lib
#cgo LDFLAGS: -Wl,--start-group -lStd -lInit -lleanrt -Wl,--end-group
#cgo LDFLAGS: -lc++ -lc++abi -lgmp -luv -lm -lpthread -lrt -ldl -static-libgcc
#include <stdlib.h>
#include "lib.h"
*/
import "C"

import (
	"errors"
	"runtime"
	"sync"
	"sync/atomic"
	"unicode/utf8"
	"unsafe"

	"github.com/SPLOX-HQ/provant/internal/envint"
	"github.com/SPLOX-HQ/provant/internal/metrics"
)

// The Lean runtime is started once, on an OS thread of its own. Every call into it then runs on
// the calling OS thread, on a stack of its own: one of PROVANT_CORE_CONCURRENCY slots (default
// 2 x GOMAXPROCS, never fewer than 4), each a stack of PROVANT_CORE_STACK_MB (default 4096) of
// reserved address space between guard pages (slot.c). A cgo thread's 8 MiB stack is not enough
// for core functions whose stack use grows with their input; a slot's is. A caller takes a free
// slot from a channel (waiting there, in Go, when every slot is busy: no OS thread is held for it
// meanwhile), and C switches the thread's stack pointer to the slot's stack for the call and back
// (env_stack_call, trampoline_amd64.S and trampoline_arm64.S): no thread is handed the call, no
// thread waits on another. Each thread is registered with the Lean runtime before its first call,
// lazily. A stream state is only ever used by one goroutine at a time (a session belongs to one
// request), so it may move between threads from one step to the next: its reference count is
// touched by one thread at a time, and the runtime's allocator frees an object on any thread.
var (
	slotsOnce sync.Once
	slots     *libSlots
	slotsErr  error
	// Inits counts runtime initializations (tests check it is 1).
	Inits atomic.Int32
	// direct runs calls on the calling thread's own stack: only the cost benchmark and the tests
	// set it (SetDirectForBench), to compare the two.
	direct atomic.Bool
)

// libSlots hands out the slots: one caller per slot at a time, the others waiting on the channel.
type libSlots struct {
	n, stackMB int
	free       chan int
}

func startSlots() (*libSlots, error) {
	// Read through envint, as every integer setting is: unset, empty, not a number or below 1
	// is the default.
	n := max(envint.Get("PROVANT_CORE_CONCURRENCY", 2*runtime.GOMAXPROCS(0), 1), 4)
	stackMB := envint.Get("PROVANT_CORE_STACK_MB", 4096, 1)
	ready := make(chan error)
	go func() {
		runtime.LockOSThread() // never unlocked: the thread that started the runtime stays its own
		if C.env_init() != 0 {
			ready <- errors.New("the core library did not start (its Lean runtime failed to initialize)")
			return
		}
		Inits.Add(1)
		ready <- nil
		select {}
	}()
	if err := <-ready; err != nil {
		return nil, err
	}
	var msg [512]C.char
	if C.env_slots_start(C.int(n), C.long(stackMB), &msg[0], C.size_t(len(msg))) != 0 {
		return nil, errors.New(C.GoString(&msg[0]))
	}
	s := &libSlots{n: n, stackMB: stackMB, free: make(chan int, n)}
	for i := 0; i < n; i++ {
		s.free <- i
	}
	metrics.SetCoreSlots(func() (int, uint64) { return n, uint64(C.env_slot_released_bytes()) })
	return s, nil
}

func getSlots() (*libSlots, error) {
	slotsOnce.Do(func() { slots, slotsErr = startSlots() })
	return slots, slotsErr
}

// run answers j on a slot's stack, on this thread, and returns when it is answered.
func (s *libSlots) run(j *C.env_job) {
	if direct.Load() {
		C.env_job_run(j)
		return
	}
	i := <-s.free
	C.env_slot_run(C.int(i), j)
	s.free <- i
}

// job answers one job of kind on a slot: a (the command, line or text), b (a call's input), state
// (a stream step's), hold (a test touch's wait).
func (s *libSlots) job(kind C.int, a, b []byte, chars C.long, state unsafe.Pointer) (out, errText string, code int, next unsafe.Pointer) {
	return s.jobHold(kind, a, b, chars, 0, state)
}

func (s *libSlots) jobHold(kind C.int, a, b []byte, chars, hold C.long, state unsafe.Pointer) (out, errText string, code int, next unsafe.Pointer) {
	j := &C.env_job{kind: kind, chars: chars, hold: hold, state: state}
	j.a, j.an = cBytes(a)
	if kind == C.ENV_JOB_CALL {
		j.b, j.bn = cBytes(b)
	}
	s.run(j)
	C.free(unsafe.Pointer(j.a))
	if j.b != nil {
		C.free(unsafe.Pointer(j.b))
	}
	out, errText, code, next = goString(j.r.out, j.r.out_len), goString(j.r.err, j.r.err_len), int(j.r.code), j.r.state
	C.env_result_free(&j.r)
	return
}

// SlotStats is the slots' state: their number and stack size (MiB), and the bytes of their stacks
// given back after deep calls (madvise), with how many times. Zeros before the slots exist.
func SlotStats() (n, stackMB int, releasedBytes, releases uint64) {
	if slots == nil {
		return 0, 0, 0, 0
	}
	return slots.n, slots.stackMB, uint64(C.env_slot_released_bytes()), uint64(C.env_slot_releases())
}

// SlotStacks is, for the tests, each slot's stack: its lowest address and one past its highest.
func SlotStacks() [][2]uintptr {
	if slots == nil {
		return nil
	}
	out := make([][2]uintptr, slots.n)
	for i := range out {
		out[i] = [2]uintptr{uintptr(C.env_slot_stack_lo(C.int(i))), uintptr(C.env_slot_stack_hi(C.int(i)))}
	}
	return out
}

// SlotStackResident is, for the tests, the resident bytes of each slot's stack now.
func SlotStackResident() []uint64 {
	if slots == nil {
		return nil
	}
	out := make([]uint64, slots.n)
	for i := range out {
		out[i] = uint64(C.env_slot_stack_resident(C.int(i)))
	}
	return out
}

// SlotHold is, for the tests, a call that holds a slot for us microseconds (every slot busy).
func SlotHold(us int) {
	if s, err := getSlots(); err == nil {
		s.job(C.ENV_JOB_SLEEP, nil, nil, C.long(us), nil)
	}
}

// SlotTouch is, for the tests, a call that uses bytes of its slot's stack, its deepest frame
// waiting holdUS microseconds (on the calling thread's own stack when SetDirectForBench is on).
func SlotTouch(bytes, holdUS int) {
	if s, err := getSlots(); err == nil {
		s.jobHold(C.ENV_JOB_TOUCH, nil, nil, C.long(bytes), C.long(holdUS), nil)
	}
}

// SlotProbe is, for the tests, what a call on a slot finds of its stack: whether every frame up to
// the switch is 16-byte aligned, and the frame-pointer chain back to the thread's own stack.
func SlotProbe() string {
	s, err := getSlots()
	if err != nil {
		return err.Error()
	}
	out, _, _, _ := s.job(C.ENV_JOB_PROBE, nil, nil, 0, nil)
	return out
}

// SetDirectForBench runs every call on the calling thread's own stack (on) or on a slot (off):
// only for the benchmark that compares the two (TestSlotCost) and the tests.
func SetDirectForBench(on bool) { direct.Store(on) }

func goString(p *C.char, n C.size_t) string {
	if p == nil {
		return ""
	}
	return C.GoStringN(p, C.int(n))
}

func cBytes(s []byte) (*C.char, C.size_t) {
	if len(s) == 0 {
		return (*C.char)(C.malloc(1)), 0
	}
	return (*C.char)(C.CBytes(s)), C.size_t(len(s))
}

type libBackend struct{ p *libSlots }

func newLib() (backend, error) {
	p, err := getSlots()
	if err != nil {
		return nil, err
	}
	return &libBackend{p}, nil
}

func (b *libBackend) name() string { return "lib" }

// call answers on a slot's stack, on the calling thread. Every object the call makes is freed
// before it returns, and handles in the registry are shared (multi-threaded) objects of the
// runtime.
func (b *libBackend) call(cmd string, input []byte) (string, string, int) {
	chars := C.long(-1)
	if utf8.Valid(input) {
		chars = C.long(utf8.RuneCount(input))
	}
	out, errText, code, _ := b.p.job(C.ENV_JOB_CALL, []byte(cmd), input, chars, nil)
	if code != 0 {
		errText += "\n" // what the process writes on stderr: the usage line and its newline
	}
	return out, errText, code
}

type libStream struct {
	p     *libSlots
	state unsafe.Pointer // the Lean StreamState; nil before the first line and after the end
	ended bool
	steps int
}

// stepGate bounds how many stream steps run in the core at once (half of GOMAXPROCS, at least 2)
// and serves the first steps of a stream (its opening and first bytes, what its time to first
// byte waits for) before the later ones. A stream step costs CPU for every upstream event, so
// many busy streams at once ask for more CPU than there is. Without the gate a new stream's first
// step would queue for the CPU behind the other streams' deltas. With it the deltas wait instead:
// under overload a stream's later bytes come late rather than its first byte.
//
// Half of GOMAXPROCS and not all of it: the rest of a new stream's way to its first byte runs in
// Go beside the steps. Its admission reads the database (the billing revision, the user, the
// counters, the balance, the recent rows), each read holding a pool connection until its
// goroutine runs again, and the ledger's transactions hold theirs the same way. With as many
// steps as threads those goroutines would wait to run, hold their connections that much longer,
// and make the pool queue.
type stepGate struct {
	mu     sync.Mutex
	free   int
	hi, lo []chan struct{}
}

var gate = &stepGate{free: max(2, runtime.GOMAXPROCS(0)/2)}

func (g *stepGate) acquire(first bool) {
	g.mu.Lock()
	if g.free > 0 {
		g.free--
		g.mu.Unlock()
		return
	}
	ch := make(chan struct{})
	if first {
		g.hi = append(g.hi, ch)
	} else {
		g.lo = append(g.lo, ch)
	}
	g.mu.Unlock()
	<-ch // the slot is handed over by release
}

func (g *stepGate) release() {
	g.mu.Lock()
	defer g.mu.Unlock()
	switch {
	case len(g.hi) > 0:
		close(g.hi[0])
		g.hi = g.hi[1:]
	case len(g.lo) > 0:
		close(g.lo[0])
		g.lo = g.lo[1:]
	default:
		g.free++
	}
}

func (b *libBackend) openStream() (streamBackend, error) {
	return &libStream{p: b.p}, nil
}

func (s *libStream) step(line []byte) (string, string, int, bool) {
	if s.ended {
		return "", "", 0, true
	}
	gate.acquire(s.steps < 3)
	defer gate.release()
	s.steps++
	kind := C.int(C.ENV_JOB_STREAM_STEP) // consumes the old state
	if s.state == nil {
		kind = C.ENV_JOB_STREAM_OPEN
	}
	out, errText, code, next := s.p.job(kind, line, nil, 0, s.state)
	s.state = next
	if s.state == nil {
		s.ended = true
	}
	return out, errText, code, s.ended
}

func (s *libStream) close() {
	if s.state == nil {
		return
	}
	s.p.job(C.ENV_JOB_STREAM_CLOSE, nil, nil, 0, s.state)
	s.state = nil
	s.ended = true
}

func (b *libBackend) sessionLine(line []byte) (string, error) {
	out, errText, code, _ := b.p.job(C.ENV_JOB_SESSION_LINE, line, nil, 0, nil)
	if code != 0 {
		return "", failure("session", code, errText)
	}
	return out, nil
}

// JSONCheck answers "same" when the core's JSON printer and the C one the library writes billing
// answers with give the same text for the value of text, else both texts ("" when text is not
// JSON). For the tests.
func JSONCheck(text string) string {
	p, err := getSlots()
	if err != nil {
		return err.Error()
	}
	out, _, _, _ := p.job(C.ENV_JOB_JSON_CHECK, []byte(text), nil, 0, nil)
	return out
}
