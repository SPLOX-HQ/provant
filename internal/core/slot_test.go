//go:build cgo

package core_test

import (
	"bufio"
	"bytes"
	"compress/gzip"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"regexp"
	"runtime"
	"runtime/debug"
	"runtime/pprof"
	"sort"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"
	"unsafe"

	"github.com/SPLOX-HQ/provant/internal/core"
)

// osThreads is the process's OS thread count (/proc/self/status Threads).
func osThreads(t testing.TB) int {
	b, err := os.ReadFile("/proc/self/status")
	if err != nil {
		t.Fatal(err)
	}
	for _, l := range strings.Split(string(b), "\n") {
		if v, ok := strings.CutPrefix(l, "Threads:"); ok {
			n, _ := strconv.Atoi(strings.TrimSpace(v))
			return n
		}
	}
	t.Fatal("no Threads line")
	return 0
}

// vmRSS is the process's resident set (/proc/self/status VmRSS), in bytes.
func vmRSS(t testing.TB) uint64 {
	b, err := os.ReadFile("/proc/self/status")
	if err != nil {
		t.Fatal(err)
	}
	for _, l := range strings.Split(string(b), "\n") {
		if v, ok := strings.CutPrefix(l, "VmRSS:"); ok {
			n, _ := strconv.ParseUint(strings.TrimSuffix(strings.TrimSpace(v), " kB"), 10, 64)
			return n << 10
		}
	}
	t.Fatal("no VmRSS line")
	return 0
}

// child runs test name of this binary in a child process with env added; its output and error.
func child(name string, env ...string) (string, error) {
	cmd := exec.Command(os.Args[0], "-test.run", "^"+name+"$", "-test.count=1", "-test.v", "-test.timeout=10m")
	cmd.Env = append(childEnv(), env...)
	out, err := cmd.CombinedOutput()
	return string(out), err
}

// childEnv is this process's environment without the slot settings (each child sets its own).
func childEnv() []string {
	var env []string
	for _, kv := range os.Environ() {
		if !strings.HasPrefix(kv, "PROVANT_CORE_CONCURRENCY=") && !strings.HasPrefix(kv, "PROVANT_CORE_STACK_MB=") {
			env = append(env, kv)
		}
	}
	return env
}

// mapping is one line of /proc/self/maps.
type mapping struct {
	lo, hi uintptr
	perms  string
}

func procMaps(t testing.TB) []mapping {
	b, err := os.ReadFile("/proc/self/maps")
	if err != nil {
		t.Fatal(err)
	}
	var ms []mapping
	for _, l := range strings.Split(string(b), "\n") {
		f := strings.Fields(l)
		if len(f) < 2 {
			continue
		}
		a, z, _ := strings.Cut(f[0], "-")
		lo, _ := strconv.ParseUint(a, 16, 64)
		hi, _ := strconv.ParseUint(z, 16, 64)
		ms = append(ms, mapping{uintptr(lo), uintptr(hi), f[1]})
	}
	return ms
}

// smapsRss is the Rss of the mapping of /proc/self/smaps that starts at lo, in bytes (-1: none).
func smapsRss(t testing.TB, lo uintptr) int64 {
	f, err := os.Open("/proc/self/smaps")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	want := fmt.Sprintf("%x-", lo)
	in := false
	for sc.Scan() {
		l := sc.Text()
		if f := strings.Fields(l); len(f) > 0 && !strings.HasSuffix(f[0], ":") { // a mapping's first line
			in = strings.HasPrefix(l, want)
			continue
		}
		if v, ok := strings.CutPrefix(l, "Rss:"); ok && in {
			n, _ := strconv.ParseInt(strings.TrimSuffix(strings.TrimSpace(v), " kB"), 10, 64)
			return n << 10
		}
	}
	return -1
}

// TestSlotThreads: with every slot busy and 2,000 calls waiting, the process has fewer than 50
// OS threads more than with every slot busy and none waiting (callers wait on the channel, in Go,
// not on blocked OS threads), and every waiting call then gets the answer of the direct call (on
// the calling thread's own stack). In a child with PROVANT_CORE_CONCURRENCY=8.
func TestSlotThreads(t *testing.T) {
	out, err := child("TestSlotThreadsChild", "PROVANT_SLOT_CHILD=1", "PROVANT_CORE_CONCURRENCY=8")
	if err != nil || !strings.Contains(out, "SLOT-THREADS ok") {
		t.Fatalf("child: %v\n%s", err, out)
	}
	line := out[strings.Index(out, "SLOT-THREADS"):]
	t.Log(strings.SplitN(line, "\n", 2)[0])
}

func TestSlotThreadsChild(t *testing.T) {
	if os.Getenv("PROVANT_SLOT_CHILD") == "" {
		t.Skip("run by TestSlotThreads")
	}
	lib, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	n, stackMB, _, _ := core.SlotStats()
	if n != 8 || stackMB != 4096 {
		t.Fatalf("slots: %d of %d MiB, want 8 of 4096", n, stackMB)
	}
	ins := [][2]string{
		{"window_of", `{"kind": "calendar_day", "now": 1797010902}`},
		{"meter_value", `{"amount": {"num": "10", "den": "3"}, "unit": "usd"}`},
		{"admit", corpusInput(t, "admit")},
	}
	core.SetDirectForBench(true)
	want := make([]string, len(ins))
	for i, in := range ins {
		want[i] = answer(lib, in[0], in[1])
	}
	core.SetDirectForBench(false)
	var hold sync.WaitGroup
	for i := 0; i < n; i++ {
		hold.Add(1)
		go func() { defer hold.Done(); core.SlotHold(2_000_000) }()
	}
	time.Sleep(400 * time.Millisecond)
	busy := osThreads(t)
	answers := make([]string, 2000)
	var calls sync.WaitGroup
	for i := range answers {
		calls.Add(1)
		go func(i int) {
			defer calls.Done()
			in := ins[i%len(ins)]
			answers[i] = answer(lib, in[0], in[1])
		}(i)
	}
	time.Sleep(600 * time.Millisecond)
	waiting := osThreads(t)
	hold.Wait()
	calls.Wait()
	for i, a := range answers {
		if a != want[i%len(ins)] {
			t.Fatalf("call %d (%s) answered %q, the direct call %q", i, ins[i%len(ins)][0], a, want[i%len(ins)])
		}
	}
	if waiting-busy >= 50 {
		t.Fatalf("OS threads %d with every slot busy -> %d with 2000 calls waiting too", busy, waiting)
	}
	fmt.Printf("SLOT-THREADS ok: %d slots busy: %d OS threads; and 2000 calls waiting: %d (+%d); 2000 answers equal to the direct calls'\n",
		n, busy, waiting, waiting-busy)
}

// corpusInput is the first corpus input of cmd.
func corpusInput(t testing.TB, cmd string) string {
	for _, c := range loadCorpus(t).Calls {
		if c.Cmd == cmd {
			return c.Input
		}
	}
	t.Fatalf("no %s in the corpus", cmd)
	return ""
}

// TestSlotStartFails: when the slots' stacks cannot be reserved, the core does not open, with an
// error naming both variables: under ulimit -v (4 x 4096 MiB in 4 GB), and when
// PROVANT_CORE_STACK_MB x PROVANT_CORE_CONCURRENCY is beyond the address space (4 x 40 TiB in
// 128 TiB).
func TestSlotStartFails(t *testing.T) {
	cases := []struct {
		name, shell string
		env         []string
	}{
		{"ulimit -v 4000000, 4 x 4096 MiB", `ulimit -v 4000000 && exec "$0" -test.run '^TestSlotStartFailsChild$' -test.count=1 -test.v`,
			[]string{"PROVANT_CORE_CONCURRENCY=4", "PROVANT_CORE_STACK_MB=4096"}},
		{"4 x 40 TiB: each fits the address space, all four do not", `exec "$0" -test.run '^TestSlotStartFailsChild$' -test.count=1 -test.v`,
			[]string{"PROVANT_CORE_CONCURRENCY=4", "PROVANT_CORE_STACK_MB=41943040"}},
	}
	for _, c := range cases {
		cmd := exec.Command("sh", "-c", c.shell, os.Args[0])
		cmd.Env = append(childEnv(), append([]string{"PROVANT_SLOT_CHILD=1"}, c.env...)...)
		b, _ := cmd.CombinedOutput()
		out := string(b)
		if !strings.Contains(out, "SLOT-START refused:") || !strings.Contains(out, "PROVANT_CORE_STACK_MB") ||
			!strings.Contains(out, "PROVANT_CORE_CONCURRENCY") {
			t.Fatalf("%s: %s", c.name, out)
		}
		t.Logf("PASS the core does not open when the slots' stacks cannot be reserved (%s): %s", c.name,
			strings.TrimSpace(strings.SplitN(out[strings.Index(out, "SLOT-START"):], "\n", 2)[0]))
	}
}

func TestSlotStartFailsChild(t *testing.T) {
	if os.Getenv("PROVANT_SLOT_CHILD") == "" {
		t.Skip("run by TestSlotStartFails and TestSlotSettings")
	}
	if _, err := core.Open("lib", ""); err != nil {
		fmt.Printf("SLOT-START refused: %v\n", err)
		return
	}
	n, stackMB, _, _ := core.SlotStats()
	fmt.Printf("SLOT-START opened: %d slots of %d MiB\n", n, stackMB)
}

// TestSlotSettings: PROVANT_CORE_CONCURRENCY and PROVANT_CORE_STACK_MB are read through envint,
// as every integer setting is: unset, empty, not a number or below 1 is the default (2 x
// GOMAXPROCS slots, at least 4; 4096 MiB), and fewer than 4 slots are raised to 4. Each case
// opens the core in a child process and reads the slots it got.
func TestSlotSettings(t *testing.T) {
	def := max(2*runtime.GOMAXPROCS(0), 4)
	cases := []struct {
		env        []string
		n, stackMB int
	}{
		{nil, def, 4096},
		{[]string{"PROVANT_CORE_CONCURRENCY=", "PROVANT_CORE_STACK_MB="}, def, 4096},
		{[]string{"PROVANT_CORE_CONCURRENCY=lots", "PROVANT_CORE_STACK_MB=12ms"}, def, 4096},
		{[]string{"PROVANT_CORE_CONCURRENCY=0", "PROVANT_CORE_STACK_MB=0"}, def, 4096},
		{[]string{"PROVANT_CORE_CONCURRENCY=-3", "PROVANT_CORE_STACK_MB=-1"}, def, 4096},
		{[]string{"PROVANT_CORE_CONCURRENCY=2.5", "PROVANT_CORE_STACK_MB=1e3"}, def, 4096},
		{[]string{"PROVANT_CORE_CONCURRENCY=2", "PROVANT_CORE_STACK_MB=64"}, 4, 64},
		{[]string{"PROVANT_CORE_CONCURRENCY=6", "PROVANT_CORE_STACK_MB=128"}, 6, 128},
	}
	for _, c := range cases {
		out, err := child("TestSlotStartFailsChild", append([]string{"PROVANT_SLOT_CHILD=1"}, c.env...)...)
		want := fmt.Sprintf("SLOT-START opened: %d slots of %d MiB", c.n, c.stackMB)
		if err != nil || !strings.Contains(out, want) {
			t.Fatalf("%v: want %q: %v\n%s", c.env, want, err, out)
		}
	}
	t.Logf("PASS PROVANT_CORE_CONCURRENCY and PROVANT_CORE_STACK_MB through envint: unset, empty, not a number, 0, negative "+
		"and fractional -> the defaults (%d slots, 4096 MiB); 2 slots -> 4; 6 slots of 128 MiB as given", def)
}

// TestSlotMaps: the core reserves PROVANT_CORE_CONCURRENCY stacks of PROVANT_CORE_STACK_MB MiB,
// each a read-write mapping with a PROT_NONE guard page right below it (and one right above it,
// which keeps it apart from its neighbours) in /proc/self/maps, and none of it is resident until
// a call touches it: VmRSS does not grow by the reservation (24 GiB here), and each stack's Rss
// in /proc/self/smaps stays small after calls. In a child with 6 slots of 4096 MiB.
func TestSlotMaps(t *testing.T) {
	out, err := child("TestSlotMapsChild", "PROVANT_SLOT_CHILD=1", "PROVANT_CORE_CONCURRENCY=6", "PROVANT_CORE_STACK_MB=4096")
	if err != nil || !strings.Contains(out, "SLOT-MAPS ok") {
		t.Fatalf("child: %v\n%s", err, out)
	}
	t.Log(strings.SplitN(out[strings.Index(out, "SLOT-MAPS"):], "\n", 2)[0])
}

func TestSlotMapsChild(t *testing.T) {
	if os.Getenv("PROVANT_SLOT_CHILD") == "" {
		t.Skip("run by TestSlotMaps")
	}
	runtime.GC()
	before := vmRSS(t)
	lib, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	after := vmRSS(t)
	n, stackMB, _, _ := core.SlotStats()
	stacks := core.SlotStacks()
	if n != 6 || len(stacks) != 6 || stackMB != 4096 {
		t.Fatalf("slots: %d (%d stacks) of %d MiB", n, len(stacks), stackMB)
	}
	page := uintptr(os.Getpagesize())
	ms := procMaps(t)
	found := 0
	for _, s := range stacks {
		var stack, below, above *mapping
		for i := range ms {
			switch {
			case ms[i].lo == s[0] && ms[i].hi == s[1]:
				stack = &ms[i]
			case ms[i].hi == s[0]:
				below = &ms[i]
			case ms[i].lo == s[1]:
				above = &ms[i]
			}
		}
		if stack == nil || !strings.HasPrefix(stack.perms, "rw") || s[1]-s[0] != uintptr(stackMB)<<20 {
			t.Fatalf("stack %x-%x: no read-write mapping of %d MiB (%v)", s[0], s[1], stackMB, stack)
		}
		if below == nil || below.perms != "---p" || below.hi-below.lo < page {
			t.Fatalf("stack %x-%x: no PROT_NONE guard page right below it (%v)", s[0], s[1], below)
		}
		if above == nil || above.perms != "---p" {
			t.Fatalf("stack %x-%x: no PROT_NONE page right above it (%v)", s[0], s[1], above)
		}
		if r := smapsRss(t, s[0]); r < 0 || r > 64<<10 {
			t.Fatalf("stack %x-%x: Rss %d bytes right after the reservation", s[0], s[1], r)
		}
		found++
	}
	for i := 0; i < 200; i++ {
		if _, err := lib.Call("window_of", []byte(`{"kind": "calendar_day", "now": 1797010902}`)); err != nil {
			t.Fatal(err)
		}
	}
	var used int64
	for _, s := range stacks {
		r := smapsRss(t, s[0])
		if r > 1<<20 {
			t.Fatalf("stack %x-%x: Rss %d bytes after 200 calls", s[0], s[1], r)
		}
		used += r
	}
	reserved := uint64(n) * uint64(stackMB) << 20
	if after > before && after-before > 256<<20 {
		t.Fatalf("VmRSS %d -> %d MiB opening the core (%d GiB of stacks reserved)", before>>20, after>>20, reserved>>30)
	}
	fmt.Printf("SLOT-MAPS ok: %d stacks of %d MiB, each read-write between PROT_NONE guard pages; VmRSS %d -> %d MiB opening the core "+
		"(%d GiB reserved); stacks' Rss %d KiB in all after 200 calls\n", found, stackMB, before>>20, after>>20, reserved>>30, used>>10)
}

// TestSlotProbe: a call on a slot finds its stack 16-byte aligned in every frame up to the switch,
// and walks the frame-pointer chain from its frame across the slot's stack back to the frame on
// the thread's own stack that switched to it (the trampoline's, returned to from inside
// env_stack_call), whose own saved frame pointer goes on up that stack.
func TestSlotProbe(t *testing.T) {
	if _, err := core.Open("lib", ""); err != nil {
		t.Fatal(err)
	}
	var wg sync.WaitGroup
	outs := make([]string, 16)
	for i := range outs {
		wg.Add(1)
		go func(i int) { defer wg.Done(); outs[i] = core.SlotProbe() }(i)
	}
	wg.Wait()
	re := regexp.MustCompile(`^on_slot=1 aligned=1 frames=([0-9]+) back=1 ret_in_trampoline=1 chain_continues=1$`)
	for _, o := range outs {
		m := re.FindStringSubmatch(o)
		if m == nil || m[1] == "0" {
			t.Fatalf("probe: %q", o)
		}
	}
	t.Logf("PASS stack probe on a slot (%s, 16 calls at once): %s", runtime.GOARCH, outs[0])
}

// TestSlotStack: a 1 GiB stack touch (the ENV_JOB_TOUCH hook) through a slot completes in a child
// process, and after it the slot's deep pages are released (the stack mapping's Rss in
// /proc/self/smaps from at least 1 GiB, while the touch holds its deepest frame, to under 64 MiB
// once it returned); the same touch on the calling thread's own stack (8 MiB) crashes its child;
// and a touch larger than the slot's stack (128 MiB on 64 MiB slots) kills its child by a signal
// at the slot's guard page (Go reports the SIGSEGV and its address; GOTRACEBACK=crash makes the
// runtime end the process by a signal).
func TestSlotStack(t *testing.T) {
	out, err := child("TestSlotStackChild", "PROVANT_SLOT_CHILD=touch", "PROVANT_CORE_CONCURRENCY=4")
	if err != nil || !strings.Contains(out, "SLOT-TOUCH ok") {
		t.Fatalf("1 GiB through a slot: %v\n%s", err, out)
	}
	t.Log(strings.SplitN(out[strings.Index(out, "SLOT-TOUCH ok"):], "\n", 2)[0])

	out, err = child("TestSlotStackChild", "PROVANT_SLOT_CHILD=direct", "PROVANT_CORE_CONCURRENCY=4")
	if err == nil || strings.Contains(out, "SLOT-DIRECT survived") || !strings.Contains(out, "SLOT-DIRECT touching") {
		t.Fatalf("1 GiB on the thread's own stack did not crash its child: %v\n%s", err, lastLines(out, 20))
	}
	t.Logf("the same 1 GiB on the calling thread's own stack crashed its child: %v (%s)", err, firstMatch(out, `SIGSEGV[^\n]*|fatal error[^\n]*`))

	cmd := exec.Command(os.Args[0], "-test.run", "^TestSlotStackChild$", "-test.count=1", "-test.v")
	cmd.Env = append(childEnv(), "PROVANT_SLOT_CHILD=overflow", "PROVANT_CORE_CONCURRENCY=4", "PROVANT_CORE_STACK_MB=64", "GOTRACEBACK=crash")
	b, err := cmd.CombinedOutput()
	out = string(b)
	var ee *exec.ExitError
	if !errors.As(err, &ee) {
		t.Fatalf("128 MiB on a 64 MiB slot: %v\n%s", err, lastLines(out, 20))
	}
	ws := ee.Sys().(syscall.WaitStatus)
	guards := regexp.MustCompile(`guard ([0-9a-f]+)-([0-9a-f]+)`).FindAllStringSubmatch(out, -1)
	am := regexp.MustCompile(`SIGSEGV[\s\S]{0,120}?addr=0x([0-9a-f]+)`).FindStringSubmatch(out)
	if !ws.Signaled() || len(guards) != 4 || am == nil {
		t.Fatalf("128 MiB on a 64 MiB slot: signaled %v (%v), %d guard ranges, fault %v\n%s", ws.Signaled(), ws.Signal(), len(guards), am, lastLines(out, 30))
	}
	addr, _ := strconv.ParseUint(am[1], 16, 64)
	in := false
	for _, g := range guards {
		lo, _ := strconv.ParseUint(g[1], 16, 64)
		hi, _ := strconv.ParseUint(g[2], 16, 64)
		in = in || (addr >= lo && addr < hi)
	}
	if !in || strings.Contains(out, "SLOT-OVERFLOW survived") {
		t.Fatalf("the fault at %x is not on a slot's guard page %v", addr, guards)
	}
	t.Logf("PASS 1 GiB through a slot completes and is released; on the thread's own stack it crashes; 128 MiB on a 64 MiB slot: "+
		"SIGSEGV at %#x, on the slot's guard page, child killed by signal %v", addr, ws.Signal())
}

func firstMatch(s, re string) string {
	if m := regexp.MustCompile(re).FindString(s); m != "" {
		return m
	}
	return "no fault line"
}

func TestSlotStackChild(t *testing.T) {
	mode := os.Getenv("PROVANT_SLOT_CHILD")
	if mode != "touch" && mode != "direct" && mode != "overflow" {
		t.Skip("run by TestSlotStack")
	}
	if _, err := core.Open("lib", ""); err != nil {
		t.Fatal(err)
	}
	stacks := core.SlotStacks()
	page := uintptr(os.Getpagesize())
	switch mode {
	case "touch":
		_, _, rel0, _ := core.SlotStats()
		done := make(chan struct{})
		go func() { core.SlotTouch(1<<30, 3_000_000); close(done) }()
		// While the touch holds its deepest frame: the Rss of the slot's stack it runs on.
		var during int64
		deadline := time.Now().Add(60 * time.Second)
		for during < 1<<30 && time.Now().Before(deadline) {
			time.Sleep(100 * time.Millisecond)
			for _, s := range stacks {
				during = max(during, smapsRss(t, s[0]))
			}
		}
		<-done
		var after int64
		for _, s := range stacks {
			after = max(after, smapsRss(t, s[0]))
		}
		_, _, rel1, _ := core.SlotStats()
		if during < 1<<30 || after >= 64<<20 || rel1-rel0 < 512<<20 {
			t.Fatalf("1 GiB touch: stack Rss %d MiB during, %d MiB after, %d MiB released", during>>20, after>>20, (rel1-rel0)>>20)
		}
		fmt.Printf("SLOT-TOUCH ok: 1 GiB of stack touched through a slot: the slot's stack Rss %d MiB during the call, %d MiB after it "+
			"(%d MiB released by madvise)\n", during>>20, after>>20, (rel1-rel0)>>20)
	case "direct":
		core.SetDirectForBench(true)
		fmt.Println("SLOT-DIRECT touching 1 GiB on the calling thread's own stack")
		core.SlotTouch(1<<30, 0)
		fmt.Println("SLOT-DIRECT survived")
	case "overflow":
		for _, s := range stacks {
			fmt.Printf("guard %x-%x\n", s[0]-page, s[0])
		}
		core.SlotTouch(128<<20, 0)
		fmt.Println("SLOT-OVERFLOW survived")
	}
}

// TestSlotProfile: a 10 s CPU profile (runtime/pprof) taken while 8 goroutines run core calls on
// slots completes without a crash and holds samples (SIGPROF lands on threads running on a slot's
// stack all the while).
func TestSlotProfile(t *testing.T) {
	if os.Getenv("PROVANT_SLOT_PROFILE") == "" {
		t.Skip("10 s: set PROVANT_SLOT_PROFILE=1 (acceptance.sh does)")
	}
	lib, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	ins := [][2]string{{"admit", corpusInput(t, "admit")}, {"charge", corpusInput(t, "charge")},
		{"window_of", `{"kind": "calendar_day", "now": 1797010902}`}}
	var buf bytes.Buffer
	if err := pprof.StartCPUProfile(&buf); err != nil {
		t.Fatal(err)
	}
	stop := make(chan struct{})
	var calls [8]int
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for {
				select {
				case <-stop:
					return
				default:
				}
				in := ins[calls[g]%len(ins)]
				if _, err := lib.Call(in[0], []byte(in[1])); err != nil && in[0] != "charge" {
					t.Error(err)
					return
				}
				if calls[g]++; calls[g]%32 == 0 {
					runtime.Gosched() // through the scheduler: the thread gets its own profiling timer
				}
			}
		}(g)
	}
	time.Sleep(10 * time.Second)
	close(stop)
	wg.Wait()
	pprof.StopCPUProfile()
	stacks, samples, err := profileSamples(buf.Bytes())
	if err != nil || samples == 0 {
		t.Fatalf("profile: %d samples, %v (%d bytes)", samples, err, buf.Len())
	}
	total := 0
	for _, c := range calls {
		total += c
	}
	t.Logf("PASS a 10 s CPU profile while 8 goroutines ran %d core calls on slots: no crash, %d samples in %d stacks (%d bytes)", total, samples, stacks, buf.Len())
}

// profileSamples reads a gzipped pprof profile: its Sample messages (top-level field 2: one per
// distinct stack) and the samples they count (the first of each one's values, field 2), reading
// every field of it.
func profileSamples(gz []byte) (stacks, samples int, err error) {
	r, err := gzip.NewReader(bytes.NewReader(gz))
	if err != nil {
		return 0, 0, err
	}
	b, err := io.ReadAll(r)
	if err != nil {
		return 0, 0, err
	}
	varint := func(b *[]byte) (uint64, error) {
		var v uint64
		for s := uint(0); s < 64; s += 7 {
			if len(*b) == 0 {
				return 0, io.ErrUnexpectedEOF
			}
			c := (*b)[0]
			*b = (*b)[1:]
			v |= uint64(c&0x7f) << s
			if c < 0x80 {
				return v, nil
			}
		}
		return 0, errors.New("varint too long")
	}
	// fields calls f for each field of the message in b: its number, and its bytes when it is
	// length-delimited (body) or its value when it is a varint (val).
	fields := func(b []byte, f func(num uint64, body []byte, val uint64)) error {
		for len(b) > 0 {
			tag, err := varint(&b)
			if err != nil {
				return err
			}
			switch tag & 7 {
			case 0:
				v, err := varint(&b)
				if err != nil {
					return err
				}
				f(tag>>3, nil, v)
			case 2:
				l, err := varint(&b)
				if err != nil || uint64(len(b)) < l {
					return errors.New("bad length")
				}
				f(tag>>3, b[:l], 0)
				b = b[l:]
			case 1:
				b = b[min(8, len(b)):]
			case 5:
				b = b[min(4, len(b)):]
			default:
				return fmt.Errorf("wire type %d", tag&7)
			}
		}
		return nil
	}
	err = fields(b, func(num uint64, body []byte, _ uint64) {
		if num != 2 || body == nil {
			return
		}
		stacks++
		first := true // the sample's values: [count, nanoseconds], packed or one varint field each
		fields(body, func(num uint64, vals []byte, v uint64) {
			if num != 2 || !first {
				return
			}
			first = false
			if vals != nil {
				v, _ = varint(&vals)
			}
			samples += int(v)
		})
	})
	return stacks, samples, err
}

// stackCheck: every slot's resident stack is at most 17 MiB (the kept 16 MiB top and the probe
// window below it).
func stackCheck(t *testing.T, after string) {
	t.Helper()
	for i, r := range core.SlotStackResident() {
		if r > 17<<20 {
			t.Fatalf("after %s: slot %d has %.1f MiB of its stack resident (more than 17)", after, i, float64(r)/(1<<20))
		}
	}
}

// TestSlotStackRelease: after calls that used more than 16 MiB of a slot's stack (a test recursion
// of 256 MiB, the 20,000-chunk stream charge, the depth-50,000 arguments), every slot has at most
// 17 MiB of its stack resident, and the released-bytes counter grew.
func TestSlotStackRelease(t *testing.T) {
	if os.Getenv("PROVANT_STACK_TEST") == "" {
		t.Skip("slow (a minute): set PROVANT_STACK_TEST=1 (acceptance.sh does)")
	}
	lib, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	_, _, rel0, n0 := core.SlotStats()
	core.SlotTouch(256<<20, 0)
	stackCheck(t, "a 256 MiB recursion")
	_, _, rel1, n1 := core.SlotStats()
	if rel1-rel0 < 128<<20 || n1 == n0 {
		t.Fatalf("a 256 MiB recursion: %d bytes released (%d times)", rel1-rel0, n1-n0)
	}
	cs := readChargeStream(t)
	in, err := chargeInput(cs, "chat", 20_000)
	if err != nil {
		t.Fatal(err)
	}
	out, err := handleCall(lib, "charge_h", cs.load, in)
	if err != nil || !strings.Contains(out, "charge") {
		t.Fatalf("20,000-chunk stream charge: %v %.200s", err, out)
	}
	stackCheck(t, "the 20,000-chunk stream charge")
	_, _, rel2, n2 := core.SlotStats()
	seed := chatRoutedSeed(t)
	for _, a := range argumentShapes[:2] {
		in, _ := chatRoutedWith(seed, "mockanth/claude-big", toolCallMessages(a.text()))
		if _, err := lib.Call("chat_routed", in); err != nil && !strings.Contains(err.Error(), "usage") {
			t.Logf("%s: %v", a.name, err)
		}
		stackCheck(t, a.name)
	}
	_, _, rel3, n3 := core.SlotStats()
	t.Logf("PASS slots' stacks after deep calls: at most 17 MiB resident each; released %.0f MiB in %d releases "+
		"(256 MiB recursion %.0f MiB, 20,000-chunk charge %.0f MiB, depth-50,000 arguments %.0f MiB)",
		float64(rel3-rel0)/(1<<20), n3-n0, float64(rel1-rel0)/(1<<20), float64(rel2-rel1)/(1<<20), float64(rel3-rel2)/(1<<20))
	if rel2 == rel1 && n2 == n1 {
		t.Log("the 20,000-chunk charge stayed under 16 MiB of stack")
	}
}

// handleInput loads cmd's handle case (the corpus call the benchmarks use) and answers the input
// of cmd_h through it.
func handleInput(t testing.TB, lib *core.Core, cmd string) []byte {
	plain := ""
	for _, c := range loadCorpus(t).Calls {
		if c.Cmd == cmd {
			plain = c.Input
			break
		}
	}
	var hc *hcase
	for _, c := range handleCases(t, loadCorpus(t)) {
		if c.cmd == cmd && c.plain == plain {
			c := c
			hc = &c
			break
		}
	}
	if hc == nil {
		t.Fatalf("no handle case for %s", cmd)
	}
	lb, _ := json.Marshal(hc.load)
	out, err := lib.Call("load", lb)
	if err != nil {
		t.Fatal(err)
	}
	var l struct {
		Loaded struct {
			Handle int64 `json:"handle"`
		} `json:"loaded"`
	}
	if err := json.Unmarshal([]byte(out), &l); err != nil {
		t.Fatalf("load: %s", out)
	}
	in := map[string]any{"handle": l.Loaded.Handle}
	for k, v := range hc.viaH {
		in[k] = v
	}
	ib, _ := json.Marshal(in)
	return ib
}

// costRun is one 1-second run: calls, wall time and the process's CPU time (getrusage, user +
// system) per call.
type costRun struct {
	calls     int
	ns, cpuNs float64
}

func cpuNow() time.Duration {
	var ru syscall.Rusage
	syscall.Getrusage(syscall.RUSAGE_SELF, &ru)
	return time.Duration(ru.Utime.Nano() + ru.Stime.Nano())
}

// costPair is one pair of 1-second benchmarks of cmd: a run on a slot and a run on the calling
// thread's own stack, interleaved in blocks of about 5 ms (first in the order given, then
// alternating) until each side has 1 s of calls, so that both runs see the same machine: what
// other jobs do to the CPU's speed meanwhile they do to both. Each side's run is its calls, the
// wall time of its blocks and the process CPU time (getrusage, user + system) of its blocks. The
// goroutine stays on one OS thread and the Go collector waits until the pair ends: neither is what
// is compared, and both add noise.
func costPair(t testing.TB, lib *core.Core, cmd string, in []byte, slotFirst bool) (slot, direct costRun) {
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	defer core.SetDirectForBench(false)
	for _, d := range []bool{true, false} { // warm both: the thread registered, caches filled
		core.SetDirectForBench(d)
		for i := 0; i < 50; i++ {
			lib.Call(cmd, in)
		}
	}
	runtime.GC()
	gc := debug.SetGCPercent(-1)
	defer debug.SetGCPercent(gc)
	var wall, cpu [2]time.Duration // [0] slot, [1] direct
	var calls [2]int
	side := 1
	if slotFirst {
		side = 0
	}
	for wall[0] < time.Second || wall[1] < time.Second {
		if wall[side] >= time.Second {
			side = 1 - side
		}
		core.SetDirectForBench(side == 1)
		c0, t0 := cpuNow(), time.Now()
		for time.Since(t0) < 5*time.Millisecond {
			for k := 0; k < 4; k++ {
				if _, err := lib.Call(cmd, in); err != nil {
					t.Fatal(err)
				}
			}
			calls[side] += 4
		}
		wall[side] += time.Since(t0)
		cpu[side] += cpuNow() - c0
		side = 1 - side
	}
	run := func(k int) costRun {
		return costRun{calls[k], float64(wall[k].Nanoseconds()) / float64(calls[k]), float64(cpu[k].Nanoseconds()) / float64(calls[k])}
	}
	return run(0), run(1)
}

// pinThread keeps the calling (locked) OS thread on the CPU it runs on and raises its priority to
// nice -10 where that is allowed; what it did.
func pinThread() string {
	// The CPU the thread last ran on: field 39 of /proc/thread-self/stat (the 37th after the
	// command name's closing parenthesis).
	b, err := os.ReadFile("/proc/thread-self/stat")
	if err != nil || bytes.LastIndexByte(b, ')') < 0 {
		return "not pinned"
	}
	f := strings.Fields(string(b[bytes.LastIndexByte(b, ')')+1:]))
	if len(f) < 37 {
		return "not pinned"
	}
	cpu, err := strconv.Atoi(f[36])
	if err != nil || cpu < 0 || cpu >= 1024 {
		return "not pinned"
	}
	var mask [16]uint64
	mask[cpu/64] |= 1 << (cpu % 64)
	done := fmt.Sprintf("one thread on CPU %d", cpu)
	if _, _, e := syscall.RawSyscall(syscall.SYS_SCHED_SETAFFINITY, 0, unsafe.Sizeof(mask), uintptr(unsafe.Pointer(&mask))); e != 0 {
		done = "one thread, not pinned"
	}
	if syscall.Setpriority(syscall.PRIO_PROCESS, syscall.Gettid(), -10) == nil {
		done += ", nice -10"
	}
	return done
}

// TestSlotCost: admit, charge and ledger_step through lib+handle on a slot against the same calls
// directly on the calling thread's own stack, in 11 pairs of 1-second runs (costPair: the two runs
// of a pair alternate in 5 ms blocks, the side that starts alternating from pair to pair). For
// each command the fastest slot run is at most 1.03 x the fastest direct run (load on the machine
// only adds time), and the process CPU time per call of the slot path's best run is at most 1.05 x
// the direct path's (nothing spins). Every run is printed, then the table. PROVANT_SLOT_BENCH=1
// (scripts/bench-slots.sh, acceptance.sh).
func TestSlotCost(t *testing.T) {
	if os.Getenv("PROVANT_SLOT_BENCH") == "" {
		t.Skip("set PROVANT_SLOT_BENCH=1 (scripts/bench-slots.sh)")
	}
	lib, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	// Both sides run on this goroutine, on one OS thread kept on one CPU at a raised priority
	// (nice -10, when allowed): what other jobs on the machine do to one side they do to the other,
	// and time slices taken by them stay out of the runs as far as they can.
	runtime.LockOSThread()
	defer runtime.UnlockOSThread()
	pinned := pinThread()
	const pairs = 11
	var table strings.Builder
	table.WriteString("| command | slot fastest ns/op | direct fastest ns/op | ratio | slot CPU ns/call | direct CPU ns/call | CPU ratio | result |\n" +
		"|---|---:|---:|---:|---:|---:|---:|---|\n")
	failed := false
	for _, cmd := range []string{"admit", "charge", "ledger_step"} {
		in := handleInput(t, lib, cmd)
		var slot, direct []costRun
		for i := 0; i < pairs; i++ {
			s, d := costPair(t, lib, cmd+"_h", in, i%2 == 0)
			slot, direct = append(slot, s), append(direct, d)
			fmt.Printf("RUN %s_h pair %2d  slot %8.0f ns/op  CPU %8.0f ns/call  (%d calls) | direct %8.0f ns/op  CPU %8.0f ns/call  (%d calls)\n",
				cmd, i+1, s.ns, s.cpuNs, s.calls, d.ns, d.cpuNs, d.calls)
		}
		best := func(rs []costRun, f func(costRun) float64) float64 {
			v := make([]float64, len(rs))
			for i, r := range rs {
				v[i] = f(r)
			}
			sort.Float64s(v)
			return v[0]
		}
		sNs, dNs := best(slot, func(r costRun) float64 { return r.ns }), best(direct, func(r costRun) float64 { return r.ns })
		sCPU, dCPU := best(slot, func(r costRun) float64 { return r.cpuNs }), best(direct, func(r costRun) float64 { return r.cpuNs })
		res := "PASS"
		if sNs/dNs > 1.03 || sCPU/dCPU > 1.05 {
			res, failed = "FAIL", true
		}
		fmt.Fprintf(&table, "| %s_h | %.0f | %.0f | %.3f | %.0f | %.0f | %.3f | %s |\n", cmd, sNs, dNs, sNs/dNs, sCPU, dCPU, sCPU/dCPU, res)
	}
	fmt.Printf("slot cost, lib+handle, %d pairs of 1 s runs, the two runs of a pair alternating in 5 ms blocks (slot = the calling thread on "+
		"a slot's stack, direct = the calling thread's own stack; %s); ratio of the fastest runs <= 1.03, CPU per call of the best runs <= 1.05:\n%s",
		pairs, pinned, table.String())
	if p := os.Getenv("PROVANT_SLOT_BENCH_TABLE"); p != "" {
		os.WriteFile(p, []byte(table.String()), 0o644)
	}
	if failed {
		t.Fatal("a slot/direct ratio is above its bound")
	}
}
