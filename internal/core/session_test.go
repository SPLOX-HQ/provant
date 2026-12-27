//go:build cgo

package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/rand"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/core"
)

// In exec mode the handles live in one `app session` process. When it ends (an OOM kill, a crash),
// the next call starts a new one whose registry numbers its handles from 0 again. The handles of
// the ended process must be loaded into the new one before they serve, answer with their own config
// only, and retiring one must never unload another.

// sessionConfigs are three configs whose charge_h answers differ (the big model's input price 3,
// 4 and 5), their billing section, and the charge_h input (without "handle").
func sessionConfigs(t *testing.T) (cfgs [3]json.RawMessage, billing json.RawMessage, viaH map[string]json.RawMessage) {
	t.Helper()
	var load map[string]json.RawMessage
	for _, hc := range handleCases(t, loadCorpus(t)) {
		if hc.cmd == "charge" && len(hc.viaH) > 0 {
			if _, ok := hc.viaH["user"]; ok {
				load, viaH = hc.load, hc.viaH
				break
			}
		}
	}
	if load == nil {
		t.Fatal("no charge case in the corpus")
	}
	// Edited as text: the core reads the config as written.
	for i, in := range []string{"3", "4", "5"} {
		cfgs[i] = bytes.Replace(load["config"], []byte(`"price": {"in": 3,`), []byte(`"price": {"in": `+in+`,`), 1)
	}
	if bytes.Equal(cfgs[0], cfgs[1]) || !bytes.Equal(cfgs[0], load["config"]) {
		t.Fatal("no big model price in the corpus config")
	}
	return cfgs, load["billing"], viaH
}

func chargeVia(t *testing.T, h *core.Handle, viaH map[string]json.RawMessage) (string, error) {
	in := map[string]any{}
	for k, v := range viaH {
		in[k] = v
	}
	return h.Run("charge_h", in)
}

// sessionLog records the lines written to the session process, by generation.
type sessionLog struct {
	mu    sync.Mutex
	lines []sessionLine
}

type sessionLine struct {
	gen          int64
	line, answer string
}

func (l *sessionLog) add(gen int64, line []byte, answer string) {
	l.mu.Lock()
	l.lines = append(l.lines, sessionLine{gen, string(line), answer})
	l.mu.Unlock()
}

// check fails t when a line names a handle id its own process did not answer to a load before it:
// no id of an older process reaches a newer one.
func (l *sessionLog) check(t *testing.T) (gens int64, lines int) {
	t.Helper()
	l.mu.Lock()
	defer l.mu.Unlock()
	loaded := map[int64]map[int64]bool{}
	for _, x := range l.lines {
		var ln struct {
			Cmd   string `json:"cmd"`
			Input struct {
				Handle *int64 `json:"handle"`
			} `json:"input"`
		}
		if err := json.Unmarshal([]byte(x.line), &ln); err != nil {
			t.Fatalf("session line is not JSON: %v", err)
		}
		if loaded[x.gen] == nil {
			loaded[x.gen] = map[int64]bool{}
		}
		gens = max(gens, x.gen)
		switch {
		case ln.Cmd == "load":
			ans := x.answer
			var s string
			if json.Unmarshal([]byte(ans), &s) == nil {
				ans = s
			}
			var a struct {
				Loaded *struct {
					Handle int64 `json:"handle"`
				} `json:"loaded"`
			}
			if json.Unmarshal([]byte(ans), &a) == nil && a.Loaded != nil {
				loaded[x.gen][a.Loaded.Handle] = true
			}
		case ln.Input.Handle != nil:
			if !loaded[x.gen][*ln.Input.Handle] {
				t.Errorf("generation %d: %s names handle %d, which no load of that process answered", x.gen, ln.Cmd, *ln.Input.Handle)
			}
		}
	}
	return gens, len(l.lines)
}

func killSession(t *testing.T, c *core.Core) int64 {
	t.Helper()
	pid, gen := c.SessionPID()
	if pid == 0 {
		t.Fatal("no session process runs")
	}
	if err := syscall.Kill(pid, syscall.SIGKILL); err != nil {
		t.Fatal(err)
	}
	time.Sleep(50 * time.Millisecond)
	return gen
}

func TestExecSessionRestart(t *testing.T) {
	ex, err := core.Open("exec", appPath(t))
	if err != nil {
		t.Fatal(err)
	}
	var log sessionLog
	ex.SessionHook(log.add)
	cfgs, billing, viaH := sessionConfigs(t)
	var bil any = billing
	load := func(i int) *core.Handle {
		h, err := ex.Load(cfgs[i], bil, nil)
		if err != nil {
			t.Fatal(err)
		}
		return h
	}
	want := [3]string{}
	own := func(what string, h *core.Handle, i int) {
		t.Helper()
		got, err := chargeVia(t, h, viaH)
		if err != nil {
			t.Fatalf("%s: %v", what, err)
		}
		if got != want[i] {
			t.Fatalf("%s: answered %s, want config %d's %s", what, costOf(got), i, costOf(want[i]))
		}
		t.Logf("%s: config %d's prices %s", what, i, costOf(got))
	}
	hA, hB := load(0), load(1)
	for i, h := range []*core.Handle{hA, hB} {
		if want[i], err = chargeVia(t, h, viaH); err != nil {
			t.Fatal(err)
		}
	}
	hC := load(2)
	if want[2], err = chargeVia(t, hC, viaH); err != nil {
		t.Fatal(err)
	}
	if want[0] == want[1] || want[1] == want[2] {
		t.Fatalf("the configs answer alike: %s %s %s", costOf(want[0]), costOf(want[1]), costOf(want[2]))
	}
	hC.Retire()

	// 1. The process ends (SIGKILL, as an OOM kill ends it): the next call through A starts a new
	// one, into which A and B are loaded before it serves.
	gen := killSession(t, ex)
	t.Logf("1. the session process of generation %d is killed", gen)
	own("2. charge_h through A after the restart", hA, 0)
	own("3. charge_h through B after the restart", hB, 1)
	// 4. A load into the new process (a config reload), then handle A is retired: B and the new
	// handle keep answering with their own configs.
	hC = load(2)
	hA.Retire()
	own("4. charge_h through B after A was retired", hB, 1)
	own("5. charge_h through the new handle C after A was retired", hC, 2)
	// 6. The process ends again and the first call after it is a load (the next reload).
	killSession(t, ex)
	hD := load(0)
	hB.Retire()
	own("6. charge_h through C after a restart, a load and B's retire", hC, 2)
	own("7. charge_h through D (loaded first after the restart)", hD, 0)
	hC.Retire()
	hD.Retire()
	if ex.Live() != 0 {
		t.Fatalf("%d handles still loaded", ex.Live())
	}
	gens, lines := log.check(t)
	if gens < 3 {
		t.Fatalf("%d generations of the session process, want 3", gens)
	}
	t.Logf("PASS %d session lines over %d generations: every *_h and unload line names a handle its own process loaded", lines, gens)
}

// TestExecSessionRestartConcurrent: the same while 12 goroutines charge through the current
// handles and a reloader swaps them (acquire, run, release; load, swap, retire, as the gateway
// does), and the session process is killed 5 times. Every answer is its handle's own config's and
// no call fails. scripts/acceptance.sh runs it with -race.
func TestExecSessionRestartConcurrent(t *testing.T) {
	ex, err := core.Open("exec", appPath(t))
	if err != nil {
		t.Fatal(err)
	}
	var log sessionLog
	ex.SessionHook(log.add)
	cfgs, billing, viaH := sessionConfigs(t)
	var bil any = billing
	type cur struct {
		h *core.Handle
		i int
	}
	var want [3]string
	for i := range cfgs {
		h, err := ex.Load(cfgs[i], bil, nil)
		if err != nil {
			t.Fatal(err)
		}
		if want[i], err = chargeVia(t, h, viaH); err != nil {
			t.Fatal(err)
		}
		h.Retire()
	}
	var mu sync.Mutex
	current := cur{}
	if current.h, err = ex.Load(cfgs[0], bil, nil); err != nil {
		t.Fatal(err)
	}
	var ok, wrong, failed atomic.Int64
	var firstErr atomic.Value
	stop := make(chan struct{})
	var wg sync.WaitGroup
	for g := 0; g < 12; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				select {
				case <-stop:
					return
				default:
				}
				mu.Lock()
				c := current
				held := c.h.Acquire()
				mu.Unlock()
				if !held {
					continue
				}
				got, err := chargeVia(t, c.h, viaH)
				c.h.Release()
				switch {
				case err != nil:
					failed.Add(1)
					firstErr.CompareAndSwap(nil, err.Error())
				case got != want[c.i]:
					wrong.Add(1)
					firstErr.CompareAndSwap(nil, fmt.Sprintf("handle of config %d answered %s", c.i, costOf(got)))
				default:
					ok.Add(1)
				}
			}
		}()
	}
	wg.Add(1)
	go func() { // the reloader
		defer wg.Done()
		r := rand.New(rand.NewSource(1))
		for {
			select {
			case <-stop:
				return
			case <-time.After(30 * time.Millisecond):
			}
			i := r.Intn(3)
			h, err := ex.Load(cfgs[i], bil, nil)
			if err != nil {
				failed.Add(1)
				firstErr.CompareAndSwap(nil, err.Error())
				continue
			}
			mu.Lock()
			old := current
			current = cur{h, i}
			mu.Unlock()
			old.h.Retire()
		}
	}()
	// The killer: 5 times, it kills the process, then waits for its successor to have answered.
	for k := 0; k < 5; k++ {
		time.Sleep(100 * time.Millisecond)
		gen := killSession(t, ex)
		deadline := time.Now().Add(20 * time.Second)
		for {
			_, g := ex.SessionPID()
			if g > gen {
				break
			}
			if time.Now().After(deadline) {
				t.Fatal("no new session process after the kill")
			}
			time.Sleep(5 * time.Millisecond)
		}
		n := ok.Load()
		for ok.Load() < n+20 && time.Now().Before(deadline) {
			time.Sleep(5 * time.Millisecond)
		}
	}
	close(stop)
	wg.Wait()
	mu.Lock()
	current.h.Retire()
	mu.Unlock()
	gens, lines := log.check(t)
	t.Logf("%d answers of their own config, %d of another config, %d failed; %d session lines over %d generations; %d handles loaded, %d unloaded",
		ok.Load(), wrong.Load(), failed.Load(), lines, gens, ex.Loads(), ex.Unloads())
	if wrong.Load() != 0 || failed.Load() != 0 {
		t.Fatalf("first problem: %v", firstErr.Load())
	}
	if gens < 6 {
		t.Fatalf("%d generations of the session process, want 6 (5 kills)", gens)
	}
	if ex.Live() != 0 {
		t.Fatalf("%d handles still loaded", ex.Live())
	}
	if ok.Load() < 100 {
		t.Fatalf("only %d answers", ok.Load())
	}
}

// costOf is the cost and charge of a charge_h answer (the answer itself when it has none).
func costOf(s string) string {
	var a struct {
		Charged *struct {
			Cost   any `json:"cost"`
			Charge any `json:"charge"`
		} `json:"charged"`
	}
	if json.Unmarshal([]byte(s), &a) != nil || a.Charged == nil {
		return s
	}
	b, _ := json.Marshal(a.Charged)
	return string(b)
}
