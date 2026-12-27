//go:build cgo

package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
)

// TestRSSFlat is the leak test: N calls each of admit_h, charge_h (of a response, of a stream's
// text, and with the client's request and a session's report) and ledger_step_h and N stream
// sessions (opened, fed with a report line mid-stream and one at the end, closed) through the
// library, from many goroutines as the gateway makes them. The first half of the calls is a warm-up
// and not judged (RSS climbs to a plateau over about the first 200,000 of each); after it RSS is
// sampled 6 times and the test fails when its least-squares slope exceeds 8 MiB per 100,000 calls
// of each kind. It is slow (about 70 s): it runs when PROVANT_RSS_TEST is set (N from it when it is
// a number, else 400000).
func TestRSSFlat(t *testing.T) {
	v := os.Getenv("PROVANT_RSS_TEST")
	if v == "" {
		t.Skip("set PROVANT_RSS_TEST=1 (or a call count) to run the RSS test")
	}
	n := 400000
	if k, err := strconv.Atoi(v); err == nil && k > 1 {
		n = k
	}
	_, lib := backends(t)
	cases := handleCases(t, loadCorpus(t))
	inputs := map[string][]byte{}
	for _, cmd := range []string{"admit", "charge", "ledger_step"} {
		var hc *hcase
		for _, c := range cases {
			if c.cmd == cmd {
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
		defer lib.Call("unload", []byte(fmt.Sprintf(`{"handle":%d}`, l.Loaded.Handle)))
		in := map[string]any{"handle": l.Loaded.Handle}
		for k, v := range hc.viaH {
			in[k] = v
		}
		ib, _ := json.Marshal(in)
		if got, err := lib.Call(cmd+"_h", ib); err != nil || bytes.Contains([]byte(got), []byte("unknown_handle")) {
			t.Fatalf("%s_h: %q %v", cmd, got, err)
		}
		inputs[cmd+"_h"] = ib
	}
	// A streamed answer's charge ("stream": the SSE text). Its whole text goes through Spec.chars,
	// so a leak there costs the text's size per charge.
	var cs struct {
		Load   json.RawMessage `json:"load"`
		Charge map[string]any  `json:"charge"`
	}
	if b, err := os.ReadFile("testdata/charge_stream.json"); err != nil || json.Unmarshal(b, &cs) != nil {
		t.Fatalf("testdata/charge_stream.json: %v", err)
	}
	out, err := lib.Call("load", cs.Load)
	if err != nil {
		t.Fatal(err)
	}
	var sl struct {
		Loaded struct {
			Handle int64 `json:"handle"`
		} `json:"loaded"`
	}
	if err := json.Unmarshal([]byte(out), &sl); err != nil || sl.Loaded.Handle == 0 {
		t.Fatalf("load: %s", out)
	}
	defer lib.Call("unload", []byte(fmt.Sprintf(`{"handle":%d}`, sl.Loaded.Handle)))
	cs.Charge["handle"] = sl.Loaded.Handle
	ib, _ := json.Marshal(cs.Charge)
	if got, err := lib.Call("charge_h", ib); err != nil || !bytes.Contains([]byte(got), []byte(`"charged"`)) {
		t.Fatalf("charge_h (stream): %q %v", got, err)
	}
	inputs["charge_h stream"] = ib
	// A stream's charge as the gateway makes it: the client's request and the session's report
	// (charge_h with "request" and "report"), here a report of a cut stream with its output side
	// estimated.
	rc := map[string]any{}
	for k, v := range cs.Charge {
		if k != "stream" {
			rc[k] = v
		}
	}
	rc["request"] = map[string]any{"model": "default", "stream": true, "max_tokens": 64,
		"messages": []any{map[string]any{"role": "user", "content": "say hello to the world"}}}
	rc["report"] = map[string]any{"usage": map[string]any{"input": map[string]any{"input": 11, "cache_read": 0, "cache_write": 0},
		"output": nil}, "images": 0, "tool_calls": []any{}, "forwarded": 160, "phase": "interrupted"}
	rb, _ := json.Marshal(rc)
	if got, err := lib.Call("charge_h", rb); err != nil || !bytes.Contains([]byte(got), []byte(`"estimated_parts":["output"]`)) {
		t.Fatalf("charge_h (request and report): %q %v", got, err)
	}
	inputs["charge_h report"] = rb
	lines := loadCorpus(t).Streams[1]
	var first map[string]json.RawMessage
	if err := json.Unmarshal([]byte(lines[0]), &first); err != nil || first["config"] == nil {
		t.Fatal("stream 1 is not routed")
	}
	h, err := lib.Load(first["config"], nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer h.Retire()
	f := map[string]any{}
	for k, v := range first {
		if k != "config" {
			f[k] = v
		}
	}
	session := func() {
		fc := make(map[string]any, len(f)+1)
		for k, v := range f {
			fc[k] = v
		}
		s, _, err := h.StartStream(fc)
		if err != nil {
			t.Error(err)
			return
		}
		for i, l := range lines[1:] {
			if i == 1 {
				// a report mid-stream: the session goes on after it
				if _, err := s.Report(); err != nil {
					t.Error(err)
				}
			}
			if _, err := s.StepRaw([]byte(l)); err != nil {
				break
			}
		}
		if _, err := s.Report(); err != nil { // the report at the end, as the gateway asks it
			t.Error(err)
		}
		s.Close()
	}
	work := func(count int) {
		g := 4 * runtime.GOMAXPROCS(0)
		var wg sync.WaitGroup
		for w := 0; w < g; w++ {
			wg.Add(1)
			go func(w int) {
				defer wg.Done()
				for i := w; i < count; i += g {
					for _, cmd := range []string{"admit_h", "charge_h", "charge_h stream", "charge_h report", "ledger_step_h"} {
						if _, err := lib.Call(strings.Fields(cmd)[0], inputs[cmd]); err != nil {
							t.Error(err)
							return
						}
					}
					session()
				}
			}(w)
		}
		wg.Wait()
	}
	// Warm-up: the first half of the calls is not judged. Every OS thread that calls into the
	// core gets its own Lean heap and malloc arena on its first call, and the Go runtime adds
	// threads for cgo calls as the load reaches them: RSS climbs to a plateau. After it, RSS is
	// sampled at 6 points and the least-squares slope must stay under rssSlopeMax MiB per 100,000
	// calls of each kind (a leak of a stream's text per charge is far above it).
	const rssSlopeMax = 8.0
	warm := n / 2
	start := time.Now()
	work(warm)
	runtime.GC()
	base := rssMiB(t)
	t.Logf("after the warm-up (%d of each, not judged): RSS %.1f MiB", warm, base)
	steps := 6
	xs, ys := []float64{float64(warm)}, []float64{base}
	var last float64
	for s := 1; s <= steps; s++ {
		work((n - warm) / steps)
		runtime.GC()
		last = rssMiB(t)
		done := warm + s*(n-warm)/steps
		xs, ys = append(xs, float64(done)), append(ys, last)
		t.Logf("after %d of each: RSS %.1f MiB (%+.1f)", done, last, last-base)
	}
	slope := slopeOf(xs, ys) * 100000
	t.Logf("%d calls each of admit_h, charge_h (response, stream, request and report), ledger_step_h and %d stream sessions (2 report lines each) in %s", n, n, time.Since(start).Round(time.Second))
	t.Logf("RSS slope after the warm-up: %+.2f MiB per 100,000 calls of each (limit %.0f); %+.1f MiB from the warm-up to the end", slope, rssSlopeMax, last-base)
	if slope > rssSlopeMax {
		t.Fatalf("RSS grows %.2f MiB per 100,000 calls of each after the warm-up (limit %.0f)", slope, rssSlopeMax)
	}
}

// slopeOf is the least-squares slope of ys over xs.
func slopeOf(xs, ys []float64) float64 {
	var mx, my float64
	for i := range xs {
		mx, my = mx+xs[i], my+ys[i]
	}
	mx, my = mx/float64(len(xs)), my/float64(len(ys))
	var num, den float64
	for i := range xs {
		num += (xs[i] - mx) * (ys[i] - my)
		den += (xs[i] - mx) * (xs[i] - mx)
	}
	if den == 0 {
		return 0
	}
	return num / den
}

func rssMiB(t *testing.T) float64 {
	b, err := os.ReadFile("/proc/self/status")
	if err != nil {
		t.Skip("no /proc/self/status")
	}
	for _, l := range bytes.Split(b, []byte("\n")) {
		if bytes.HasPrefix(l, []byte("VmRSS:")) {
			var kb float64
			fmt.Sscanf(string(bytes.TrimPrefix(l, []byte("VmRSS:"))), "%f", &kb)
			return kb / 1024
		}
	}
	t.Skip("no VmRSS")
	return 0
}
