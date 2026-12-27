//go:build cgo

package core_test

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
)

// The corpus (testdata/corpus.json, written by testdata/gen_corpus.py): inputs for every command,
// malformed and error inputs among them, and whole stream sessions fed line by line.
type corpus struct {
	Calls []struct {
		Cmd   string `json:"cmd"`
		Input string `json:"input"`
	} `json:"calls"`
	Streams [][]string `json:"streams"`
}

// loadCorpus is corpus.json, corpus_commands.json (embeddings, Responses to chat targets, meter
// values) and the calls and stream sessions of corpus_accounting.json (charge with the client's
// request, report lines mid-stream and after each end, members per dialect, stamps), of
// corpus_decode_contradiction.json (decodeStream refuses a stream whose deltas contradict its
// closing event) and of corpus_session_contradiction.json (stream sessions that read back what they
// forwarded). testdata/gen_<name>.py writes <name>.json.
func loadCorpus(t testing.TB) corpus {
	c := readCorpus(t, "testdata/corpus.json")
	n := readCorpus(t, "testdata/corpus_commands.json")
	c.Calls = append(c.Calls, n.Calls...)
	c.Streams = append(c.Streams, n.Streams...)
	for _, f := range []string{"testdata/corpus_accounting.json", "testdata/corpus_decode_contradiction.json", "testdata/corpus_session_contradiction.json"} {
		d := readCases(t, f)
		for _, call := range d.Calls {
			c.Calls = append(c.Calls, struct {
				Cmd   string `json:"cmd"`
				Input string `json:"input"`
			}{call.Cmd, call.Input})
		}
		for _, s := range d.Streams {
			c.Streams = append(c.Streams, s.Lines)
		}
	}
	return c
}

func readCorpus(t testing.TB, path string) corpus {
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var c corpus
	if err := json.Unmarshal(b, &c); err != nil {
		t.Fatal(err)
	}
	return c
}

func appPath(t testing.TB) string {
	p := os.Getenv("PROVANT_CORE_BIN")
	if p == "" {
		p, _ = filepath.Abs("../../core/app")
	}
	if _, err := os.Stat(p); err != nil {
		t.Skipf("core binary %s not built (scripts/build-core.sh)", p)
	}
	return p
}

func backends(t testing.TB) (*core.Core, *core.Core) {
	ex, err := core.Open("exec", appPath(t))
	if err != nil {
		t.Fatal(err)
	}
	lib, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	return ex, lib
}

// answer is everything a caller can observe of one call: stdout, or the error (stderr, status).
func answer(c *core.Core, cmd, in string) string {
	out, err := c.Call(cmd, []byte(in))
	if err != nil {
		return "ERR " + err.Error()
	}
	return "OUT " + out
}

func session(c *core.Core, lines []string) []string {
	s, err := c.StartStream()
	if err != nil {
		return []string{"ERR " + err.Error()}
	}
	defer s.Close()
	var outs []string
	for _, l := range lines {
		out, err := s.StepRaw([]byte(l))
		if err != nil {
			outs = append(outs, "ERR "+err.Error())
			break
		}
		outs = append(outs, "OUT "+out)
	}
	return outs
}

func TestCorpusExecEqualsLib(t *testing.T) {
	ex, lib := backends(t)
	c := loadCorpus(t)
	seen := map[string]bool{}
	for i, call := range c.Calls {
		a, b := answer(ex, call.Cmd, call.Input), answer(lib, call.Cmd, call.Input)
		if a != b {
			t.Errorf("command %s (corpus call %d): exec and lib differ\nexec: %q\nlib:  %q", call.Cmd, i, a, b)
		}
		seen[call.Cmd] = true
	}
	for _, cmd := range []string{"chat", "reply", "chat_routed", "reply_routed", "route", "usage", "explain", "admit",
		"charge", "convert", "window_of", "ledger_step", "usage_view", "embeddings_routed", "route_embeddings",
		"admit_embeddings", "responses_read", "responses_reply", "dialect_of", "meter_value"} {
		if !seen[cmd] {
			t.Errorf("corpus has no %s call", cmd)
		}
	}
	responses := 0
	for i, lines := range c.Streams {
		a, b := session(ex, lines), session(lib, lines)
		if fmt.Sprint(a) != fmt.Sprint(b) {
			t.Errorf("command stream (corpus session %d): exec and lib differ\nexec: %q\nlib:  %q", i, a, b)
		}
		if len(lines) > 0 && strings.Contains(lines[0], `"client": "responses"`) && strings.Contains(fmt.Sprint(a), "response.completed") {
			responses++
		}
	}
	if responses == 0 {
		t.Error("no stream session with \"client\": \"responses\" reached response.completed")
	}
	// load, every *_h, unload and a *_h on the unloaded handle, as one sequence per corpus case
	// (handle ids written as H: each registry numbers its own).
	hs := handleCases(t, c)
	hcmds := map[string]bool{}
	for i, hc := range hs {
		_, _, a := throughHandle(ex, hc)
		_, _, b := throughHandle(lib, hc)
		if fmt.Sprint(a) != fmt.Sprint(b) {
			t.Errorf("handle case %d (%s_h): exec and lib differ\nexec: %q\nlib:  %q", i, hc.cmd, a, b)
		}
		hcmds["load"], hcmds["unload"] = true, true
		if len(a) > 1 {
			hcmds[hc.cmd+"_h"] = true
		}
	}
	for _, cmd := range handleCmds {
		if !hcmds[cmd+"_h"] {
			t.Errorf("no %s_h call compared", cmd)
		}
	}
	// Errors of the registry itself: unknown handles, usage errors, not JSON, a config refused.
	regCalls := [][2]string{{"admit_h", `{"handle":999999}`}, {"unload", `{"handle":999999}`}, {"unload", `{}`},
		{"route_h", `{}`}, {"charge_h", `not json`}, {"load", `{}`}, {"load", `{"config":{"version":1}}`},
		{"load", `{"config":{}, "billing": 5}`}, {"load", ``}, {"explain_h", `[1]`}}
	for _, rc := range regCalls {
		if a, b := answer(ex, rc[0], rc[1]), answer(lib, rc[0], rc[1]); a != b {
			t.Errorf("%s %s: exec and lib differ\nexec: %q\nlib:  %q", rc[0], rc[1], a, b)
		}
	}
	// A handle without billing: the billing commands answer no_billing.
	var cfg struct {
		Config json.RawMessage `json:"config"`
	}
	for _, call := range c.Calls {
		if call.Cmd == "chat_routed" && json.Unmarshal([]byte(call.Input), &cfg) == nil && cfg.Config != nil {
			break
		}
	}
	for _, k := range []*core.Core{ex, lib} {
		h, err := k.Load(cfg.Config, nil, nil)
		if err != nil {
			t.Fatal(err)
		}
		for _, cmd := range []string{"admit_h", "charge_h", "ledger_step_h", "usage_view_h"} {
			out, err := h.Run(cmd, map[string]any{"user": map[string]any{"id": "bob"}, "route_query": map[string]any{
				"secret": "s", "key": "k", "request": map[string]any{"model": "default", "messages": []any{}}, "now": 0, "random": 0},
				"route": "default", "deployment": "mockanth/claude-big", "response": map[string]any{}, "request_id": "x",
				"time": 0, "event": map[string]any{"refused": map[string]any{}}, "now": 0})
			if err == nil && out != `{"no_billing":null}` {
				t.Errorf("%s %s without billing: %s", k.Mode(), cmd, out)
			}
		}
		h.Retire()
	}
	// report: every grouping, periods, malformed rows.
	reps := reportCalls(t, lib)
	for i, r := range reps {
		if a, b := answer(ex, "report", r), answer(lib, "report", r); a != b {
			t.Errorf("report call %d: exec and lib differ\nexec: %q\nlib:  %q", i, a, b)
		}
	}
	// report_merge: report answers merged (groups split across chunks, every grouping), the empty
	// list, single-item lists, merges of merges, malformed parts.
	merges, _ := mergeCalls(t, lib)
	for i, r := range merges {
		if a, b := answer(ex, "report_merge", r), answer(lib, "report_merge", r); a != b {
			t.Errorf("report_merge call %d: exec and lib differ\nexec: %q\nlib:  %q", i, a, b)
		}
	}
	names := []string{}
	for _, cmd := range handleCmds {
		names = append(names, cmd+"_h")
	}
	t.Logf("%d calls and %d stream sessions: exec == lib byte for byte", len(c.Calls), len(c.Streams))
	t.Logf("%d handle sequences (load, %s, unload, after unload), %d registry error calls, %d report calls and %d report_merge calls: exec == lib byte for byte",
		len(hs), strings.Join(names, ", "), len(regCalls), len(reps), len(merges))
}

// Many goroutines call the lib core at once; every answer equals the sequential one.
func TestLibConcurrent(t *testing.T) {
	_, lib := backends(t)
	c := loadCorpus(t)
	want := make([]string, len(c.Calls))
	for i, call := range c.Calls {
		want[i] = answer(lib, call.Cmd, call.Input)
	}
	wantS := make([]string, len(c.Streams))
	for i, lines := range c.Streams {
		wantS[i] = fmt.Sprint(session(lib, lines))
	}
	// Handles loaded, used and unloaded by other goroutines at the same time, as reloads do.
	hs := handleCases(t, c)
	wantH := make([]string, len(hs))
	for i, hc := range hs {
		_, wantH[i], _ = throughHandle(lib, hc)
	}
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for k := 0; k < 4; k++ {
				for i := range hs {
					j := (i + g) % len(hs)
					if _, got, _ := throughHandle(lib, hs[j]); got != wantH[j] {
						t.Errorf("goroutine %d handle case %d (%s_h) differs", g, j, hs[j].cmd)
					}
				}
			}
		}(g)
	}
	for g := 0; g < 32; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for k := 0; k < 3; k++ {
				for i := range c.Calls {
					j := (i + g) % len(c.Calls)
					if got := answer(lib, c.Calls[j].Cmd, c.Calls[j].Input); got != want[j] {
						t.Errorf("goroutine %d call %d (%s) differs", g, j, c.Calls[j].Cmd)
					}
				}
				j := g % len(c.Streams)
				if got := fmt.Sprint(session(lib, c.Streams[j])); got != wantS[j] {
					t.Errorf("goroutine %d stream %d differs", g, j)
				}
			}
		}(g)
	}
	wg.Wait()
	if n := core.Inits.Load(); n != 1 {
		t.Fatalf("Lean runtime initialized %d times", n)
	}
}

func TestUnknownMode(t *testing.T) {
	if _, err := core.Open("fast", ""); err == nil {
		t.Fatal("PROVANT_CORE=fast must be refused")
	}
	if _, err := core.Open("exec", "/nonexistent/app"); err == nil {
		t.Fatal("a missing exec binary must be refused")
	}
}

func corpusCall(b *testing.B, cmd string) string {
	for _, c := range loadCorpus(b).Calls {
		if c.Cmd == cmd {
			return c.Input
		}
	}
	b.Fatalf("no %s in the corpus", cmd)
	return ""
}

func benchCall(b *testing.B, mode, cmd string) {
	ex, lib := backends(b)
	c := lib
	if mode == "exec" {
		c = ex
	}
	in := []byte(corpusCall(b, cmd))
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := c.Call(cmd, in); err != nil {
			b.Fatal(err)
		}
	}
}

// benchFeed measures one stream feed: a session is opened and its first line fed outside the
// timer; each iteration feeds one SSE chunk.
func benchFeed(b *testing.B, mode string) {
	ex, lib := backends(b)
	c := lib
	if mode == "exec" {
		c = ex
	}
	lines := loadCorpus(b).Streams[1] // the 17-byte chunked session
	chunk := []byte(lines[2])
	open := func() *core.Stream {
		s, err := c.StartStream()
		if err != nil {
			b.Fatal(err)
		}
		if _, err := s.StepRaw([]byte(lines[0])); err != nil {
			b.Fatal(err)
		}
		return s
	}
	s := open()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if i%200 == 199 { // keep the session's state small: a fresh one every 200 feeds
			b.StopTimer()
			s.Close()
			s = open()
			b.StartTimer()
		}
		if _, err := s.StepRaw(chunk); err != nil {
			b.Fatal(err)
		}
	}
	b.StopTimer()
	s.Close()
}

// benchHandle is benchCall through a handle: the same corpus input, its config and billing loaded
// once outside the timer, each iteration the *_h command.
func benchHandle(b *testing.B, cmd string) {
	_, lib := backends(b)
	plain := corpusCall(b, cmd)
	var hc *hcase
	for _, c := range handleCases(b, loadCorpus(b)) {
		if c.cmd == cmd && c.plain == plain {
			c := c
			hc = &c
			break
		}
	}
	if hc == nil {
		b.Fatalf("no handle case for %s", cmd)
	}
	lb, _ := json.Marshal(hc.load)
	out, err := lib.Call("load", lb)
	if err != nil {
		b.Fatal(err)
	}
	var l struct {
		Loaded struct {
			Handle int64 `json:"handle"`
		} `json:"loaded"`
	}
	if err := json.Unmarshal([]byte(out), &l); err != nil {
		b.Fatalf("load: %s", out)
	}
	in := map[string]any{"handle": l.Loaded.Handle}
	for k, v := range hc.viaH {
		in[k] = v
	}
	ib, _ := json.Marshal(in)
	want, _ := lib.Call(cmd, []byte(plain))
	if got, _ := lib.Call(cmd+"_h", ib); got != want {
		b.Fatalf("%s_h answers %q, %s %q", cmd, got, cmd, want)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := lib.Call(cmd+"_h", ib); err != nil {
			b.Fatal(err)
		}
	}
	b.StopTimer()
	lib.Call("unload", []byte(fmt.Sprintf(`{"handle":%d}`, l.Loaded.Handle)))
}

// benchFeedHandle is benchFeed with the session opened through a handle.
func benchFeedHandle(b *testing.B) {
	_, lib := backends(b)
	lines := loadCorpus(b).Streams[1]
	var first map[string]json.RawMessage
	if err := json.Unmarshal([]byte(lines[0]), &first); err != nil || first["config"] == nil {
		b.Fatal("stream 1 is not routed")
	}
	h, err := lib.Load(first["config"], nil, nil)
	if err != nil {
		b.Fatal(err)
	}
	defer h.Retire()
	chunk := []byte(lines[2])
	open := func() *core.Stream {
		f := map[string]any{}
		for k, v := range first {
			if k != "config" {
				f[k] = v
			}
		}
		s, _, err := h.StartStream(f)
		if err != nil {
			b.Fatal(err)
		}
		return s
	}
	s := open()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if i%200 == 199 {
			b.StopTimer()
			s.Close()
			s = open()
			b.StartTimer()
		}
		if _, err := s.StepRaw(chunk); err != nil {
			b.Fatal(err)
		}
	}
	b.StopTimer()
	s.Close()
}

func BenchmarkAdmitExec(b *testing.B)           { benchCall(b, "exec", "admit") }
func BenchmarkAdmitLib(b *testing.B)            { benchCall(b, "lib", "admit") }
func BenchmarkAdmitLibHandle(b *testing.B)      { benchHandle(b, "admit") }
func BenchmarkChargeExec(b *testing.B)          { benchCall(b, "exec", "charge") }
func BenchmarkChargeLib(b *testing.B)           { benchCall(b, "lib", "charge") }
func BenchmarkChargeLibHandle(b *testing.B)     { benchHandle(b, "charge") }
func BenchmarkLedgerStepExec(b *testing.B)      { benchCall(b, "exec", "ledger_step") }
func BenchmarkLedgerStepLib(b *testing.B)       { benchCall(b, "lib", "ledger_step") }
func BenchmarkLedgerStepLibHandle(b *testing.B) { benchHandle(b, "ledger_step") }
func BenchmarkUsageViewExec(b *testing.B)       { benchCall(b, "exec", "usage_view") }
func BenchmarkUsageViewLib(b *testing.B)        { benchCall(b, "lib", "usage_view") }
func BenchmarkUsageViewLibHandle(b *testing.B)  { benchHandle(b, "usage_view") }
func BenchmarkStreamFeedExec(b *testing.B)      { benchFeed(b, "exec") }
func BenchmarkStreamFeedLib(b *testing.B)       { benchFeed(b, "lib") }
func BenchmarkStreamFeedLibHandle(b *testing.B) { benchFeedHandle(b) }

func BenchmarkWindowOfExec(b *testing.B)   { benchCall(b, "exec", "window_of") }
func BenchmarkWindowOfLib(b *testing.B)    { benchCall(b, "lib", "window_of") }
func BenchmarkRouteLib(b *testing.B)       { benchCall(b, "lib", "route") }
func BenchmarkRouteLibHandle(b *testing.B) { benchHandle(b, "route") }
