//go:build cgo

package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/envint"
)

// Stack safety: every core command, called through the library on a slot (the stack a gateway
// request's core call runs on, on the request's own thread: PROVANT_CORE_STACK_MB of stack), with
// one array of its input grown to 100,000 elements (PROVANT_STACK_N overrides), must answer
// without crashing the process. Each case runs in a child process of the test binary, so a crash
// (a Lean "Stack overflow detected", a SIGSEGV at a guard page) is that case's FAIL and not the
// end of the test.
//
// The cases: every array (and every array inside the first element of an array) of the corpus's
// inputs, per command; the config and billing sections' arrays only on `load` (the gateway reads
// them only there) and on `route` and `admit` (the plain commands that carry them); the *_h
// commands' own arrays through a loaded handle; report rows (100,000 distinct users), report_merge
// parts; the first line of a stream session (its request's messages); and the billing section's
// named maps (users, keys) grown to 100,000 members on `load`. An empty array of the corpus is
// filled with an element of the same name found elsewhere in the corpus (or a well-formed one).
// It takes minutes: it runs when PROVANT_STACK_TEST is set (acceptance.sh sets it).

// stackCase is one command with one array (or object) of its input grown.
type stackCase struct {
	cmd    string   // the command called (stream: the first line of a stream session)
	path   []string // the grown member: keys, "[]" for the first element of an array
	object bool     // the member is an object: grown to N members
	seed   string   // the input
	load   string   // *_h: the load input (the call gets "handle" added)
	// The deep shapes (deep_shapes_test.go): the input is built whole, shape names it, size is its size.
	shape string
	size  int
	build func() ([]byte, error)
}

func (c stackCase) field() string {
	if c.shape != "" {
		return c.shape
	}
	s := strings.Join(c.path, ".")
	s = strings.ReplaceAll(s, ".[]", "[]")
	if c.object {
		return s + " (members)"
	}
	return s + "[]"
}

func stackN() int { return envint.Get("PROVANT_STACK_N", 100_000, 1) }

func decodeAny(s string) (any, bool) {
	d := json.NewDecoder(strings.NewReader(s))
	d.UseNumber()
	var v any
	if d.Decode(&v) != nil {
		return nil, false
	}
	return v, true
}

// arrays lists the paths of the arrays of v (into the first element of each array too).
func arrays(v any, path []string, out *[][]string) {
	switch x := v.(type) {
	case map[string]any:
		ks := make([]string, 0, len(x))
		for k := range x {
			ks = append(ks, k)
		}
		sort.Strings(ks)
		for _, k := range ks {
			arrays(x[k], append(append([]string{}, path...), k), out)
		}
	case []any:
		*out = append(*out, path)
		if len(x) > 0 {
			arrays(x[0], append(append([]string{}, path...), "[]"), out)
		}
	}
}

// The input is changed only along the grown member's path, and every member keeps its place:
// the core reads some sections in order (a re-marshalled map, keys sorted, is not the same input).
type member struct {
	k string
	v json.RawMessage
}

func members(raw json.RawMessage) ([]member, bool) {
	d := json.NewDecoder(bytes.NewReader(raw))
	if t, err := d.Token(); err != nil || t != json.Delim('{') {
		return nil, false
	}
	var ms []member
	for d.More() {
		t, err := d.Token()
		if err != nil {
			return nil, false
		}
		var v json.RawMessage
		if d.Decode(&v) != nil {
			return nil, false
		}
		ms = append(ms, member{t.(string), v})
	}
	return ms, true
}

func items(raw json.RawMessage) ([]json.RawMessage, bool) {
	var is []json.RawMessage
	if json.Unmarshal(raw, &is) != nil || is == nil {
		return nil, false
	}
	return is, true
}

func objectOf(ms []member) json.RawMessage {
	var b bytes.Buffer
	b.WriteByte('{')
	for i, m := range ms {
		if i > 0 {
			b.WriteByte(',')
		}
		k, _ := json.Marshal(m.k)
		b.Write(k)
		b.WriteByte(':')
		b.Write(m.v)
	}
	b.WriteByte('}')
	return b.Bytes()
}

func arrayOf(is []json.RawMessage) json.RawMessage {
	var b bytes.Buffer
	b.WriteByte('[')
	for i, x := range is {
		if i > 0 {
			b.WriteByte(',')
		}
		b.Write(x)
	}
	b.WriteByte(']')
	return b.Bytes()
}

func setMember(raw json.RawMessage, k string, v json.RawMessage) json.RawMessage {
	ms, _ := members(raw)
	for i := range ms {
		if ms[i].k == k {
			ms[i].v = v
			return objectOf(ms)
		}
	}
	return objectOf(append(ms, member{k, v}))
}

// examples: for every member name, the first element of a non-empty array of that name.
func examples(raw json.RawMessage, ex map[string]json.RawMessage) {
	if ms, ok := members(raw); ok {
		for _, m := range ms {
			if is, ok := items(m.v); ok && len(is) > 0 {
				if _, seen := ex[m.k]; !seen {
					ex[m.k] = is[0]
				}
			}
			examples(m.v, ex)
		}
	} else if is, ok := items(raw); ok {
		for _, i := range is {
			examples(i, ex)
		}
	}
}

// Well-formed elements for arrays the corpus only has empty.
var stackFill = map[string]string{
	"balances":   `{"owner":{"scope":"user","id":"bob"},"amount":{"num":5,"den":1}}`,
	"ops":        `{"op_id":"op-1","owner":{"scope":"user","id":"bob"},"amount":{"num":5,"den":1}}`,
	"tool_calls": `{"tool":"web_search","calls":1}`,
	"attempts":   `{"deployment":"mockanth/claude-big","class":"overloaded","message":"x"}`,
	"health":     `{"deployment":"mockanth/claude-big","failures":[1],"requests":1,"tokens":1}`,
}

// growAt grows the member at path (below raw, named key) to n elements or members.
func growAt(raw json.RawMessage, path []string, key string, c stackCase, n int, ex map[string]json.RawMessage) (json.RawMessage, error) {
	if len(path) > 0 {
		if path[0] == "[]" {
			is, ok := items(raw)
			if !ok || len(is) == 0 {
				return nil, fmt.Errorf("no first element at %s", key)
			}
			g, err := growAt(is[0], path[1:], key, c, n, ex)
			if err != nil {
				return nil, err
			}
			is[0] = g
			return arrayOf(is), nil
		}
		ms, ok := members(raw)
		if !ok {
			return nil, fmt.Errorf("not an object at %s", path[0])
		}
		for i := range ms {
			if ms[i].k == path[0] {
				g, err := growAt(ms[i].v, path[1:], path[0], c, n, ex)
				if err != nil {
					return nil, err
				}
				ms[i].v = g
				return objectOf(ms), nil
			}
		}
		return nil, fmt.Errorf("no member %s", path[0])
	}
	if c.object {
		ms, ok := members(raw)
		if !ok || len(ms) == 0 {
			return nil, fmt.Errorf("no members at %s", key)
		}
		for i := 0; len(ms) < n; i++ {
			ms = append(ms, member{fmt.Sprintf("%s-%d", key, i), ms[0].v})
		}
		return objectOf(ms), nil
	}
	is, ok := items(raw)
	if !ok {
		return nil, fmt.Errorf("not an array at %s", key)
	}
	if len(is) == 0 {
		e, ok := ex[key]
		if !ok {
			f, ok2 := stackFill[key]
			if !ok2 {
				return nil, fmt.Errorf("no element for the empty array %q", key)
			}
			e = json.RawMessage(f)
		}
		is = []json.RawMessage{e}
	}
	g := make([]json.RawMessage, n)
	for i := range g {
		g[i] = is[i%len(is)]
		if i >= len(is) {
			g[i] = distinct(g[i], i)
		}
		if c.cmd == "report" && key == "rows" {
			// Every row its own request and user: n groups by user.
			ms, _ := members(g[i])
			for j := range ms {
				if ms[j].k == "record" {
					r := setMember(ms[j].v, "request_id", json.RawMessage(fmt.Sprintf(`"stack-%d"`, i)))
					ms[j].v = setMember(r, "user", json.RawMessage(fmt.Sprintf(`"u%06d"`, i)))
				}
			}
			g[i] = objectOf(ms)
		}
	}
	return arrayOf(g), nil
}

// distinct makes a copy of an element its own: an object's name, id, request_id or op_id (a
// string) gets the suffix -i, as a large real input's elements have their own names (a list of
// one name repeated is a different input: the config check answers it as duplicates).
func distinct(e json.RawMessage, i int) json.RawMessage {
	ms, ok := members(e)
	if !ok {
		return e
	}
	for j := range ms {
		switch ms[j].k {
		case "name", "id", "request_id", "op_id":
			var v string
			if json.Unmarshal(ms[j].v, &v) == nil {
				b, _ := json.Marshal(fmt.Sprintf("%s-%d", v, i))
				ms[j].v = b
			}
		}
	}
	return objectOf(ms)
}

// grow returns the seed with the member at path grown to n elements (members).
func grow(c stackCase, n int, ex map[string]json.RawMessage) ([]byte, error) {
	if c.build != nil {
		return c.build()
	}
	return growAt(json.RawMessage(c.seed), c.path, "", c, n, ex)
}

// stackCases: one per command and member, the first seed that has it.
func stackCases(t testing.TB, lib *core.Core) []stackCase {
	c := loadCorpus(t)
	var out []stackCase
	seen := map[string]bool{}
	var weak []stackCase   // seeds the core refuses as they are: used only for a member no good seed has
	at := map[string]int{} // case key -> index in out
	add := func(sc stackCase) {
		k := sc.cmd + " " + sc.field()
		if i, ok := at[k]; ok {
			// A seed whose array is empty is replaced by one where it has elements.
			if emptyAt(out[i]) && !emptyAt(sc) && goodSeed(lib, sc) {
				out[i] = sc
			}
			return
		}
		if seen[k] {
			return
		}
		if !goodSeed(lib, sc) {
			weak = append(weak, sc)
			return
		}
		seen[k] = true
		at[k] = len(out)
		out = append(out, sc)
	}
	section := func(p []string) bool {
		for _, k := range p {
			if k == "config" || k == "billing" {
				return true
			}
		}
		return false
	}
	plain := func(cmd, in string) {
		v, ok := decodeAny(in)
		if !ok {
			return
		}
		if _, isObj := v.(map[string]any); !isObj {
			return
		}
		var ps [][]string
		arrays(v, nil, &ps)
		for _, p := range ps {
			if section(p) && cmd != "route" && cmd != "admit" {
				continue
			}
			add(stackCase{cmd: cmd, path: p, seed: in})
		}
	}
	for _, call := range c.Calls {
		plain(call.Cmd, call.Input)
	}
	reps := reportCalls(t, lib)
	plain("report", reps[0])
	merges, _ := mergeCalls(t, lib)
	for _, m := range merges {
		if strings.Contains(m, `"groups"`) {
			plain("report_merge", m)
			break
		}
	}
	for _, hc := range handleCases(t, c) {
		lb, _ := json.Marshal(hc.load)
		load := string(lb)
		v, _ := decodeAny(load)
		var ps [][]string
		arrays(v, nil, &ps)
		for _, p := range ps {
			add(stackCase{cmd: "load", path: p, seed: load})
		}
		if b, ok := v.(map[string]any)["billing"].(map[string]any); ok {
			for _, m := range []string{"users", "keys"} {
				if _, ok := b[m].(map[string]any); ok {
					add(stackCase{cmd: "load", path: []string{"billing", m}, object: true, seed: load})
				}
			}
		}
		ib, _ := json.Marshal(hc.viaH)
		hv, _ := decodeAny(string(ib))
		var hps [][]string
		arrays(hv, nil, &hps)
		for _, p := range hps {
			add(stackCase{cmd: hc.cmd + "_h", path: p, seed: string(ib), load: load})
		}
	}
	for _, lines := range c.Streams {
		if len(lines) > 0 && strings.Contains(lines[0], `"messages"`) {
			v, _ := decodeAny(lines[0])
			var ps [][]string
			arrays(v, nil, &ps)
			for _, p := range ps {
				if !section(p) {
					add(stackCase{cmd: "stream", path: p, seed: lines[0]})
				}
			}
		}
	}
	for _, sc := range weak {
		if k := sc.cmd + " " + sc.field(); !seen[k] {
			seen[k] = true
			out = append(out, sc)
		}
	}
	out = append(out, deepShapes(t)...) // the deep shapes, built whole
	return out
}

// emptyAt: the member the case grows is an empty array in its seed.
func emptyAt(sc stackCase) bool {
	raw := json.RawMessage(sc.seed)
	for _, k := range sc.path {
		if k == "[]" {
			is, ok := items(raw)
			if !ok || len(is) == 0 {
				return true
			}
			raw = is[0]
			continue
		}
		ms, _ := members(raw)
		found := false
		for _, m := range ms {
			if m.k == k {
				raw, found = m.v, true
				break
			}
		}
		if !found {
			return true
		}
	}
	is, ok := items(raw)
	return ok && len(is) == 0
}

// goodSeed: the seed as it is gets an answer that is not an error or a usage error.
func goodSeed(lib *core.Core, sc stackCase) bool {
	var out string
	var err error
	switch {
	case sc.cmd == "stream":
		s, e := lib.StartStream()
		if e != nil {
			return false
		}
		out, err = s.StepRaw([]byte(sc.seed))
		s.Close()
	case sc.load != "":
		out, err = handleCall(lib, sc.cmd, sc.load, []byte(sc.seed))
	default:
		out, err = lib.Call(sc.cmd, []byte(sc.seed))
	}
	return err == nil && !strings.Contains(out, "usage_error") && !strings.Contains(out, "unknown_handle")
}

// handleCall loads, then calls cmd through the handle with in (an object without "handle"), and
// unloads.
func handleCall(lib *core.Core, cmd, load string, in []byte) (string, error) {
	la, err := lib.Call("load", []byte(load))
	if err != nil {
		return "", err
	}
	var l struct {
		Loaded *struct {
			Handle int64 `json:"handle"`
		} `json:"loaded"`
	}
	if json.Unmarshal([]byte(la), &l) != nil || l.Loaded == nil {
		return "", fmt.Errorf("load answered %s", la)
	}
	defer lib.Call("unload", []byte(fmt.Sprintf(`{"handle":%d}`, l.Loaded.Handle)))
	hin := append([]byte(fmt.Sprintf(`{"handle":%d,`, l.Loaded.Handle)), bytes.TrimPrefix(in, []byte("{"))...)
	return lib.Call(cmd, hin)
}

func corpusExamples(t testing.TB) map[string]json.RawMessage {
	ex := map[string]json.RawMessage{}
	for _, call := range loadCorpus(t).Calls {
		if json.Valid([]byte(call.Input)) {
			examples(json.RawMessage(call.Input), ex)
		}
	}
	return ex
}

// TestStackSafety runs every case in a child process and fails if any of them crashed.
func TestStackSafety(t *testing.T) {
	if os.Getenv("PROVANT_STACK_CASE") != "" {
		return // the child: see TestStackSafetyChild
	}
	if os.Getenv("PROVANT_STACK_TEST") == "" {
		t.Skip("slow (minutes): set PROVANT_STACK_TEST=1 (acceptance.sh does)")
	}
	lib, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	cases := stackCases(t, lib)
	n := stackN()
	var lim syscall.Rlimit
	syscall.Getrlimit(syscall.RLIMIT_STACK, &lim)
	stackKB := fmt.Sprint(lim.Cur / 1024)
	if lim.Cur == ^uint64(0) {
		stackKB = "unlimited (thread default 2048)"
	}
	ulimit := os.Getenv("PROVANT_STACK_ULIMIT_KB") // run the children under `ulimit -s` (KiB)
	if ulimit != "" {
		stackKB = ulimit
	}
	var table strings.Builder
	fmt.Fprintf(&table, "| command | field | elements | result | answer | time |\n|---|---|---:|---|---|---:|\n")
	crashed := 0
	only := os.Getenv("PROVANT_STACK_FILTER") // a substring of "command field": run only those cases
	for i, sc := range cases {
		if only != "" && !strings.Contains(sc.cmd+" "+sc.field(), only) {
			continue
		}
		args := []string{"-test.run", "^TestStackSafetyChild$", "-test.count=1", "-test.timeout=10m"}
		var cmd *exec.Cmd
		if ulimit != "" {
			cmd = exec.Command("sh", append([]string{"-c", `ulimit -s "$ULIM" && exec "$0" "$@"`, os.Args[0]}, args...)...)
		} else {
			cmd = exec.Command(os.Args[0], args...)
		}
		cmd.Env = append(os.Environ(), "PROVANT_STACK_CASE="+strconv.Itoa(i), "ULIM="+ulimit)
		var stdout, stderr bytes.Buffer
		cmd.Stdout, cmd.Stderr = &stdout, &stderr
		t0 := time.Now()
		err := cmd.Run()
		took := time.Since(t0)
		result, ans := "pass", ""
		if line, ok := findLine(stdout.String(), "STACK-RESULT "); ok && err == nil {
			f := strings.SplitN(line, "\t", 2)
			if len(f) == 2 {
				if ms, e := strconv.ParseFloat(f[0], 64); e == nil {
					took = time.Duration(ms * float64(time.Millisecond))
				}
				ans, _, _ = strings.Cut(f[1], " (")
			}
		} else if strings.Contains(stdout.String()+stderr.String(), "panic: test timed out") {
			result = "TIMEOUT"
			crashed++
			ans = "no answer within the child's 10 minutes"
			t.Errorf("%s %s: no answer within 10 minutes", sc.cmd, sc.field())
		} else {
			result = "CRASH"
			crashed++
			why := strings.TrimSpace(lastLines(stderr.String()+stdout.String(), 6))
			ans = cell(strings.ReplaceAll(why, "\n", " / "))
			t.Errorf("%s %s: %v\n%s", sc.cmd, sc.field(), err, lastLines(stderr.String()+stdout.String(), 40))
		}
		size := n
		if sc.shape != "" {
			size = sc.size
		}
		fmt.Fprintf(&table, "| %s | %s | %d | %s | %s | %.2f s |\n", sc.cmd, cell(sc.field()), size, result, ans, took.Seconds())
	}
	_, stackMB, _, _ := core.SlotStats()
	t.Logf("stack safety: %d cases, %d elements each, through the library on a slot (its stack %d MiB; the process's stack rlimit %s KiB): %d crashed or timed out\n%s",
		len(cases), n, stackMB, stackKB, crashed, table.String())
	if p := os.Getenv("PROVANT_STACK_TABLE"); p != "" {
		os.WriteFile(p, []byte(table.String()), 0o644)
	}
}

func findLine(s, prefix string) (string, bool) {
	for _, l := range strings.Split(s, "\n") {
		if strings.HasPrefix(l, prefix) {
			return strings.TrimPrefix(l, prefix), true
		}
	}
	return "", false
}

func lastLines(s string, k int) string {
	ls := strings.Split(strings.TrimRight(s, "\n"), "\n")
	if len(ls) > k {
		ls = ls[len(ls)-k:]
	}
	return strings.Join(ls, "\n")
}

// answerKind: the first member name of a JSON answer, or the first words of another answer.
func answerKind(out string, err error) string {
	if err != nil {
		s := err.Error()
		if strings.Contains(s, "usage:") {
			return "usage_error"
		}
		return "error: " + cell(s[:min(len(s), 50)])
	}
	out = strings.TrimSpace(out)
	if strings.HasPrefix(out, "usage:") {
		return "usage_error"
	}
	if strings.HasPrefix(out, `{"`) {
		if i := strings.Index(out[2:], `"`); i >= 0 {
			return out[2 : 2+i]
		}
	}
	if i := strings.IndexAny(out, " \n"); i > 0 {
		out = out[:i]
	}
	return cell(out[:min(len(out), 40)])
}

// cell: text safe inside a markdown table cell.
func cell(s string) string {
	return strings.ReplaceAll(s, "|", `\|`)
}

// TestStackSafetyChild runs only as TestStackSafety's child: one case, called from a thread that
// is not the process's main thread, as a gateway request's call is; the call runs on a slot's stack.
func TestStackSafetyChild(t *testing.T) {
	ci := os.Getenv("PROVANT_STACK_CASE")
	if ci == "" {
		t.Skip("run by TestStackSafety")
	}
	i, _ := strconv.Atoi(ci)
	lib, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	sc := stackCases(t, lib)[i]
	in, err := grow(sc, stackN(), corpusExamples(t))
	if err != nil {
		t.Fatalf("case %d (%s %s): %v", i, sc.cmd, sc.field(), err)
	}
	type res struct {
		out string
		err error
		dt  time.Duration
	}
	run := func() res {
		t0 := time.Now()
		switch {
		case sc.cmd == "stream_report":
			out, err := streamReportRun(lib, readChargeStream(t), in)
			return res{out, err, time.Since(t0)}
		case sc.cmd == "stream":
			s, err := lib.StartStream()
			if err != nil {
				return res{"", err, 0}
			}
			defer s.Close()
			out, err := s.StepRaw(in)
			return res{out, err, time.Since(t0)}
		case sc.load != "":
			out, err := handleCall(lib, sc.cmd, sc.load, in)
			return res{out, err, time.Since(t0)}
		default:
			out, err := lib.Call(sc.cmd, in)
			return res{out, err, time.Since(t0)}
		}
	}
	// A goroutine locked to an OS thread other than the main one, as a request's goroutine is in
	// the gateway: the call runs on that thread, on a slot's stack.
	done := make(chan res)
	var start func()
	start = func() {
		go func() {
			runtime.LockOSThread()
			if syscall.Gettid() == os.Getpid() {
				start() // the main thread: stay locked on it and try another goroutine
				select {}
			}
			done <- run()
		}()
	}
	start()
	r := <-done
	fmt.Printf("STACK-RESULT %.1f\t%s (%d bytes in)\n", float64(r.dt)/float64(time.Millisecond), answerKind(r.out, r.err), len(in))
}
