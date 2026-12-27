//go:build cgo

package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"regexp"
	"strings"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/core"
)

// The handle commands and report are checked on cases made from the corpus: each corpus call of a
// command that has a *_h variant is loaded ({config, billing} of the call) and run again through
// the handle; report runs on ledger rows made from the corpus's charge records.

// hcase is one corpus call through a handle: the load input, the *_h input (without "handle") and
// the plain call it must answer like.
type hcase struct {
	cmd   string // the plain command
	load  map[string]json.RawMessage
	viaH  map[string]json.RawMessage
	plain string
}

var handleCmds = []string{"admit", "route", "chat_routed", "reply_routed", "charge", "ledger_step", "usage_view",
	"usage", "explain", "embeddings_routed", "route_embeddings", "admit_embeddings", "dialect_of"}

func isHandleCmd(cmd string) bool {
	for _, c := range handleCmds {
		if c == cmd {
			return true
		}
	}
	return false
}

func handleCases(t testing.TB, c corpus) []hcase {
	var out []hcase
	for _, call := range c.Calls {
		if !isHandleCmd(call.Cmd) {
			continue
		}
		var in map[string]json.RawMessage
		if json.Unmarshal([]byte(call.Input), &in) != nil || in == nil {
			continue
		}
		hc := hcase{cmd: call.Cmd, load: map[string]json.RawMessage{}, viaH: map[string]json.RawMessage{}, plain: call.Input}
		for k, v := range in {
			hc.viaH[k] = v
		}
		if call.Cmd == "admit" || call.Cmd == "admit_embeddings" {
			var q map[string]json.RawMessage
			if json.Unmarshal(in["route_query"], &q) != nil || q == nil || q["config"] == nil {
				continue
			}
			hc.load["config"] = q["config"]
			delete(q, "config")
			hc.viaH["route_query"], _ = json.Marshal(q)
		} else {
			if in["config"] == nil {
				continue
			}
			hc.load["config"] = in["config"]
			delete(hc.viaH, "config")
		}
		if b, ok := in["billing"]; ok {
			hc.load["billing"] = b
			delete(hc.viaH, "billing")
		}
		out = append(out, hc)
		// The same call with one member missing: a usage error both ways.
		if len(hc.viaH) > 1 {
			m := map[string]json.RawMessage{}
			first := true
			for _, k := range sortedKeys(hc.viaH) {
				if first {
					first = false
					continue
				}
				m[k] = hc.viaH[k]
			}
			pm := map[string]json.RawMessage{}
			for k, v := range in {
				pm[k] = v
			}
			delete(pm, sortedKeys(hc.viaH)[0])
			pb, _ := json.Marshal(pm)
			out = append(out, hcase{cmd: call.Cmd, load: hc.load, viaH: m, plain: string(pb)})
		}
	}
	if len(out) == 0 {
		t.Fatal("no handle cases in the corpus")
	}
	return out
}

func sortedKeys(m map[string]json.RawMessage) []string {
	ks := make([]string, 0, len(m))
	for k := range m {
		ks = append(ks, k)
	}
	for i := range ks {
		for j := i + 1; j < len(ks); j++ {
			if ks[j] < ks[i] {
				ks[i], ks[j] = ks[j], ks[i]
			}
		}
	}
	return ks
}

var handleIDRe = regexp.MustCompile(`"handle":[0-9]+`)

// throughHandle loads, runs the *_h command, unloads and runs it once more: every answer, the
// handle id written as "handle":H (ids depend on what the registry saw before).
func throughHandle(k *core.Core, hc hcase) (loadAns, ans string, seq []string) {
	lb, _ := json.Marshal(hc.load)
	loadAns = answer(k, "load", string(lb))
	seq = append(seq, handleIDRe.ReplaceAllString(loadAns, `"handle":H`))
	var l struct {
		Loaded *struct {
			Handle int64 `json:"handle"`
		} `json:"loaded"`
	}
	if json.Unmarshal([]byte(strings.TrimPrefix(loadAns, "OUT ")), &l) != nil || l.Loaded == nil {
		return loadAns, "", seq
	}
	in := map[string]any{}
	for k, v := range hc.viaH {
		in[k] = v
	}
	in["handle"] = l.Loaded.Handle
	ib, _ := json.Marshal(in)
	ans = answer(k, hc.cmd+"_h", string(ib))
	un := answer(k, "unload", fmt.Sprintf(`{"handle":%d}`, l.Loaded.Handle))
	after := answer(k, hc.cmd+"_h", string(ib))
	seq = append(seq, ans, un, after)
	return loadAns, ans, seq
}

const usageErrorAns = `OUT {"usage_error":"a member missing or of the wrong type"}` + "\n"

// TestHandleEqualsPlain: load, then X_h through the handle, answers exactly what X answers with the
// same config and billing inline, on exec and on lib; a usage error of X is the session's
// usage_error; after unload the handle is unknown.
func TestHandleEqualsPlain(t *testing.T) {
	ex, lib := backends(t)
	cases := handleCases(t, loadCorpus(t))
	per := map[string]int{}
	for _, k := range []*core.Core{ex, lib} {
		for i, hc := range cases {
			loadAns, ans, seq := throughHandle(k, hc)
			plain := answer(k, hc.cmd, hc.plain)
			if ans == "" {
				// Not loaded: the config or billing section is refused, or cannot be read at all (a
				// usage error of the plain command too).
				unreadable := loadAns == usageErrorAns && strings.HasPrefix(plain, "ERR ")
				if !unreadable && !strings.Contains(loadAns, "invalid_config") && !strings.Contains(loadAns, "invalid_billing") {
					t.Errorf("%s case %d (%s): load answered %q", k.Mode(), i, hc.cmd, loadAns)
				}
				continue
			}
			want := plain
			if strings.HasPrefix(plain, "ERR ") {
				want = usageErrorAns
			}
			if ans != want {
				t.Errorf("%s case %d: %s_h through the handle differs from %s\nhandle: %q\nplain:  %q", k.Mode(), i, hc.cmd, hc.cmd, ans, plain)
			}
			if seq[2] != "OUT {\"unloaded\":true}\n" || seq[3] != "OUT {\"unknown_handle\":true}\n" {
				t.Errorf("%s case %d: after unload: %q %q", k.Mode(), i, seq[2], seq[3])
			}
			per[k.Mode()+" "+hc.cmd]++
		}
	}
	for _, cmd := range handleCmds {
		for _, m := range []string{"exec", "lib"} {
			if per[m+" "+cmd] == 0 {
				t.Errorf("%s: no %s_h case compared", m, cmd)
			}
		}
	}
	t.Logf("X_h through a handle == plain X: %d cases on exec and lib (%v)", len(cases), per)
}

// reportCalls are report inputs on ledger rows made from the corpus's charge records: every
// grouping, a period that cuts rows off, an empty period, rows in another order, credits of
// two rates, and malformed rows (denominator 0, a missing member).
func reportCalls(t testing.TB, lib *core.Core) []string {
	var recs []map[string]any
	for _, call := range loadCorpus(t).Calls {
		if call.Cmd != "charge" {
			continue
		}
		out, err := lib.Call("charge", []byte(call.Input))
		if err != nil {
			continue
		}
		var a struct {
			Charged map[string]any `json:"charged"`
		}
		d := json.NewDecoder(strings.NewReader(out))
		d.UseNumber()
		if d.Decode(&a) == nil && a.Charged != nil {
			recs = append(recs, a.Charged)
		}
	}
	if len(recs) == 0 {
		t.Fatal("no charge record in the corpus")
	}
	clone := func(r map[string]any) map[string]any {
		b, _ := json.Marshal(r)
		var m map[string]any
		d := json.NewDecoder(bytes.NewReader(b))
		d.UseNumber()
		d.Decode(&m)
		return m
	}
	const T = 1796083200
	var rows []map[string]any
	users := []string{"alice", "bob", "carol"}
	for i := 0; i < 12; i++ {
		r := clone(recs[i%len(recs)])
		r["request_id"] = fmt.Sprintf("rep-%d", i)
		r["user"] = users[i%3]
		if i%4 == 0 {
			r["account"] = "acme"
		}
		r["model"] = []string{"big", "small"}[i%2]
		r["labels"] = [][]string{{"team", []string{"x", "y", ""}[i%3]}}
		if i%5 == 0 {
			r["labels"] = [][]string{}
		}
		if i == 7 {
			r["unit"] = map[string]any{"credits": map[string]any{"num": 2, "den": 200}} // the same rate as 1/100
		}
		if i == 9 {
			r["unit"] = "usd"
		}
		rows = append(rows, map[string]any{"record": r, "time": T + int64(i)*40000})
	}
	var calls []string
	add := func(rs any, from, to int64, g any) {
		b, _ := json.Marshal(map[string]any{"rows": rs, "from": from, "to": to, "group": g})
		calls = append(calls, string(b))
	}
	for _, g := range []any{"user", "account", "plan", "model", "route", "deployment", "day",
		map[string]any{"label": "team"}, map[string]any{"label": "none"}} {
		add(rows, 0, T+10_000_000, g)
	}
	add(rows, T+80000, T+200000, "user")
	add(rows, T+5, T+5, "day")
	add([]any{}, 0, 1, "user")
	rev := make([]map[string]any, len(rows))
	for i := range rows {
		rev[i] = rows[len(rows)-1-i]
	}
	add(rev, 0, T+10_000_000, "user")
	bad := clone(rows[3]["record"].(map[string]any))
	bad["charge"] = map[string]any{"num": 1, "den": 0}
	add(append(append([]map[string]any{}, rows...), map[string]any{"record": bad, "time": 1}), T, T+1, "user")
	add([]map[string]any{{"record": map[string]any{"user": "x"}, "time": 1}}, 0, 10, "user")
	add(rows, 0, 10, "nonsense")
	calls = append(calls, `{"rows": 5}`, `not json`)
	return calls
}

// mergeCalls: report_merge inputs made of the lib core's report answers over the rows of
// reportCalls: for every grouping, the rows cut into chunks of 1, 2, 5 and 12 rows (groups split
// across chunks), each chunk's `report` answer, and their merge (the answers as {"reported": ...}
// and as the bare value alike); single-item lists, the empty list (the unit), a merge of merges,
// the parts in reverse order, and malformed input (a part of denominator 0, wrong types, not JSON).
// single[i] is, for calls[i] when it merges whole groupings, the single report over all the rows
// (else "").
func mergeCalls(t testing.TB, lib *core.Core) (calls, single []string) {
	reps := reportCalls(t, lib)
	add := func(parts []json.RawMessage, want string) {
		b, _ := json.Marshal(map[string]any{"parts": parts})
		calls, single = append(calls, string(b)), append(single, want)
	}
	reported := func(in string) json.RawMessage {
		out, err := lib.Call("report", []byte(in))
		if err != nil {
			t.Fatalf("report: %v", err)
		}
		var a struct {
			Reported json.RawMessage `json:"reported"`
		}
		if json.Unmarshal([]byte(out), &a) != nil || a.Reported == nil {
			t.Fatalf("report gave %s", out)
		}
		return a.Reported
	}
	for _, in := range reps[:9] { // one call per grouping over all the rows
		var r struct {
			Rows  []json.RawMessage `json:"rows"`
			From  int64             `json:"from"`
			To    int64             `json:"to"`
			Group json.RawMessage   `json:"group"`
		}
		d := json.NewDecoder(strings.NewReader(in))
		d.UseNumber()
		if err := d.Decode(&r); err != nil {
			t.Fatal(err)
		}
		whole := string(reported(in))
		for _, size := range []int{1, 2, 5, 12} {
			var parts []json.RawMessage
			for i := 0; i < len(r.Rows); i += size {
				b, _ := json.Marshal(map[string]any{"rows": r.Rows[i:min(len(r.Rows), i+size)], "from": r.From, "to": r.To, "group": r.Group})
				p := reported(string(b))
				if i%2 == 1 {
					p = json.RawMessage(`{"reported":` + string(p) + `}`)
				}
				parts = append(parts, p)
			}
			add(parts, whole)
			if size == 1 {
				rev := make([]json.RawMessage, len(parts))
				for i := range parts {
					rev[i] = parts[len(parts)-1-i]
				}
				add(rev, whole)
				// A merge of merges: the first half and the second half merged, then the two.
				h := len(parts) / 2
				var left, right struct {
					Reported json.RawMessage `json:"reported"`
				}
				for k, half := range [][]json.RawMessage{parts[:h], parts[h:]} {
					b, _ := json.Marshal(map[string]any{"parts": half})
					out, _ := lib.Call("report_merge", b)
					json.Unmarshal([]byte(out), []*struct {
						Reported json.RawMessage `json:"reported"`
					}{&left, &right}[k])
				}
				add([]json.RawMessage{left.Reported, right.Reported}, whole)
			}
			if size == 12 {
				add(parts, whole) // one part: the merge of a single answer is that answer
				add([]json.RawMessage{parts[0], json.RawMessage(`{"groups":[],"total":{"requests":0,"tokens":{"input":0,"cache_read":0,"cache_write":0,"output":0,"reasoning":0},"cost":{"num":0,"den":1},"charges":[]}}`)}, whole)
			}
		}
	}
	add([]json.RawMessage{}, "") // the unit
	zero := `{"groups":[{"key":"a","sums":{"requests":1,"tokens":{},"cost":{"num":1,"den":0},"charges":[]}}],"total":{"requests":1,"tokens":{},"cost":{"num":1,"den":2},"charges":[]}}`
	add([]json.RawMessage{json.RawMessage(zero)}, "")
	calls = append(calls, `{"parts": 5}`, `{"parts": [{"groups": 1}]}`, `{}`, `not json`)
	single = append(single, "", "", "", "")
	return calls, single
}

// TestReportMergeAnswers: the core's report_merge of the chunks' report answers is, byte for
// byte, the single report over all the rows (MergeIsConcat), in any chunk size, order or tree
// shape; the empty list is the empty report; a part of denominator 0 is a ledger_error.
func TestReportMergeAnswers(t *testing.T) {
	_, lib := backends(t)
	calls, single := mergeCalls(t, lib)
	n := 0
	for i, c := range calls {
		out, err := lib.Call("report_merge", []byte(c))
		if single[i] == "" {
			continue
		}
		if err != nil || strings.TrimSpace(out) != `{"reported":`+single[i]+`}` {
			t.Fatalf("merge %d: %v\n got %s\nwant {\"reported\":%s}", i, err, out, single[i])
		}
		n++
	}
	unit, _ := lib.Call("report_merge", []byte(`{"parts":[]}`))
	if !strings.HasPrefix(unit, `{"reported":{"groups":[],"total":{"requests":0`) {
		t.Fatalf("empty merge: %s", unit)
	}
	bad, _ := lib.Call("report_merge", []byte(calls[len(calls)-5]))
	if !strings.HasPrefix(bad, `{"ledger_error"`) {
		t.Fatalf("a part of denominator 0: %s", bad)
	}
	t.Logf("PASS report_merge: %d merges (9 groupings; chunks of 1, 2, 5, 12; reversed; a merge of merges; one part; with the unit) == the single report byte for byte; [] -> %s; den 0 -> %s",
		n, strings.TrimSpace(unit), strings.TrimSpace(bad))
}

// TestReportAnswers: report sums are what the rows say (a spot check on one grouping beyond exec
// == lib): requests per group add up to the period's rows, and a den 0 row is a ledger_error.
func TestReportAnswers(t *testing.T) {
	_, lib := backends(t)
	calls := reportCalls(t, lib)
	out, err := lib.Call("report", []byte(calls[0]))
	if err != nil {
		t.Fatal(err)
	}
	var a struct {
		Reported struct {
			Groups []struct {
				Key  *string `json:"key"`
				Sums struct {
					Requests int `json:"requests"`
				} `json:"sums"`
			} `json:"groups"`
			Total struct {
				Requests int `json:"requests"`
			} `json:"total"`
		} `json:"reported"`
	}
	if err := json.Unmarshal([]byte(out), &a); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	n := 0
	for _, g := range a.Reported.Groups {
		n += g.Sums.Requests
	}
	if len(a.Reported.Groups) != 3 || n != 12 || a.Reported.Total.Requests != 12 {
		t.Fatalf("report by user: %s", out)
	}
	bad := ""
	for _, c := range calls {
		if strings.Contains(c, `"den":0`) {
			bad, _ = lib.Call("report", []byte(c))
		}
	}
	if !strings.HasPrefix(bad, `{"ledger_error"`) {
		t.Fatalf("a row of denominator 0: %s", bad)
	}
	t.Logf("PASS report by user: 3 groups, 12 requests; den 0 -> %s", strings.TrimSpace(bad))
}

// TestSessionReplay: the same lines through `app session` and through the library's registry
// (in a fresh test process, so its ids start at 0 as the session's do) are byte-identical, ids
// included.
func TestSessionReplay(t *testing.T) {
	if os.Getenv("PROVANT_REPLAY_LINES") != "" {
		return // the child: see TestSessionReplayChild
	}
	ex, lib := backends(t)
	c := loadCorpus(t)
	var lines []string
	line := func(cmd string, in string) {
		var x any
		if json.Unmarshal([]byte(in), &x) != nil {
			lines = append(lines, `{"cmd":`+quote(cmd)+`,"input":`+strings.ReplaceAll(in, "\n", " ")+`}`)
			return
		}
		b, _ := json.Marshal(map[string]any{"cmd": cmd, "input": x})
		lines = append(lines, string(b))
	}
	for i, hc := range handleCases(t, c) {
		lb, _ := json.Marshal(hc.load)
		line("load", string(lb))
		in := map[string]any{}
		for k, v := range hc.viaH {
			in[k] = v
		}
		in["handle"] = i % 7 // a handle loaded just now, an earlier one, or one unloaded or never given
		ib, _ := json.Marshal(in)
		line(hc.cmd+"_h", string(ib))
		if i%3 == 0 {
			line("unload", fmt.Sprintf(`{"handle":%d}`, i/2))
		}
	}
	for _, call := range c.Calls {
		line(call.Cmd, call.Input)
	}
	for _, r := range reportCalls(t, lib) {
		line("report", r)
	}
	lines = append(lines, `not json`, `{"cmd":"unload"}`, `{"cmd":"admit_h","input":{}}`)
	f, err := os.CreateTemp(t.TempDir(), "lines")
	if err != nil {
		t.Fatal(err)
	}
	f.WriteString(strings.Join(lines, "\n") + "\n")
	f.Close()

	// A fresh `app session` (the exec core's own session is shared with earlier tests).
	_ = ex
	fresh := exec.Command(appPath(t), "session")
	fresh.Stdin, _ = os.Open(f.Name())
	sess, err := fresh.Output()
	if err != nil {
		t.Fatal(err)
	}
	child := exec.Command(os.Args[0], "-test.run", "^TestSessionReplayChild$", "-test.count=1")
	child.Env = append(os.Environ(), "PROVANT_REPLAY_LINES="+f.Name())
	got, err := child.Output()
	if err != nil {
		t.Fatalf("child: %v\n%s", err, got)
	}
	libOut, _, _ := strings.Cut(string(got), "\nREPLAY-END\n")
	if libOut != string(sess) {
		ls, ss := strings.Split(libOut, "\n"), strings.Split(string(sess), "\n")
		for i := range ss {
			if i >= len(ls) || ls[i] != ss[i] {
				t.Fatalf("line %d (%s): app session %q, library %q", i, lines[min(i, len(lines)-1)][:min(80, len(lines[min(i, len(lines)-1)]))], ss[i], at(ls, i))
			}
		}
		t.Fatalf("library answered %d lines, app session %d", len(ls), len(ss))
	}
	t.Logf("%d session lines (load, *_h, unload, unknown handles, every plain command, report): library registry == app session byte for byte", len(lines))
}

func at(s []string, i int) string {
	if i < len(s) {
		return s[i]
	}
	return "<none>"
}

func quote(s string) string { b, _ := json.Marshal(s); return string(b) }

// TestSessionReplayChild runs only as TestSessionReplay's child: the lines through a fresh library.
func TestSessionReplayChild(t *testing.T) {
	path := os.Getenv("PROVANT_REPLAY_LINES")
	if path == "" {
		t.Skip("run by TestSessionReplay")
	}
	_, lib := backends(t)
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var out strings.Builder
	for _, l := range strings.Split(strings.TrimSuffix(string(b), "\n"), "\n") {
		s, err := lib.SessionLine([]byte(l))
		if err != nil {
			t.Fatal(err)
		}
		out.WriteString(s)
	}
	os.Stdout.WriteString(out.String() + "\nREPLAY-END\n")
}

// TestStreamThroughHandle: a routed stream started through a handle (the library's first line
// names the handle; exec's carries the config inline) writes exactly what the plain session with
// the config inline writes, on both backends.
func TestStreamThroughHandle(t *testing.T) {
	ex, lib := backends(t)
	n := 0
	for i, lines := range loadCorpus(t).Streams {
		var first map[string]json.RawMessage
		if json.Unmarshal([]byte(lines[0]), &first) != nil || first["config"] == nil {
			continue
		}
		want := session(ex, lines)
		for _, k := range []*core.Core{ex, lib} {
			h, err := k.Load(first["config"], nil, nil)
			if err != nil {
				t.Fatal(err)
			}
			f := map[string]any{}
			for key, v := range first {
				if key != "config" {
					f[key] = v
				}
			}
			s, out, err := h.StartStream(f)
			if err != nil {
				t.Fatalf("%s stream %d: %v", k.Mode(), i, err)
			}
			got := []string{"OUT " + out}
			for _, l := range lines[1:] {
				o, err := s.StepRaw([]byte(l))
				if err != nil {
					got = append(got, "ERR "+err.Error())
					break
				}
				got = append(got, "OUT "+o)
			}
			s.Close()
			h.Retire()
			if fmt.Sprint(got) != fmt.Sprint(want) {
				t.Errorf("%s stream %d through a handle differs\nhandle: %q\nplain:  %q", k.Mode(), i, got, want)
			}
		}
		n++
	}
	if n == 0 {
		t.Fatal("no routed stream in the corpus")
	}
	t.Logf("%d routed stream sessions through a handle == with the config inline (exec and lib)", n)
}

// TestJSONPrinter: the C printer the library writes billing answers with (Glue.showJsonC) writes
// exactly what the core's Impl.showJson writes, on every corpus input and answer and on random
// values (control characters, escapes, UTF-8, big and negative decimals, nesting, repeated keys).
func TestJSONPrinter(t *testing.T) {
	_, lib := backends(t)
	var texts []string
	c := loadCorpus(t)
	for _, call := range c.Calls {
		texts = append(texts, call.Input)
		if out, err := lib.Call(call.Cmd, []byte(call.Input)); err == nil {
			texts = append(texts, strings.Split(out, "\n")...)
		}
	}
	for _, r := range reportCalls(t, lib) {
		texts = append(texts, r)
		out, _ := lib.Call("report", []byte(r))
		texts = append(texts, out)
	}
	rnd := uint64(88172645463325252)
	next := func(n int) int {
		rnd ^= rnd << 13
		rnd ^= rnd >> 7
		rnd ^= rnd << 17
		return int(rnd % uint64(n))
	}
	var gen func(d int) string
	pieces := []string{"a", "é", "☃", "😀", `\"`, `\\`, `\n`, `\r`, `\t`, `\b`, `\f`, `\u0001`, `\u001f`, `\u007f`, `\/`, " ", "{", "]"}
	gen = func(d int) string {
		switch k := next(8); {
		case k == 0 || d > 4:
			var b strings.Builder
			b.WriteByte('"')
			for i := next(12); i > 0; i-- {
				b.WriteString(pieces[next(len(pieces))])
			}
			b.WriteByte('"')
			return b.String()
		case k == 1:
			return []string{"null", "true", "false"}[next(3)]
		case k == 2:
			sign := []string{"", "-"}[next(2)]
			digits := fmt.Sprint(next(1 << 30))
			for i := next(4); i > 0; i-- {
				digits += fmt.Sprint(next(1 << 30))
			}
			frac := ""
			if next(2) == 0 {
				frac = "." + fmt.Sprint(next(100000))
			}
			exp := []string{"", "e3", "E-7", "e+2"}[next(4)]
			return sign + digits + frac + exp
		case k < 5:
			var parts []string
			for i := next(5); i > 0; i-- {
				parts = append(parts, gen(d+1))
			}
			return "[" + strings.Join(parts, ", ") + "]"
		default:
			var parts []string
			for i := next(5); i > 0; i-- {
				parts = append(parts, gen(5)+" : "+gen(d+1))
			}
			return "{" + strings.Join(parts, ",") + "}"
		}
	}
	junk := []string{"", " ", ",", "]", "}", "\"", "\\", "\\u", "\\ud800", "\\udc00", "-", "01", "1.", "1e", ".5", "nul", "tru", "\x01", "\n", "é"}
	for i := 0; i < 3000; i++ {
		g := gen(0)
		texts = append(texts, g, " \n"+g+"\t ")
		// The same text broken somewhere: both readers must refuse it, or read the same value.
		k := next(len(g) + 1)
		texts = append(texts, g[:k]+junk[next(len(junk))]+g[k:], g[:k])
	}
	texts = append(texts, strings.Repeat("[", 3000)+strings.Repeat("]", 3000), strings.Repeat("[", 3000)+strings.Repeat("]", 2999),
		strings.Repeat(`{"a":`, 2500)+"1"+strings.Repeat("}", 2500), "123456789012345678901234567890e-40", "-0", "-0.0e0",
		"9223372036854775807", "9223372036854775808", "-9223372036854775808", "1e18", "1e19", "123456789012345678e1", "0.000000000000000000001",
		"1E+9999", "1e49", "-1.5e+049", "1e50", "1E-49", "1e-50", "1e-18", "1e-19", "0.5e18", `"\ud83d\ude00\u00e9\u0000"`, `"\uD83D\uDE00"`, `"\ud83d"`, `"\ud83dx"`)
	n := 0
	hugeExp := regexp.MustCompile(`[eE][+-]?0*[0-9]{8,}`)
	for _, s := range texts {
		if hugeExp.MatchString(s) {
			continue // TestHugeExponent has the literals with such exponents
		}
		switch got := core.JSONCheck(s); {
		case got == "same":
			n++
		case got != "":
			t.Fatalf("the printers differ on %q:\n%s", s, got)
		}
	}
	if n < 6000 {
		t.Fatalf("only %d JSON texts compared", n)
	}
	t.Logf("%d JSON texts: the library's C reader == Impl.readJson and its C printer == Impl.showJson, byte for byte", n)
}

// TestHugeExponent: the core keeps a number literal whose exponent is 50 or more as its text
// (Json.numLit) and never gives it a value, so the library reads every such input as the core does,
// with no guard before it: each shape is answered in exec and in lib byte for byte, in under 1 s
// (the fastest of 3 runs), in a command, a registry line and a stream line, and the library keeps
// serving.
func TestHugeExponent(t *testing.T) {
	ex, lib := backends(t)
	shapes := []string{"1e99999", "1e999999", "2.5E+012345", "1e-00099999", "-7e99999999", "1e999999999999", "1e50", "1e49"}
	timed := func(f func() string) (string, time.Duration) {
		var best time.Duration
		var out string
		for i := 0; i < 3; i++ {
			t0 := time.Now()
			out = f()
			if d := time.Since(t0); i == 0 || d < best {
				best = d
			}
		}
		return out, best
	}
	n := 0
	for _, x := range shapes {
		cases := [][2]string{
			{"window_of", `{"kind":"calendar_month","anchor":0,"now":` + x + `}`},
			{"window_of", `{"kind":"calendar_month","anchor":0,"now":0,"x":[` + x + `,{"y":` + x + `}]}`},
			{"meter_value", `{"amount":{"num":"1","den":"3"},"unit":"usd","n":` + x + `}`},
			{"unload", `{"handle":` + x + `}`},
			{"admit_h", `{"handle":` + x + `}`},
		}
		for _, c := range cases {
			for _, k := range []*coreT{{"exec", ex}, {"lib", lib}} {
				_, d := timed(func() string { return answer(k.c, c[0], c[1]) })
				if d >= time.Second {
					t.Errorf("%s %s in %s: %v (fastest of 3)", c[0], c[1], k.name, d)
				}
			}
			if a, b := answer(ex, c[0], c[1]), answer(lib, c[0], c[1]); a != b {
				t.Errorf("%s %s: exec and lib differ\nexec: %q\nlib:  %q", c[0], c[1], a, b)
			}
			n++
		}
		lines := []string{`{"profile": {"chat": {}}, "request": {"model": "m", "messages": [], "stream": true, "n": ` + x + `}}`}
		for _, k := range []*coreT{{"exec", ex}, {"lib", lib}} {
			_, d := timed(func() string { return fmt.Sprint(session(k.c, lines)) })
			if d >= time.Second {
				t.Errorf("stream first line with %s in %s: %v", x, k.name, d)
			}
		}
		if a, b := session(ex, lines), session(lib, lines); fmt.Sprint(a) != fmt.Sprint(b) {
			t.Errorf("stream with %s: exec and lib differ\nexec: %q\nlib:  %q", x, a, b)
		}
		n++
	}
	if out, err := lib.Call("window_of", []byte(`{"kind":"calendar_month","anchor":0,"now":0}`)); err != nil || out == "" {
		t.Fatalf("after: %q %v", out, err)
	}
	if !t.Failed() {
		t.Logf("PASS %d inputs with exponents of 2 to 12 digits: exec == lib byte for byte, each under 1 s (fastest of 3), no guard, the library still serving", n)
	}
}
