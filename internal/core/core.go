// Package core calls the proved core. Every routing, admission, charge, ledger, conversion and
// window decision comes from it; this package only moves JSON in and out.
//
// Two backends give the same bytes for the same input:
//   - lib (the default): the core's Lean modules are linked into this binary as a static C library
//     (core/lib/libprovantcore.a, built by scripts/build-core.sh) and called in-process;
//   - exec: one `app <cmd>` process per call, JSON on stdin (and one `app stream` process per
//     streamed request); load, unload and the *_h commands go to one long-lived `app session`
//     process, whose registry holds the handles (handle.go).
package core

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/SPLOX-HQ/provant/internal/metrics"
)

type backend interface {
	name() string
	// call answers what `app <cmd>` prints on stdout, else its stderr and exit status.
	call(cmd string, input []byte) (out, errText string, code int)
	openStream() (streamBackend, error)
	// sessionLine answers one `app session` line exactly as the session writes it.
	sessionLine(line []byte) (string, error)
}

type streamBackend interface {
	// step feeds one line (without its newline) and answers what the process writes for it, up to
	// and including the "." line; ended: the process ended after it.
	step(line []byte) (out, errText string, code int, ended bool)
	close()
}

// Core is the core behind one backend.
type Core struct {
	b backend
	handleStats
}

// Open opens a backend: mode "lib" (or "") runs the core in-process, "exec" runs the binary bin.
func Open(mode, bin string) (*Core, error) {
	switch mode {
	case "", "lib":
		b, err := newLib()
		if err != nil {
			return nil, err
		}
		return &Core{b: b}, nil
	case "exec":
		if bin == "" {
			return nil, fmt.Errorf("PROVANT_CORE=exec needs the core binary: set PROVANT_CORE_BIN")
		}
		if _, err := os.Stat(bin); err != nil {
			return nil, fmt.Errorf("PROVANT_CORE=exec: core binary %s: %v", bin, err)
		}
		return &Core{b: &execBackend{path: bin}}, nil
	}
	return nil, fmt.Errorf("PROVANT_CORE=%q: must be lib (the core in-process, the default) or exec (the binary at PROVANT_CORE_BIN)", mode)
}

var (
	envOnce sync.Once
	envCore *Core
	envErr  error
)

// FromEnv is the process's core: PROVANT_CORE (lib | exec) and PROVANT_CORE_BIN (the binary for
// exec; default fallback, then /usr/local/bin/provant-core). Opened once.
func FromEnv(fallbackBin string) (*Core, error) {
	envOnce.Do(func() {
		bin := os.Getenv("PROVANT_CORE_BIN")
		if bin == "" {
			bin = fallbackBin
		}
		if bin == "" {
			bin = "/usr/local/bin/provant-core"
		}
		envCore, envErr = Open(os.Getenv("PROVANT_CORE"), bin)
	})
	return envCore, envErr
}

// Mode is "lib" or "exec".
func (c *Core) Mode() string { return c.b.name() }

func failure(cmd string, code int, errText string) error {
	return fmt.Errorf("core %s: exit status %d: %s", cmd, code, strings.TrimSpace(errText))
}

// Call runs one command on raw input and returns its stdout exactly. load, unload and the *_h
// commands are answered by the handle registry (as `app session` answers them, a JSON string line
// read back as its string).
func (c *Core) Call(cmd string, input []byte) (string, error) {
	return c.measure(cmd, func() (string, string, int) { return c.b.call(cmd, input) })
}

// measure runs one core call f of cmd: traced, timed and counted as Call does.
func (c *Core) measure(cmd string, f func() (out, errText string, code int)) (string, error) {
	c.trace(cmd)
	t0 := time.Now()
	out, errText, code := f()
	metrics.Since(metrics.CoreCalls.WithLabelValues(cmd), t0)
	if code != 0 {
		metrics.CoreErrors.WithLabelValues(cmd).Inc()
		return "", failure(cmd, code, errText)
	}
	return out, nil
}

// Run feeds one JSON command and returns stdout without the trailing newline.
func (c *Core) Run(cmd string, in any) (string, error) {
	b, err := json.Marshal(in)
	if err != nil {
		return "", err
	}
	out, err := c.Call(cmd, b)
	if err != nil {
		return "", err
	}
	return strings.TrimRight(out, "\n"), nil
}

// RunJSON runs a command whose answer is one JSON line (admit, charge, convert, window_of,
// ledger_step, usage_view).
func (c *Core) RunJSON(cmd string, in any, out any) error {
	s, err := c.Run(cmd, in)
	if err != nil {
		return err
	}
	d := json.NewDecoder(strings.NewReader(s))
	d.UseNumber()
	if err := d.Decode(out); err != nil {
		return fmt.Errorf("core %s: answer is not JSON: %v", cmd, err)
	}
	return nil
}

// ---------------------------------------------------------------- exec backend

type execBackend struct {
	path string
	sess execSession
}

func (b *execBackend) name() string { return "exec" }

func (b *execBackend) call(cmd string, input []byte) (string, string, int) {
	if SessionCommand(cmd) {
		out, err := b.sess.call(b.path, cmd, input)
		if err != nil {
			return "", err.Error(), 1
		}
		return out, "", 0
	}
	x := exec.Command(b.path, cmd)
	x.Stdin = bytes.NewReader(input)
	var out, errb bytes.Buffer
	x.Stdout, x.Stderr = &out, &errb
	if err := x.Run(); err != nil {
		code := 1
		if ee, ok := err.(*exec.ExitError); ok {
			code = ee.ExitCode()
		} else {
			errb.WriteString(err.Error())
		}
		return "", errb.String(), code
	}
	return out.String(), "", 0
}

type execStream struct {
	cmd   *exec.Cmd
	in    io.WriteCloser
	out   *bufio.Reader
	errb  *bytes.Buffer
	ended bool
}

func (b *execBackend) openStream() (streamBackend, error) {
	cmd := exec.Command(b.path, "stream")
	in, err := cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	outp, err := cmd.StdoutPipe()
	if err != nil {
		return nil, err
	}
	errb := &bytes.Buffer{}
	cmd.Stderr = errb
	if err := cmd.Start(); err != nil {
		return nil, err
	}
	return &execStream{cmd: cmd, in: in, out: bufio.NewReaderSize(outp, 1<<20), errb: errb}, nil
}

func (s *execStream) step(line []byte) (string, string, int, bool) {
	if s.ended {
		return "", "", 0, true
	}
	if _, err := s.in.Write(append(append([]byte{}, line...), '\n')); err != nil {
		return s.finish("")
	}
	var b strings.Builder
	for {
		l, err := s.out.ReadString('\n')
		b.WriteString(l)
		if err != nil {
			return s.finish(b.String())
		}
		if l == ".\n" {
			break
		}
	}
	// A non-streamed answer ends the process: see whether it did.
	return b.String(), "", 0, false
}

// finish waits for the process that stopped answering and reports how it ended.
func (s *execStream) finish(out string) (string, string, int, bool) {
	s.ended = true
	s.in.Close()
	err := s.cmd.Wait()
	code := 0
	if ee, ok := err.(*exec.ExitError); ok {
		code = ee.ExitCode()
	}
	if code != 0 {
		return "", s.errb.String(), code, true
	}
	return out, "", 0, true
}

func (s *execStream) close() {
	if !s.ended {
		s.ended = true
		s.in.Close()
		s.cmd.Wait()
	}
}

// ---------------------------------------------------------------- streams

// Stream is one streamed request's session with the core.
type Stream struct {
	b     streamBackend
	ended bool
}

// StartStream starts a stream session; its first line is the request.
func (c *Core) StartStream() (*Stream, error) {
	c.trace("stream")
	b, err := c.b.openStream()
	if err != nil {
		return nil, err
	}
	return &Stream{b: b}, nil
}

// Close ends the session and frees its state.
func (s *Stream) Close() { s.b.close() }

// StepRaw feeds one line and returns what the session wrote for it (pieces, fallback and other
// lines, then "."), exactly as `app stream` writes it.
func (s *Stream) StepRaw(line []byte) (string, error) {
	t0 := time.Now()
	out, errText, code, ended := s.b.step(line)
	metrics.Since(metrics.CoreCalls.WithLabelValues("stream_step"), t0)
	s.ended = ended
	if code != 0 {
		metrics.CoreErrors.WithLabelValues("stream_step").Inc()
		return "", failure("stream", code, errText)
	}
	return out, nil
}

// Step writes one line and reads the answer up to ".": the client SSE pieces to send now, a
// {"fallback": error} when the stream failed before anything was sent, and any other lines
// (a status and error body when the request cannot be streamed).
func (s *Stream) Step(line any) (pieces []string, fallback map[string]any, final string, err error) {
	b, err := json.Marshal(line)
	if err != nil {
		return
	}
	out, err := s.StepRaw(b)
	if err != nil {
		return
	}
	pieces, fallback, final = ParseStep(out)
	return
}

// reportLine asks a stream session for its report (`app stream`'s line {"report": ...}).
var reportLine = []byte(`{"report":true}`)

// Report asks the session for its report: the usage read so far, the content bytes forwarded, the
// images and server-side tool calls, and the phase (streaming, completed, interrupted, failed),
// as the core writes it under "stream_report". The session keeps its state and goes on after it.
// The report is what a stream is charged with (charge_h with the client's request and "report").
func (s *Stream) Report() (json.RawMessage, error) {
	out, err := s.StepRaw(reportLine)
	if err != nil {
		return nil, err
	}
	_, _, final := ParseStep(out)
	var r struct {
		StreamReport json.RawMessage `json:"stream_report"`
	}
	if json.Unmarshal([]byte(final), &r) != nil || len(r.StreamReport) == 0 {
		return nil, fmt.Errorf("core stream: no report in %q", final)
	}
	return r.StreamReport, nil
}

// ParseStep reads what a stream session wrote for one line (see Step).
func ParseStep(out string) (pieces []string, fallback map[string]any, final string) {
	var other []string
	for _, l := range strings.Split(strings.TrimSuffix(out, "\n"), "\n") {
		if l == "." {
			break
		}
		switch {
		case strings.HasPrefix(l, `"`):
			var p string
			json.Unmarshal([]byte(l), &p)
			pieces = append(pieces, p)
		case strings.HasPrefix(l, `{"fallback"`):
			var f map[string]map[string]any
			json.Unmarshal([]byte(l), &f)
			fallback = f["fallback"]
		default:
			other = append(other, l)
		}
	}
	final = strings.Join(other, "\n")
	return
}

// ---------------------------------------------------------------- answers

// Reply splits a "<status>\n<body>" answer (chat_routed errors, reply_routed).
func Reply(out string) (int, string) {
	head, body, _ := strings.Cut(out, "\n")
	f := strings.Fields(head)
	if len(f) == 0 {
		return 500, `{"error":{"message":"empty core answer","type":"gateway"}}`
	}
	st, err := strconv.Atoi(f[0])
	if err != nil {
		return 500, `{"error":{"message":"bad core answer","type":"gateway"}}`
	}
	return st, body
}

// Rat is an exact rational as the core writes it: {"num": n, "den": n} (num may be negative for a
// balance).
type Rat struct {
	Num json.Number `json:"num"`
	Den json.Number `json:"den"`
}

// Exact is the rational as the core answered it, in the headers' form: its num digit string, then
// "/" and its den digit string unless den is 1 ("1/3", "-7/2", "12"). Only the two strings are
// put together: nothing is computed, rounded or reduced, so a header equals the ledger row the
// same answer wrote.
func (r Rat) Exact() string {
	if r.Den == "1" || r.Den == "" {
		return string(r.Num)
	}
	return string(r.Num) + "/" + string(r.Den)
}

// Decimal shows an exact rational as a decimal string: exact when the expansion ends, else 12
// places. Display only (the admin API's balance, the log): no value is computed from it, and no
// header carries it (Exact).
func (r Rat) Decimal() string {
	n, ok1 := new(big.Int).SetString(string(r.Num), 10)
	d, ok2 := new(big.Int).SetString(string(r.Den), 10)
	if !ok1 || !ok2 || d.Sign() == 0 {
		return "0"
	}
	x := new(big.Rat).SetFrac(n, d)
	for p := 0; p <= 40; p++ {
		s := x.FloatString(p)
		if y, ok := new(big.Rat).SetString(s); ok && y.Cmp(x) == 0 {
			return s
		}
	}
	s := x.FloatString(12)
	return strings.TrimRight(strings.TrimRight(s, "0"), ".")
}

// Lowest is the rational in lowest terms, for display (the CSV's num and den). Formatting only.
func (r Rat) Lowest() Rat {
	n, ok1 := new(big.Int).SetString(string(r.Num), 10)
	d, ok2 := new(big.Int).SetString(string(r.Den), 10)
	if !ok1 || !ok2 || d.Sign() == 0 {
		return r
	}
	x := new(big.Rat).SetFrac(n, d)
	return Rat{Num: json.Number(x.Num().String()), Den: json.Number(x.Denom().String())}
}

// ParseAmount reads an amount given by a person (a JSON number, read exactly, or {num, den}) into
// the core's form, in lowest terms. Parsing only. A number literal with an exponent of 50 or
// more (1e999) is not an amount: the core keeps such a literal as its text and never gives it a
// value (Json.numLit), and its value would be a number of as many digits.
func ParseAmount(raw json.RawMessage) (Rat, bool) {
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	var v any
	if d.Decode(&v) != nil {
		return Rat{}, false
	}
	var x *big.Rat
	switch t := v.(type) {
	case json.Number:
		if valuelessLiteral(string(t)) {
			return Rat{}, false
		}
		r, ok := new(big.Rat).SetString(string(t))
		if !ok {
			return Rat{}, false
		}
		x = r
	case map[string]any:
		n, _ := t["num"].(json.Number)
		dd, _ := t["den"].(json.Number)
		ni, ok1 := new(big.Int).SetString(string(n), 10)
		di, ok2 := new(big.Int).SetString(string(dd), 10)
		if !ok1 || !ok2 || di.Sign() <= 0 {
			return Rat{}, false
		}
		x = new(big.Rat).SetFrac(ni, di)
	default:
		return Rat{}, false
	}
	return Rat{Num: json.Number(x.Num().String()), Den: json.Number(x.Denom().String())}, true
}

// valuelessLiteral: the number literal n has an exponent of 50 or more in magnitude.
func valuelessLiteral(n string) bool {
	i := strings.IndexAny(n, "eE")
	if i < 0 {
		return false
	}
	e, err := strconv.Atoi(strings.TrimLeft(n[i+1:], "+-"))
	return err != nil || e >= 50
}
