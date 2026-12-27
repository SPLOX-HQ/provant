package core

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os/exec"
	"strings"
	"sync"
	"sync/atomic"

	"github.com/SPLOX-HQ/provant/internal/metrics"
)

// A handle is a config and a billing section the core checked once (`load`) and keeps in its
// registry: the per-request commands (admit_h, route_h, chat_routed_h, reply_routed_h, charge_h,
// ledger_step_h, usage_view_h, usage_h, explain_h) name it instead of sending both documents, so no
// request parses or checks them again. The registry is the core's: in the library process (lib) it
// is Glue.registry, one IO.Ref map initialised once; for exec it is the registry of one long-lived
// `app session` process. `unload` forgets a handle; a *_h command on an unknown id answers
// {"unknown_handle":true}.

// SessionCommand reports whether cmd is answered by the handle registry.
func SessionCommand(cmd string) bool {
	return cmd == "load" || cmd == "unload" || strings.HasSuffix(cmd, "_h")
}

// handleStats counts what went through the registry (tests read it).
type handleStats struct {
	loads, unloads atomic.Int64
	tracer         atomic.Pointer[func(string)]
}

// Loads is the number of handles loaded; Unloads the number unloaded; Live the difference.
func (c *Core) Loads() int64   { return c.loads.Load() }
func (c *Core) Unloads() int64 { return c.unloads.Load() }
func (c *Core) Live() int64    { return c.loads.Load() - c.unloads.Load() }

// Trace sets a function every command name is passed to before it reaches the core (nil: none).
// Stream sessions are named "stream" (config inline) or "stream_h" (through a handle).
func (c *Core) Trace(f func(cmd string)) {
	if f == nil {
		c.tracer.Store(nil)
		return
	}
	c.tracer.Store(&f)
}

func (c *Core) trace(cmd string) {
	if f := c.tracer.Load(); f != nil {
		(*f)(cmd)
	}
}

// SessionLine answers one `app session` line ({"cmd": name, "input": {...}}) exactly as the session
// writes it, newline included: through the library's registry (lib) or the session process (exec).
func (c *Core) SessionLine(line []byte) (string, error) { return c.b.sessionLine(line) }

// LoadError is a config or billing section `load` refused: Kind is invalid_config or
// invalid_billing, Answer the core's value of it; or usage_error, a section the core cannot read,
// Answer a text.
type LoadError struct {
	Kind   string
	Answer json.RawMessage
}

func (e *LoadError) Error() string { return e.Kind + " " + string(e.Answer) }

// Handle is one loaded config and billing section. A request holds it from start to end
// (Acquire/Release); the gateway retires it when another one replaces it, and it is unloaded when
// the last request holding it ends.
type Handle struct {
	c *Core
	// ID names the handle. In lib mode it is its id in the library's registry. In exec mode it is
	// the generation of the `app session` process it was first loaded into and its id there
	// (generation<<32 | id); the process that serves it knows it by sid.
	ID int64
	// Config is the config the handle was loaded with: an exec stream's first line carries it,
	// and a new `app session` process loads it again.
	Config  json.RawMessage
	billing any
	edge    any

	mu      sync.Mutex
	refs    int
	retired bool
	gone    bool

	// exec, guarded by the session's lock: the generation of the process that holds the handle,
	// its id in that process's registry, and lost when a new process refused to load it again.
	gen  int64
	sid  int64
	lost bool
}

// Load checks config, billing and edge (what the public edge needs; nil: none) once and keeps them
// in the registry.
func (c *Core) Load(config json.RawMessage, billing, edge any) (*Handle, error) {
	in := map[string]any{"config": config}
	if billing != nil {
		in["billing"] = billing
	}
	if edge != nil {
		in["edge"] = edge
	}
	h := &Handle{c: c, Config: config, billing: billing, edge: edge}
	out, err := h.run("load", in)
	if err != nil {
		return nil, err
	}
	var a map[string]json.RawMessage
	d := json.NewDecoder(strings.NewReader(out))
	d.UseNumber()
	if err := d.Decode(&a); err != nil {
		return nil, fmt.Errorf("core load: answer is not JSON: %v", err)
	}
	if v, ok := a["loaded"]; ok {
		id, ok := loadedID(v)
		if !ok {
			return nil, fmt.Errorf("core load: answer %s", v)
		}
		if c.Mode() == "lib" {
			h.ID = id
		} // exec: the session set ID, gen and sid
		c.loads.Add(1)
		metrics.HandlesLive.Inc()
		return h, nil
	}
	for _, k := range []string{"invalid_config", "invalid_billing", "usage_error"} {
		if v, ok := a[k]; ok {
			return nil, &LoadError{Kind: k, Answer: v}
		}
	}
	b, _ := json.Marshal(a)
	return nil, fmt.Errorf("core load: answer %s", b)
}

// Acquire holds the handle for one request; false when it was already unloaded.
func (h *Handle) Acquire() bool {
	h.mu.Lock()
	defer h.mu.Unlock()
	if h.gone {
		return false
	}
	h.refs++
	return true
}

// Release ends one Acquire; the last release of a retired handle unloads it.
func (h *Handle) Release() {
	h.mu.Lock()
	h.refs--
	drop := h.retired && h.refs == 0 && !h.gone
	if drop {
		h.gone = true
	}
	h.mu.Unlock()
	if drop {
		h.unload()
	}
}

// Retire marks the handle replaced: it is unloaded now if no request holds it, else when the last
// one ends.
func (h *Handle) Retire() {
	h.mu.Lock()
	h.retired = true
	drop := h.refs == 0 && !h.gone
	if drop {
		h.gone = true
	}
	h.mu.Unlock()
	if drop {
		h.unload()
	}
}

// Unloaded reports whether the handle was unloaded.
func (h *Handle) Unloaded() bool {
	h.mu.Lock()
	defer h.mu.Unlock()
	return h.gone
}

func (h *Handle) unload() {
	out, err := h.run("unload", map[string]any{})
	if err != nil || out != `{"unloaded":true}` {
		return
	}
	h.c.unloads.Add(1)
	metrics.HandlesLive.Dec()
	metrics.HandleUnloads.Inc()
}

// Run runs a *_h command with this handle: in is the plain command's input without "config" and
// "billing" (it is changed: "handle" is set). The answer is what the plain command prints.
func (h *Handle) Run(cmd string, in map[string]any) (string, error) {
	out, err := h.run(cmd, in)
	if err != nil {
		return "", err
	}
	if strings.HasPrefix(out, `{"unknown_handle"`) || strings.HasPrefix(out, `{"usage_error"`) {
		return "", fmt.Errorf("core %s: %s", cmd, out)
	}
	return out, nil
}

// RunJSON is Run for a command whose answer is one JSON line.
func (h *Handle) RunJSON(cmd string, in map[string]any, out any) error {
	s, err := h.Run(cmd, in)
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

// run runs a registry command (load, unload, *_h) of the handle and answers what it prints,
// without the newline: in lib mode with the handle's id in in, in exec mode through the session,
// which names the handle by its id in the running process.
func (h *Handle) run(cmd string, in map[string]any) (string, error) {
	eb, ok := h.c.b.(*execBackend)
	if !ok {
		if cmd != "load" {
			in["handle"] = h.ID
		}
		return h.c.Run(cmd, in)
	}
	out, err := h.c.measure(cmd, func() (string, string, int) {
		out, err := eb.sess.handleCall(eb.path, h, cmd, in)
		if err != nil {
			return "", err.Error(), 1
		}
		return out, "", 0
	})
	return strings.TrimRight(out, "\n"), err
}

// loadedID is the handle id of a load answer's "loaded" member.
func loadedID(v json.RawMessage) (int64, bool) {
	var l struct {
		Handle *int64 `json:"handle"`
	}
	if json.Unmarshal(v, &l) != nil || l.Handle == nil {
		return 0, false
	}
	return *l.Handle, true
}

// StartStream starts a routed stream session through the handle: first is its first line without
// "config" ({"deployment", "request", "state"}). In-process the line names the handle; the exec
// `app stream` process reads the config inline, as the handle was loaded with it.
func (h *Handle) StartStream(first map[string]any) (*Stream, string, error) {
	h.c.trace("stream_h")
	b, err := h.c.b.openStream()
	if err != nil {
		return nil, "", err
	}
	s := &Stream{b: b}
	if h.c.Mode() == "lib" {
		first["handle"] = h.ID
	} else {
		first["config"] = h.Config
		if h.edge != nil {
			first["edge_config"] = h.edge
		}
	}
	line, err := json.Marshal(first)
	if err != nil {
		s.Close()
		return nil, "", err
	}
	out, err := s.StepRaw(line)
	if err != nil {
		s.Close()
		return nil, "", err
	}
	return s, out, nil
}

// ---------------------------------------------------------------- exec: the session process

// execSession is one `app session` process shared by every registry call of an exec core, one line
// at a time.
//
// The process can end (an OOM kill, a crash): the next call starts a new one, whose registry is
// empty and numbers its handles from 0 again. So each start is a new generation, and every
// handle loaded and not unloaded (live) is loaded into the new process, in load order, before
// the process answers anything else. A handle names itself to the process
// by its id in that generation (sid), set by its own load answer there: no id of an older
// process reaches a newer one, a handle is answered with its own config only, and unloading a
// handle of a process that ended sends nothing to the new one. A registry call cut by the
// process's end is run once more in the new process (the core keeps no state of a call).
type execSession struct {
	mu  sync.Mutex
	cmd *exec.Cmd
	in  io.WriteCloser
	out *bufio.Reader
	// gen counts the starts of the process.
	gen int64
	// live are the handles loaded and not unloaded, in load order.
	live []*Handle
	// hook (tests) sees every line written to the process, with the process's generation and
	// the line it answered ("" when it ended).
	hook func(gen int64, line []byte, answer string)
}

// errSessionEnded marks a call cut by the end of the `app session` process.
var errSessionEnded = errors.New("the core session process ended")

func (s *execSession) start(path string) error {
	cmd := exec.Command(path, "session")
	in, err := cmd.StdinPipe()
	if err != nil {
		return err
	}
	outp, err := cmd.StdoutPipe()
	if err != nil {
		return err
	}
	if err := cmd.Start(); err != nil {
		return err
	}
	s.cmd, s.in, s.out = cmd, in, bufio.NewReaderSize(outp, 1<<20)
	return nil
}

// ensure starts a process when none runs (the lock held): a new generation, into which every live
// handle is loaded again. A handle the new process refuses is lost: its calls answer
// unknown_handle. When the new process ends during the reloads, the handles not reloaded stay
// live, for the next start.
func (s *execSession) ensure(path string) error {
	if s.cmd != nil {
		return nil
	}
	if err := s.start(path); err != nil {
		return err
	}
	s.gen++
	keep := s.live[:0]
	for i, h := range s.live {
		err := s.reload(h)
		if errors.Is(err, errSessionEnded) {
			keep = append(keep, s.live[i:]...)
			s.live = keep
			return err
		}
		if err != nil {
			h.lost = true
			continue
		}
		keep = append(keep, h)
	}
	s.live = keep
	return nil
}

// reload loads h into the running process (the lock held) and keeps its id there.
func (s *execSession) reload(h *Handle) error {
	in := map[string]any{"config": h.Config}
	if h.billing != nil {
		in["billing"] = h.billing
	}
	if h.edge != nil {
		in["edge"] = h.edge
	}
	b, err := json.Marshal(in)
	if err != nil {
		return err
	}
	out, err := s.callLocked("load", b)
	if err != nil {
		return err
	}
	var a map[string]json.RawMessage
	if json.Unmarshal([]byte(out), &a) != nil {
		return fmt.Errorf("core load: answer %s", out)
	}
	id, ok := loadedID(a["loaded"])
	if !ok {
		return fmt.Errorf("core load: answer %s", out)
	}
	h.gen, h.sid = s.gen, id
	return nil
}

// handleCall runs a registry command of h (load, unload, *_h) in the running process, with the
// handle's id there; a call cut by the end of the process runs once more in a new one.
func (s *execSession) handleCall(path string, h *Handle, cmd string, in map[string]any) (string, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if cmd == "unload" {
		for i, x := range s.live {
			if x == h {
				s.live = append(s.live[:i:i], s.live[i+1:]...)
				break
			}
		}
		if s.cmd == nil || h.gen != s.gen || h.lost {
			return "{\"unloaded\":true}\n", nil // the process that held it ended, and its registry with it
		}
		in["handle"] = h.sid
		b, err := json.Marshal(in)
		if err != nil {
			return "", err
		}
		out, err := s.callLocked(cmd, b)
		if errors.Is(err, errSessionEnded) {
			return "{\"unloaded\":true}\n", nil
		}
		return out, err
	}
	var out string
	var err error
	for try := 0; try < 2; try++ {
		if err = s.ensure(path); err != nil {
			if errors.Is(err, errSessionEnded) {
				continue
			}
			return "", err
		}
		out, err = s.handleOnce(h, cmd, in)
		if !errors.Is(err, errSessionEnded) {
			break
		}
	}
	return out, err
}

// handleOnce is one try of handleCall in the running process (the lock held).
func (s *execSession) handleOnce(h *Handle, cmd string, in map[string]any) (string, error) {
	if cmd != "load" {
		if h.lost {
			return "{\"unknown_handle\":true}\n", nil
		}
		if h.gen != s.gen {
			if err := s.reload(h); err != nil {
				return "", err
			}
		}
		in["handle"] = h.sid
	}
	b, err := json.Marshal(in)
	if err != nil {
		return "", err
	}
	out, err := s.callLocked(cmd, b)
	if err != nil || cmd != "load" {
		return out, err
	}
	var a map[string]json.RawMessage
	if json.Unmarshal([]byte(out), &a) == nil {
		if id, ok := loadedID(a["loaded"]); ok {
			h.gen, h.sid, h.ID = s.gen, id, s.gen<<32|id
			s.live = append(s.live, h)
		}
	}
	return out, nil
}

// line writes one session line and reads the line it answers (with its newline).
func (s *execSession) line(path string, line []byte) (string, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if err := s.ensure(path); err != nil {
		return "", err
	}
	return s.lineLocked(line)
}

// lineLocked writes one line to the running process and reads its answer (the lock held). When the
// process ended, it is stopped, and the error is errSessionEnded.
func (s *execSession) lineLocked(line []byte) (string, error) {
	l, err := s.writeRead(line)
	if s.hook != nil {
		s.hook(s.gen, line, l)
	}
	if err != nil {
		s.stop()
		return "", fmt.Errorf("core session: %w: %v", errSessionEnded, err)
	}
	return l, nil
}

func (s *execSession) writeRead(line []byte) (string, error) {
	if _, err := s.in.Write(append(append([]byte{}, line...), '\n')); err != nil {
		return "", err
	}
	return s.out.ReadString('\n')
}

func (s *execSession) stop() {
	s.in.Close()
	s.cmd.Wait()
	s.cmd = nil
}

// sessionLineOf is cmd and input as one session line.
func sessionLineOf(cmd string, input []byte) []byte {
	var b bytes.Buffer
	if json.Compact(&b, input) != nil {
		// Not JSON: neither is the line, as in the library, which answers {"usage_error":"not JSON"}.
		b.Reset()
		b.Write(bytes.ReplaceAll(bytes.ReplaceAll(input, []byte("\n"), []byte(" ")), []byte("\r"), []byte(" ")))
	}
	c, _ := json.Marshal(cmd)
	return append(append(append(append([]byte(`{"cmd":`), c...), `,"input":`...), b.Bytes()...), '}')
}

// answerOf reads a session answer line back as Call answers it: a JSON string line is the string
// the plain command prints, any other line is itself.
func answerOf(l string) (string, error) {
	l = strings.TrimSuffix(l, "\n")
	if strings.HasPrefix(l, `"`) {
		var t string
		if err := json.Unmarshal([]byte(l), &t); err != nil {
			return "", fmt.Errorf("core session: %v", err)
		}
		return t + "\n", nil
	}
	return l + "\n", nil
}

// call sends cmd and input as one session line and reads its answer back as Call answers it (raw
// input: a handle id in it is passed as it is).
func (s *execSession) call(path, cmd string, input []byte) (string, error) {
	l, err := s.line(path, sessionLineOf(cmd, input))
	if err != nil {
		return "", err
	}
	return answerOf(l)
}

// callLocked is call in the running process, the lock held.
func (s *execSession) callLocked(cmd string, input []byte) (string, error) {
	l, err := s.lineLocked(sessionLineOf(cmd, input))
	if err != nil {
		return "", err
	}
	return answerOf(l)
}

func (b *execBackend) sessionLine(line []byte) (string, error) { return b.sess.line(b.path, line) }
