package gateway

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"io"
	"log/slog"
	"net/http"
	"net/url"
	"strings"
	"time"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/metrics"
)

// The public edge is the core's (core/Impl/Edge): what a client reads of a provider's answer, of
// its stream and of its failures. The host names what happened on the wire, writes the pieces it
// is given and seals those it is told to seal. It never writes a provider's bytes of its own accord.

// piece is a text for the client, or a value to seal: [key, what it is bound to, value].
type piece struct{ text, key, aad, plain string }

func (p *piece) UnmarshalJSON(b []byte) error {
	if b[0] == '"' {
		return json.Unmarshal(b, &p.text)
	}
	var s [3]string
	err := json.Unmarshal(b, &s)
	p.key, p.aad, p.plain = s[0], s[1], s[2]
	return err
}

// lost is what the core tells of an attempt that gave the client nothing.
type lost struct {
	Class   string `json:"class"`
	Message string `json:"message"`
	Code    string `json:"code"`
	Seen    int    `json:"seen"`
	Status  int    `json:"status"`
	Counts  *bool  `json:"counts"` // against the deployment's health; nil: it tells nothing of it
	Named   string `json:"named"`  // the provider's own type and code of its error, for the log
}

// savedTurn is what the core gives to store of a conversation the gateway keeps.
type savedTurn struct {
	Answer object
	Block  json.RawMessage
}

// edge names the call to the core. t is nil when no target is in question.
func (c *call) edge(t *target) map[string]any {
	kind, id := "chat", "chatcmpl-"+c.requestID
	if c.kind == "responses" {
		kind, id = "responses", "resp_"+c.requestID
	}
	if c.history != nil && c.history.row.ID != "" {
		id = c.history.row.ID
	}
	return map[string]any{"kind": kind, "route": c.route, "request_id": c.requestID, "id": id,
		"guarded": c.principal != nil, "native": t != nil && t.native != nil, "quiet": c.history != nil}
}

// echoing is edge for an answer that goes on as the target wrote it: what it repeats of the request, the
// client reads from its own.
func (c *call) echoing(t *target, passes bool) map[string]any {
	in := c.edge(t)
	if passes && c.kind == "responses" {
		echo := map[string]any{}
		for _, k := range []string{"tools", "tool_choice", "text"} {
			if v := c.raw[k]; v != nil {
				echo[k] = v
			}
		}
		in["echo"] = echo
	}
	return in
}

// send writes the core's pieces.
func (c *call) send(w io.Writer, t *target, ps []piece) error {
	for _, p := range ps {
		text := p.text
		switch p.key {
		case "route":
			text = c.routeSealer().seal(p.aad, p.plain, false)
		case "native", "handle":
			text = t.native.seal(p.aad, p.plain, p.key == "handle")
		}
		if _, err := io.WriteString(w, text); err != nil {
			return err
		}
	}
	return nil
}

func hide(h http.Header, names []string) {
	for _, k := range names {
		h.Del(k)
	}
}

// ---------------------------------------------------------------- requests

// sealedValue is a value the core asks the host to open: [key, what it is bound to, text].
type sealedValue [3]string

// open opens what the core asks for, each to its plain text or to null.
func (c *call) open(t *target, vs []sealedValue) []*string {
	out := make([]*string, len(vs))
	for i, v := range vs {
		var by *sealer
		if v[0] == "native" {
			by = t.native
		} else {
			by = c.routeSealer()
		}
		if plain, ok := by.open(v[1], v[2]); ok {
			out[i] = &plain
		}
	}
	return out
}

func writeReply(w http.ResponseWriter, r *coreReply) {
	w.Header().Set("content-type", "application/json")
	w.WriteHeader(r.Status)
	w.Write(r.Body)
}

// arrives asks the core whether a request of a caller authorized outside the gateway goes on. It is
// told the request's own members, an array or an object as null, and the names of the headers.
func (s *Server) arrives(w http.ResponseWriter, c *call, r *http.Request, raw []byte) bool {
	own := make(map[string]any, len(c.req))
	for k, v := range c.req {
		switch v.(type) {
		case map[string]any, []any:
			v = nil
		}
		own[k] = v
	}
	headers := []string{}
	for k, vs := range r.Header {
		for range vs {
			headers = append(headers, strings.ToLower(k))
		}
	}
	var a struct{ Refused *coreReply }
	if err := s.Core.RunJSON("caller", map[string]any{"kind": c.kind, "known": c.ns.routes[c.route],
		"clear": replayJSON(raw), "headers": headers, "members": own}, &a); err != nil {
		s.internalErr(w, c.requestID, "reading the request failed", err)
		return false
	}
	if a.Refused != nil {
		writeReply(w, a.Refused)
	}
	return a.Refused == nil
}

// read has the core read the client's request: the sealed state of a caller authorized outside the
// gateway is opened, and a Responses request gets its chat form (c.req; c.raw keeps the client's).
// A request without one is routed by c.view, and c.readErr is why it has none.
func (s *Server) read(w http.ResponseWriter, c *call) bool {
	responses := c.kind == "responses"
	if !responses && c.principal == nil {
		return true
	}
	type answer struct {
		Open                   []sealedValue
		Refused, Error         *coreReply
		Raw, Chat, View, Hints map[string]any
		Portable               bool
	}
	in := map[string]any{"request": c.req, "responses": responses, "guarded": c.principal != nil}
	var a answer
	err := s.Core.RunJSON("read", in, &a)
	if err == nil && a.Open != nil {
		in["opened"] = c.open(nil, a.Open)
		a = answer{}
		err = s.Core.RunJSON("read", in, &a)
	}
	switch {
	case err != nil:
		s.internalErr(w, c.requestID, "reading the request failed", err)
		return false
	case a.Refused != nil:
		writeReply(w, a.Refused)
		return false
	case a.Raw != nil:
		c.req = a.Raw
	}
	if responses {
		c.raw, c.hints, c.portable = c.req, a.Hints, a.Portable
		if a.Chat != nil {
			c.req = a.Chat
		} else {
			c.readErr, c.view = a.Error, a.View
		}
	}
	return true
}

// prepare has the core write what t is sent: "<path>\n<body>", or the client's answer when nothing
// is, "<status>\n<body>". passes: the target's answer goes back as it wrote it, not translated.
func (s *Server) prepare(c *call, t *target, streaming bool) (out string, passes bool, err error) {
	if c.kind == "embeddings" {
		out, err = s.embeddingsRouted(c, t)
		return out, true, err
	}
	way := struct{ Way string }{"translate"}
	if c.kind == "responses" {
		if err := c.ns.h.RunJSON("way_h", map[string]any{"call": c.edge(t), "deployment": t.Deployment,
			"kept": c.history != nil, "readable": c.readErr == nil, "portable": c.portable}, &way); err != nil {
			return "", false, err
		}
	}
	passes = way.Way != "translate"
	in := c.stamped(map[string]any{"way": way.Way, "deployment": t.Deployment, "request": c.req, "hints": c.hints,
		"streamed": streaming, "state": t.State})
	if passes {
		in["request"] = c.raw
	} else if c.readErr != nil {
		in["error"] = c.readErr
	}
	if way.Way == "native" {
		if err := c.pinNative(t); err != nil {
			return "", false, err
		}
	}
	if p := c.principal; p != nil {
		in["who"] = map[string]any{"user": p.User, "account": p.Account, "attributes": p.Attributes}
	}
	in["call"] = c.edge(t)
	out, err = c.ns.h.Run("send_h", in)
	if err == nil && strings.HasPrefix(out, `{"open":`) {
		var a struct{ Open []sealedValue }
		if err := json.Unmarshal([]byte(out), &a); err != nil {
			return "", false, err
		}
		in["opened"] = c.open(t, a.Open)
		out, err = c.ns.h.Run("send_h", in)
	}
	return out, passes, err
}

// ---------------------------------------------------------------- attempts

// faultOf names an error of the provider call (reading: of reading its answer). ctx is the request's:
// it ends when the client leaves.
func faultOf(ctx context.Context, err error, reading bool) string {
	var ue *upstreamError
	switch {
	case ctx.Err() != nil:
		return "gone"
	case errors.As(err, &ue):
		return "unauthorized"
	case errors.Is(err, errTooLarge):
		return "too_large"
	case isDeadline(err):
		return "timeout"
	case reading:
		return "reset"
	}
	return "unreachable"
}

// fault is the core's reading of a failed attempt. The error itself, which may name the provider's
// URL, goes to the log only.
func (s *Server) fault(c *call, t *target, status int, fault string, body []byte, why error) (*lost, error) {
	if why != nil {
		slog.Warn("provider call failed", "request_id", c.requestID, "deployment", t.Deployment, "fault", fault, "err", why)
	}
	f := new(lost)
	return f, c.ns.h.RunJSON("fault_h", map[string]any{"call": c.edge(t), "status": status, "fault": fault, "body": string(body)}, f)
}

// fail records an attempt that gave the client nothing and hands it back to the router.
func (s *Server) fail(c *call, t *target, f *lost, hdr http.Header, took time.Duration, mode string) (map[string]any, bool) {
	c.log.upstream += took
	var ra int64
	if hdr != nil {
		ra = s.providerRetryAfter(c, f.Seen, hdr)
	}
	outcome := "gone"
	if c.log.gone = f.Counts == nil; c.log.gone {
		c.left = !s.cutting.Load()
	} else {
		outcome = "error"
		s.record(t.Deployment, *f.Counts, ra, took.Milliseconds())
		metrics.UpstreamErrors.WithLabelValues(t.Deployment, f.Class).Inc()
	}
	metrics.Upstream.WithLabelValues(t.Deployment, mode, outcome).Observe(took.Seconds())
	slog.Warn("attempt failed", "request_id", c.requestID, "route", c.route, "deployment", t.Deployment, "mode", mode,
		"status", f.Seen, "class", f.Class, "code", f.Code, "provider_error", f.Named)
	c.lost = f
	return map[string]any{"deployment": t.Deployment, "class": f.Class, "message": f.Message}, false
}

// ---------------------------------------------------------------- whole answers

type wholeAnswer struct {
	Lost   *lost
	Status int
	Body   []piece
	Hide   []string
	Turn   *savedTurn
}

// answer is the provider's whole answer as the client may read it, or the failure it is. passes: it
// goes on as the target wrote it, not translated.
func (s *Server) answer(c *call, t *target, status int, body []byte, passes bool) (a wholeAnswer, err error) {
	in := c.stamped(map[string]any{"call": c.echoing(t, passes), "deployment": t.Deployment, "request": c.req, "state": t.State,
		"status": status, "body": string(body), "passes": passes, "keeps": c.keepsBlock(t, passes)})
	if passes && c.kind == "responses" {
		in["request"] = c.chatForm()
	}
	if c.history != nil {
		in["keep"] = c.history.keep()
	}
	return a, c.ns.h.RunJSON("answer_h", in, &a)
}

// ---------------------------------------------------------------- streams

// edgeStep is the core's answer to one line of a stream session.
type edgeStep struct {
	Out  []piece
	Hide []string
	Lost *lost
	Over string // clean, cut, too_large
	Why  string
	Turn *savedTurn
}

// openEdge opens a stream session with its public side.
func (s *Server) openEdge(c *call, t *target, passes bool) (*core.Stream, string, error) {
	edge := map[string]any{"call": c.echoing(t, passes), "passes": passes, "keeps": c.keepsBlock(t, passes),
		"cap": streamContentCap(), "line_cap": maxStreamLine()}
	if c.history != nil {
		edge["keep"] = c.history.keep()
	}
	req := c.req
	if passes {
		req = c.chatForm()
	}
	return c.ns.h.StartStream(c.stamped(map[string]any{"deployment": t.Deployment, "request": req, "state": t.State, "edge": edge}))
}

// edgeLine feeds one line to the session.
func edgeLine(cs *core.Stream, line map[string]any) (st edgeStep, err error) {
	b, err := json.Marshal(line)
	if err != nil {
		return st, err
	}
	out, err := cs.StepRaw(b)
	if err != nil {
		return st, err
	}
	d := json.NewDecoder(strings.NewReader(out))
	d.UseNumber()
	return st, d.Decode(&st)
}

// ---------------------------------------------------------------- failures

// routeFailed answers a request no target answered. status and body are the router's; unsure: the
// last attempt may have been carried out, so no other target is asked.
func (s *Server) routeFailed(w http.ResponseWriter, c *call, status int, body json.RawMessage, unsure bool, rows []map[string]any) {
	in := map[string]any{"call": c.edge(nil), "unsure": unsure}
	if c.lost != nil {
		in["last"] = c.lost
	}
	if !unsure {
		in["status"], in["body"] = status, body
	}
	var a struct {
		Status int
		Body   json.RawMessage
		Ruled  bool
		Hide   []string
	}
	if err := c.ns.h.RunJSON("failure_h", in, &a); err != nil {
		s.internalErr(w, c.requestID, "answering a failed route failed", err)
		return
	}
	if !a.Ruled {
		setRetryAfter(w, c.retryAfter(object{"status": a.Status, "attempts": c.retryAfters, "health": rows, "now": c.now}))
	}
	hide(w.Header(), a.Hide)
	settledError(w)
	w.Header().Set("Content-Type", "application/json")
	w.WriteHeader(a.Status)
	w.Write(append(a.Body, '\n'))
}

// settledError marks an error answer the core has written: shapeWriter passes it on as it is.
func settledError(w http.ResponseWriter) {
	for {
		if sw, ok := w.(*shapeWriter); ok {
			sw.settled = true
			return
		}
		u, ok := w.(interface{ Unwrap() http.ResponseWriter })
		if !ok {
			return
		}
		w = u.Unwrap()
	}
}

// unavailable is the error of a gateway whose core does not answer.
const unavailable = `{"error":{"message":"The gateway could not answer this request.","type":"server_error","param":null,"code":null,"provant":{"origin":"gateway"}}}`

// errorBody is an error answer's body in the one shape, without a text no client may read.
func (s *Server) errorBody(status int, body []byte) []byte {
	in := map[string]any{"status": status, "body": string(body)}
	var out string
	ns, err := s.acquire(context.Background())
	if err == nil {
		defer ns.release()
		out, err = ns.h.Run("error_h", in)
	} else {
		in["secrets"] = []string{s.AdminToken}
		out, err = s.Core.Run("error", in)
	}
	if err != nil {
		slog.Error("an error answer could not be written", "status", status, "err", err)
		out = unavailable
	}
	return append([]byte(out), '\n')
}

// edgeSection is what the core is loaded with for the public edge: the operator's hooks, and the
// texts no client may read, which are the secrets of the file and config (provider keys read from
// their secret files, app keys, the state and webhook secrets, the admin tokens) and every
// provider's base URL with its host, host:port and project.
func (s *Server) edgeSection(ns *state) map[string]any {
	secrets := []string{s.AdminToken, ns.stateSecret, ns.hookSecret}
	if ns.wallet != nil {
		secrets = append(secrets, ns.wallet.secret)
	}
	if ns.file.ExternalAuth != nil {
		v, _ := readSecretFile(ns.file.ExternalAuth.SecretFile)
		secrets = append(secrets, v)
	}
	for ref := range ns.file.Secrets {
		secrets = append(secrets, s.secret(ns, ref))
	}
	for k := range obj(ns.cfg["keys"]) {
		secrets = append(secrets, k)
	}
	for _, t := range ns.file.AdminTokens {
		secrets = append(secrets, t.Token)
		if t.TokenFile != "" {
			v, _ := readSecretFile(t.TokenFile)
			secrets = append(secrets, v)
		}
	}
	places := []string{}
	addURL := func(raw string) {
		if raw == "" {
			return
		}
		places = append(places, raw, strings.TrimRight(raw, "/"))
		u, err := url.Parse(raw)
		if err != nil || u.Host == "" {
			return
		}
		places = append(places, u.Host, u.Hostname())
		if p := u.Port(); p != "" {
			places = append(places, u.Hostname()+":"+p)
		}
		segs := strings.Split(u.Path, "/")
		for i := 0; i+1 < len(segs); i++ {
			if segs[i] == "projects" && segs[i+1] != "" {
				places = append(places, segs[i+1])
			}
		}
	}
	for _, p := range obj(ns.cfg["providers"]) {
		addURL(str(obj(p)["url"]))
		if pr := str(obj(p)["project"]); pr != "" {
			places = append(places, pr)
		}
	}
	for _, c := range ns.file.Cloud {
		addURL(c.BaseURL)
		addURL(c.TokenURL)
	}
	edge := map[string]any{"external": ns.authority != nil, "secrets": secrets, "places": places}
	if len(ns.file.Hooks) != 0 {
		edge["hooks"] = ns.file.Hooks
	}
	return edge
}

// checkHooks refuses a file whose hooks could be read in two ways.
func checkHooks(f *File, file []byte) error {
	if len(f.Hooks) == 0 {
		return nil
	}
	if len(f.Hooks) > 256<<10 || !replayJSON(file) {
		return errors.New("hooks: ambiguous or oversized configuration")
	}
	for key := range readObject(string(file)) {
		if key != "hooks" && strings.EqualFold(key, "hooks") {
			return errors.New("hooks: use the exact field name")
		}
	}
	if !bytes.HasPrefix(bytes.TrimSpace(f.Hooks), []byte("{")) {
		return errors.New("hooks: expected an object")
	}
	return nil
}
