package gateway

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"log/slog"
	"net/http"
	"net/http/httptest"
	"net/url"
	"strings"
	"time"
)

// The admin MCP server: one tool per admin operation of the OpenAPI document. Read tools are
// marked read-only; mutating tools say so and are audited with actor "mcp". It speaks JSON-RPC 2.0
// over stdio (`provant mcp`, one message per line) and over streamable HTTP (POST /v1/admin/mcp
// with the admin bearer; each POST answers one JSON message).

const mcpProtocol = "2025-06-18"

type rpcMsg struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id,omitempty"`
	Method  string          `json:"method,omitempty"`
	Params  json.RawMessage `json:"params,omitempty"`
}

type rpcErr struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

// MCPTools lists the tools (tools/list's answer).
func (s *Server) MCPTools() []map[string]any {
	var tools []map[string]any
	for _, op := range s.adminOps() {
		if op.ID == "get_openapi" {
			continue
		}
		props := map[string]any{}
		var req []string
		for _, p := range op.Params {
			props[p.Name] = map[string]any{"type": "string", "description": p.Desc + " (" + p.In + ")"}
			if p.Required {
				req = append(req, p.Name)
			}
		}
		if op.Body != nil {
			props["body"] = op.Body
			req = append(req, "body")
		}
		schema := map[string]any{"type": "object", "properties": props}
		if req != nil {
			schema["required"] = req
		}
		desc := op.Summary + " [read-only] " + op.Method + " " + op.Path
		if op.Mutating {
			desc = op.Summary + " [MUTATING: changes gateway state; audited] " + op.Method + " " + op.Path
		}
		tools = append(tools, map[string]any{"name": op.ID, "title": op.Summary, "description": desc, "inputSchema": schema,
			"annotations": map[string]any{"readOnlyHint": !op.Mutating, "destructiveHint": op.Method == "DELETE",
				"idempotentHint": op.Method != "POST", "openWorldHint": false}})
	}
	return tools
}

// callTool runs one admin operation in-process as the actor: "mcp" over stdio, the admin token's
// over HTTP (audited as "mcp" with that token's id). The operation's scope is checked again by
// the admin guard.
func (s *Server) callTool(a *actor, name string, args map[string]any) (map[string]any, *rpcErr) {
	var op *adminOp
	ops := s.adminOps()
	for i := range ops {
		if ops[i].ID == name && name != "get_openapi" {
			op = &ops[i]
		}
	}
	if op == nil {
		return nil, &rpcErr{-32602, "unknown tool " + name}
	}
	path := op.Path
	q := url.Values{}
	for _, p := range op.Params {
		v, ok := args[p.Name]
		if !ok {
			if p.Required {
				return nil, &rpcErr{-32602, "missing argument " + p.Name}
			}
			continue
		}
		sv := argString(v)
		if p.In == "path" {
			path = strings.Replace(path, "{"+p.Name+"}", url.PathEscape(sv), 1)
		} else {
			q.Set(p.Name, sv)
		}
	}
	var body io.Reader
	if op.Body != nil {
		b, _ := json.Marshal(args["body"])
		body = bytes.NewReader(b)
	}
	target := path
	if len(q) > 0 {
		target += "?" + q.Encode()
	}
	r := httptest.NewRequest(op.Method, target, body)
	r = r.WithContext(withActor(r.Context(), a))
	r.Header.Set("content-type", "application/json")
	rec := httptest.NewRecorder()
	s.Handler().ServeHTTP(rec, r)
	text := rec.Body.String()
	res := map[string]any{"content": []any{map[string]any{"type": "text", "text": text}}, "isError": rec.Code >= 400}
	var sc any
	if op.Response == "json" && json.Unmarshal(rec.Body.Bytes(), &sc) == nil {
		if m, ok := sc.(map[string]any); ok {
			res["structuredContent"] = m
		}
	}
	return res, nil
}

func argString(v any) string {
	switch x := v.(type) {
	case string:
		return x
	case nil:
		return ""
	}
	b, _ := json.Marshal(v)
	return string(b)
}

// handleRPC answers one JSON-RPC message (nil: a notification, no answer).
func (s *Server) handleRPC(a *actor, m rpcMsg) any {
	reply := func(result any, e *rpcErr) any {
		if len(m.ID) == 0 {
			return nil
		}
		out := map[string]any{"jsonrpc": "2.0", "id": m.ID}
		if e != nil {
			out["error"] = e
		} else {
			out["result"] = result
		}
		return out
	}
	switch m.Method {
	case "initialize":
		return reply(map[string]any{"protocolVersion": mcpProtocol,
			"capabilities": map[string]any{"tools": map[string]any{"listChanged": false}},
			"serverInfo":   map[string]any{"name": "provant-admin", "version": Version},
			"instructions": "Tools of the Provant gateway's admin API. Tools marked MUTATING change state and are audited."}, nil)
	case "notifications/initialized", "notifications/cancelled":
		return nil
	case "ping":
		return reply(map[string]any{}, nil)
	case "tools/list":
		return reply(map[string]any{"tools": s.MCPTools()}, nil)
	case "tools/call":
		var p struct {
			Name      string         `json:"name"`
			Arguments map[string]any `json:"arguments"`
		}
		if json.Unmarshal(m.Params, &p) != nil {
			return reply(nil, &rpcErr{-32602, "params must be {name, arguments}"})
		}
		if p.Arguments == nil {
			p.Arguments = map[string]any{}
		}
		res, e := s.callTool(a, p.Name, p.Arguments)
		return reply(res, e)
	}
	return reply(nil, &rpcErr{-32601, "method not found: " + m.Method})
}

// ServeMCP runs the MCP server on a stream pair (stdio): one JSON-RPC message per line.
func (s *Server) ServeMCP(in io.Reader, out io.Writer) error {
	sc := bufio.NewScanner(in)
	sc.Buffer(make([]byte, 1<<20), 16<<20)
	enc := json.NewEncoder(out)
	for sc.Scan() {
		line := bytes.TrimSpace(sc.Bytes())
		if len(line) == 0 {
			continue
		}
		var m rpcMsg
		if err := json.Unmarshal(line, &m); err != nil {
			enc.Encode(map[string]any{"jsonrpc": "2.0", "id": nil, "error": rpcErr{-32700, "parse error"}})
			continue
		}
		if ans := s.handleRPC(mcpActor, m); ans != nil {
			if err := enc.Encode(ans); err != nil {
				return err
			}
		}
	}
	return sc.Err()
}

// mcpHTTP is the streamable HTTP transport: the admin bearer, one JSON-RPC message (or a batch)
// per POST, answered as JSON; a notification gets 202.
func (s *Server) mcpHTTP(w http.ResponseWriter, r *http.Request) {
	t := s.authAdmin(w, r, "mcp", "")
	if t == nil {
		return
	}
	if !t.can("read") && !t.can("write") {
		jsonErr(w, 403, "permission", "this admin token has no read or write scope")
		return
	}
	if !s.guard.allowAdmin(t.id, s.state().limits, time.Now()) {
		tooMany(w, "admin_rate", "admin API rate limit of this token reached", 1)
		return
	}
	a := tokenActor(t, "mcp")
	b, err := io.ReadAll(io.LimitReader(r.Body, 16<<20))
	if err != nil {
		jsonErr(w, 400, "invalid_request", err.Error())
		return
	}
	b = bytes.TrimSpace(b)
	w.Header().Set("Mcp-Session-Id", "stateless")
	if len(b) > 0 && b[0] == '[' {
		var ms []rpcMsg
		if json.Unmarshal(b, &ms) != nil {
			writeJSON(w, 400, map[string]any{"jsonrpc": "2.0", "id": nil, "error": rpcErr{-32700, "parse error"}})
			return
		}
		for _, m := range ms {
			if scope := s.mcpScope(m); scope != "" && !t.can(scope) {
				mcpRefused(w, scope)
				return
			}
		}
		var outs []any
		for _, m := range ms {
			if ans := s.handleRPC(a, m); ans != nil {
				outs = append(outs, ans)
			}
		}
		if outs == nil {
			w.WriteHeader(202)
			return
		}
		writeJSON(w, 200, outs)
		return
	}
	var m rpcMsg
	if json.Unmarshal(b, &m) != nil {
		writeJSON(w, 400, map[string]any{"jsonrpc": "2.0", "id": nil, "error": rpcErr{-32700, "parse error"}})
		return
	}
	if scope := s.mcpScope(m); scope != "" && !t.can(scope) {
		mcpRefused(w, scope)
		return
	}
	ans := s.handleRPC(a, m)
	if ans == nil {
		w.WriteHeader(202)
		return
	}
	writeJSON(w, 200, ans)
}

func mcpRefused(w http.ResponseWriter, scope string) {
	jsonErr(w, 403, "permission", "this admin token has no "+scope+" scope, and the called tool needs it")
}

// mcpScope is the scope a message needs: write for a tools/call of a mutating operation, read for
// one that reads, none for any other message.
func (s *Server) mcpScope(m rpcMsg) string {
	if m.Method != "tools/call" {
		return ""
	}
	var p struct {
		Name string `json:"name"`
	}
	json.Unmarshal(m.Params, &p)
	for _, op := range s.adminOps() {
		if op.ID == p.Name {
			if op.Mutating {
				return "write"
			}
			return "read"
		}
	}
	return "" // unknown tool: the call answers the error
}

func readAll(r *http.Request) ([]byte, error) {
	if r.Body == nil {
		return nil, nil
	}
	return io.ReadAll(io.LimitReader(r.Body, 16<<20))
}

func readCloser(b []byte) io.ReadCloser { return io.NopCloser(bytes.NewReader(b)) }

func logf(format string, args ...any) { slog.Warn(fmt.Sprintf(format, args...)) }
