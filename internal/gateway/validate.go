package gateway

import (
	"encoding/json"
	"net/http"
	"strings"
	"unicode/utf8"

	"github.com/SPLOX-HQ/provant/internal/core"
)

// Boundary checks: the core checks every value a request supplies that is stored in its ledger row
// (its command `fields`) before admission, so a request whose row could not be stored for a reason
// in the request itself is refused (400) before the upstream call: it never gets an answer that
// would then go uncharged, and it never fails a group-committed batch it shares with other requests.

// utf8Text is a value for the core: nil when it is not UTF-8, which JSON would hide.
func utf8Text(v string) any {
	if !utf8.ValidString(v) {
		return nil
	}
	return v
}

// fits asks the core whether each value may be a "value" (a stored one), a "label" (its name) or a
// "key_name".
func fits(engine *core.Core, kind string, values ...string) (bool, error) {
	vs := make([]any, len(values))
	for i, v := range values {
		vs[i] = utf8Text(v)
	}
	var a struct{ OK bool }
	err := engine.RunJSON("fields", object{"as": kind, "values": vs}, &a)
	return a.OK, err
}

// badField is a refusal of the boundary checks: 400 with the code naming the field.
type badField struct{ Code, Message, Param string }

func (b *badField) write(w http.ResponseWriter) {
	var param any
	if b.Param != "" {
		param = b.Param
	}
	writeJSON(w, 400, map[string]any{"error": map[string]any{"message": b.Message, "type": "invalid_request_error",
		"param": param, "code": b.Code, "provant": map[string]any{"origin": "gateway"}}})
}

// checkFields has the request-supplied values of a client request checked: its labels (the body's
// metadata and the X-Label-* headers), its user (the body's user and X-User-Id), X-Request-Id,
// Idempotency-Key and Responses tool flag types. nil: all are accepted. A request without a body
// (GET /v1/models) passes nil raw and req: its headers are checked.
func (s *Server) checkFields(r *http.Request, raw []byte, req map[string]any) (*badField, error) {
	in := object{"metadata": req["metadata"], "user": req["user"]}
	if _, ok := req["metadata"].(map[string]any); ok {
		in["metadata"] = bodyLabels(req)
	}
	// The decoder turns invalid UTF-8 into U+FFFD: the core is told of the fields' own bytes.
	var src struct {
		User     json.RawMessage `json:"user"`
		Metadata json.RawMessage `json:"metadata"`
	}
	if json.Unmarshal(raw, &src) == nil {
		garbled := []string{}
		if !utf8.Valid(src.Metadata) {
			garbled = append(garbled, "metadata")
		}
		if !utf8.Valid(src.User) {
			garbled = append(garbled, "user")
		}
		in["garbled"] = garbled
	}
	// Responses can pass through unchanged even if the core cannot translate the request
	// (e.g. it also includes built-in tools). Check the flag's JSON type on that boundary too.
	if r.URL.Path == "/v1/responses" {
		tools := []object{}
		for _, item := range arr(req["tools"]) {
			t := object{}
			for _, k := range []string{"type", "strict"} {
				if v, present := obj(item)[k]; present {
					t[k] = v
				}
			}
			tools = append(tools, t)
		}
		in["tools"] = tools
	}
	headers := [][2]any{}
	for k, vs := range r.Header {
		switch lk := strings.ToLower(k); {
		case strings.HasPrefix(lk, "x-label-"), lk == "x-user-id", lk == "x-request-id", lk == "idempotency-key":
			for _, v := range vs {
				headers = append(headers, [2]any{k, utf8Text(v)})
			}
		}
	}
	in["headers"] = headers
	bad := new(badField)
	if err := s.Core.RunJSON("fields", in, bad); err != nil || bad.Code == "" {
		return nil, err
	}
	return bad, nil
}
