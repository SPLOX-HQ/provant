package gateway

import (
	"encoding/json"
	"errors"
	"net/http"
	"regexp"
	"strconv"
	"strings"
	"time"
)

// /v1/responses (the OpenAI Responses API) runs the chat path (chatOn with kind "responses"): the
// same user, key, admit, router, attempts and charge. The core reads the client's Responses request
// into its chat request (responses_read); that chat request is what is admitted and routed. Which
// dialect the chosen target speaks is the core's answer too (dialect_of_h):
//   - a Responses target gets the client's body (model replaced), and its answer and every
//     streamed event are passed back as the target wrote them; the charge is the core's charge of
//     the target's response (for a stream, of its response.completed event). A conversation the
//     client keeps itself may go on at another provider: see portable.go;
//   - any other target gets the chat request translated by chat_routed_h; its answer comes back
//     through reply_routed_h and responses_reply (non-stream), or through a stream session opened
//     with "client": "responses", whose pieces are Responses events (response.created ...
//     response.completed). The charge is the core's charge of the provider's answer or stream,
//     recorded after the stream ended, as for chat.
// A request responses_read refuses (previous_response_id, a built-in tool, ...) can go only to a
// pass-through target: to any other it is answered 400 with the core's error body.

// embeddings answers /v1/embeddings on the chat path (chatOn with kind "embeddings"): the user
// and key limits are the core's admit_embeddings_h, the target its embeddings_routed_h (a model
// without embeddings is refused there, 400), the answer is passed through as the target wrote it,
// and the charge is the core's charge of it (input tokens only) through the ledger, as for chat.
func (s *Server) embeddings(w http.ResponseWriter, r *http.Request) {
	sw := &statusWriter{ResponseWriter: w}
	l := &reqLog{start: time.Now()}
	defer s.finish(sw, l)
	s.chatOn(sw, r, l, "embeddings")
}

// embeddingsRouted is embeddings_routed_h's answer for target t: "<path>\n<body>", or the core's
// refusal ("<status> <rule> at <member> (target ...)") as "<status>\n<OpenAI error body>" with the
// core's text as the message.
func (s *Server) embeddingsRouted(c *call, t *target) (string, error) {
	out, err := c.ns.h.Run("embeddings_routed_h", map[string]any{"deployment": t.Deployment, "request": c.req})
	if err != nil || strings.HasPrefix(out, "/") {
		return out, err
	}
	head, _, _ := strings.Cut(out, "\n")
	st, msg, _ := strings.Cut(head, " ")
	if _, err := strconv.Atoi(st); err != nil {
		return "", errors.New("translating the embeddings request: the core's answer was not understood")
	}
	param := ""
	if m := refusedMemberRe.FindStringSubmatch(msg); m != nil {
		param = m[1]
	}
	b, _ := json.Marshal(errBody("unsupported_feature", "unsupported_for_target", msg, param, nil))
	return st + "\n" + string(b), nil
}

// refusedMemberRe finds the member a refusal of the core names: "<rule> at <member> (target ...)".
var refusedMemberRe = regexp.MustCompile(` at (\S+) \(target `)

// embeddingsWhy answers why no target of the route serves an embeddings request, when the core
// names a reason: the target the route has for the request as a chat request (admit_h, the same
// input), and embeddings_routed_h's refusal for it (a model without embeddings, a member the
// target refuses). ok=false: no such reason; the core's routing failure stands.
func (s *Server) embeddingsWhy(c *call, q map[string]any, counters []map[string]any, balance any, requests, tokens int64) (string, bool) {
	var a admitAnswer
	if err := c.ns.h.RunJSON("admit_h", map[string]any{"route_query": q, "user": c.who.ref, "counters": counters,
		"balance": balance, "requests": requests, "tokens": tokens}, &a); err != nil || a.Admitted == nil {
		return "", false
	}
	d := a.Admitted.Decision
	t := d.Send
	if t == nil {
		t = d.Retry
	}
	if t == nil {
		return "", false
	}
	out, err := s.embeddingsRouted(c, t)
	if err != nil || strings.HasPrefix(out, "/") {
		return "", false
	}
	return out, true
}

// admitCmd is the core's admit command for the request's kind (through the handle).
func (c *call) admitCmd() string {
	if c.kind == "embeddings" {
		return "admit_embeddings_h"
	}
	return "admit_h"
}
