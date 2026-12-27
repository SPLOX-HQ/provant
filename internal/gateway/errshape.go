package gateway

import (
	"bytes"
	"net/http"
	"strings"
)

// Every error answer of status 400 or more to a client has one shape:
//
//	{"error": {"message": "...", "type": "...", "param": null, "code": null, "provant": {...}}}
//
// type is one of OpenAI's six, the gateway's own data goes under error.provant (the error's class,
// the origin, retryable, retry_after, ...), and no text in it names a secret or a provider's place.
// The core writes it (error_h) from what the handler wrote, unless the core wrote that itself for
// the call (routeFailed).

// errBody is an error made by provant, for the core to put in that shape: its class, code (empty:
// none), message, param (empty: none), and provant's own data (may be nil).
func errBody(typ, code, msg, param string, provant map[string]any) map[string]any {
	e := map[string]any{"message": msg, "type": typ, "code": code, "param": param}
	if provant != nil {
		e["provant"] = provant
	}
	return map[string]any{"error": e}
}

// shapeWriter holds an answer of status 400 or more and writes it in the one shape when the
// handler is done (finish); any other answer passes through as it is written (streams too).
type shapeWriter struct {
	http.ResponseWriter
	shape  func(status int, body []byte) []byte
	status int
	held   *bytes.Buffer
	// settled: the core wrote this error answer for this call (settledError).
	settled bool
}

func (w *shapeWriter) WriteHeader(code int) {
	if w.status != 0 {
		return
	}
	w.status = code
	if code >= 400 {
		w.held = new(bytes.Buffer)
		return
	}
	w.ResponseWriter.WriteHeader(code)
}

func (w *shapeWriter) Write(b []byte) (int, error) {
	if w.status == 0 {
		w.WriteHeader(200)
	}
	if w.held != nil {
		return w.held.Write(b)
	}
	return w.ResponseWriter.Write(b)
}

func (w *shapeWriter) Flush() {
	if w.held != nil {
		return
	}
	if f, ok := w.ResponseWriter.(http.Flusher); ok {
		f.Flush()
	}
}

func (w *shapeWriter) Unwrap() http.ResponseWriter { return w.ResponseWriter }

func (w *shapeWriter) finish() {
	if w.held == nil {
		return
	}
	body := w.held.Bytes()
	if !w.settled {
		body = w.shape(w.status, body)
	}
	h := w.Header()
	h.Del("Content-Length")
	h.Set("Content-Type", "application/json")
	w.ResponseWriter.WriteHeader(w.status)
	w.ResponseWriter.Write(body)
}

// shaped wraps a client endpoint: its error answers leave in the one shape, cleaned.
func (s *Server) shaped(h http.HandlerFunc) http.HandlerFunc {
	return func(w http.ResponseWriter, r *http.Request) {
		sw := &shapeWriter{ResponseWriter: w, shape: s.errorBody}
		defer sw.finish()
		h(sw, r)
	}
}

// notFound answers a path no route serves: a JSON 404 in the one shape.
func (s *Server) notFound(w http.ResponseWriter, r *http.Request) {
	writeJSON(w, 404, errBody("not_found", "unknown_path", "No route serves "+r.Method+" "+cleanPath(r.URL.Path)+".", "", nil))
}

// cleanPath is a request path as an error message may quote it: at most 200 bytes, no control
// characters.
func cleanPath(p string) string {
	if len(p) > 200 {
		p = p[:200]
	}
	return strings.Map(func(r rune) rune {
		if r < 0x20 || r == 0x7f {
			return -1
		}
		return r
	}, p)
}
