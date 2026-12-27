package gateway

import (
	"context"
	"errors"
	"log/slog"
	"net/http"
	"net/http/pprof"
	"os"
	"runtime"
	"strconv"
	"time"

	"github.com/SPLOX-HQ/provant/internal/metrics"
)

// ---------------------------------------------------------------- status of an answer

// statusWriter remembers the status written (and keeps http.Flusher for streams).
type statusWriter struct {
	http.ResponseWriter
	status int
	wrote  bool
}

func (w *statusWriter) WriteHeader(code int) {
	if !w.wrote {
		w.status, w.wrote = code, true
	}
	w.ResponseWriter.WriteHeader(code)
}

func (w *statusWriter) Write(b []byte) (int, error) {
	if !w.wrote {
		w.status, w.wrote = 200, true
	}
	return w.ResponseWriter.Write(b)
}

func (w *statusWriter) Flush() {
	if f, ok := w.ResponseWriter.(http.Flusher); ok {
		f.Flush()
	}
}

func (w *statusWriter) Unwrap() http.ResponseWriter { return w.ResponseWriter }

func (w *statusWriter) code() int {
	if !w.wrote {
		return 200
	}
	return w.status
}

// ---------------------------------------------------------------- body size

// limitBody caps every request body at limits.max_body_bytes: reading past it fails, and the
// handlers answer 413.
func (s *Server) limitBody(h http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		max := s.state().limits.MaxBodyBytes
		if r.ContentLength > max {
			metrics.RateLimited.WithLabelValues("body").Inc()
			s.shaped(func(w http.ResponseWriter, _ *http.Request) {
				jsonErr(w, 413, "request_too_large", "request body larger than "+strconv.FormatInt(max, 10)+" bytes")
			})(w, r)
			return
		}
		if r.Body != nil {
			r.Body = http.MaxBytesReader(w, r.Body, max)
		}
		h.ServeHTTP(w, r)
	})
}

func tooLarge(err error) bool {
	var mb *http.MaxBytesError
	return errors.As(err, &mb)
}

// ---------------------------------------------------------------- health, readiness, metrics

// readyz answers 200 when the database answers, a handle is loaded and the core answers a call,
// and the process is not stopping; else 503 with what failed. Unauthenticated: it says nothing
// but those words.
func (s *Server) readyz(w http.ResponseWriter, r *http.Request) {
	ctx, cancel := context.WithTimeout(r.Context(), 2*time.Second)
	defer cancel()
	checks := map[string]string{"db": "ok", "handle": "ok", "core": "ok"}
	ok := true
	if err := s.Store.Ping(ctx); err != nil {
		checks["db"], ok = "unreachable", false
	}
	ns := s.state()
	if ns == nil || ns.h == nil || ns.h.Unloaded() {
		checks["handle"], ok = "not loaded", false
	}
	if out, err := s.Core.Run("window_of", map[string]any{"kind": "calendar_day", "now": 0}); err != nil || out == "" {
		checks["core"], ok = "not answering", false
	}
	if s.Draining() {
		checks["stopping"], ok = "draining", false
	}
	code := 200
	if !ok {
		code = 503
	}
	writeJSON(w, code, map[string]any{"ready": ok, "checks": checks})
}

// metricsAuthed is /metrics on the gateway's own listener: an admin token with the metrics or
// read scope. (PROVANT_METRICS_LISTEN serves it without a token on a separate address.)
func (s *Server) metricsAuthed(w http.ResponseWriter, r *http.Request) {
	l := s.state().limits
	addr, now := clientAddr(r), time.Now()
	if s.guard.blocked(addr, now) {
		tooMany(w, "auth_failures", "too many failed authentications from this address; try again later", l.AuthFailBlockSecs)
		return
	}
	t := s.authenticate(r)
	if t == nil {
		metrics.AuthFailures.WithLabelValues("metrics").Inc()
		s.guard.failed(addr, l, now)
		jsonErr(w, 401, "authentication", "a token with the metrics or read scope is required")
		return
	}
	if !t.can("metrics") && !t.can("read") {
		jsonErr(w, 403, "permission", "this token has no metrics or read scope")
		return
	}
	metrics.Handler().ServeHTTP(w, r)
}

// MetricsHandler is /metrics without authentication, for a separate listener; with
// PROVANT_PPROF=1 also Go's /debug/pprof/ (profiles carry no request content, but keep that
// listener private).
func MetricsHandler() http.Handler {
	mux := http.NewServeMux()
	mux.Handle("GET /metrics", metrics.Handler())
	if os.Getenv("PROVANT_PPROF") == "1" {
		// Block and mutex profiles (/debug/pprof/block, /debug/pprof/mutex) are off until
		// /debug/profile-rates?on=1 turns them on (every blocking event of 10 µs or more, one mutex
		// contention in 10) and ?on=0 off again: recording them costs every request, so the load
		// test turns them on only while it takes a profile.
		mux.HandleFunc("/debug/profile-rates", func(w http.ResponseWriter, r *http.Request) {
			if r.URL.Query().Get("on") == "1" {
				runtime.SetBlockProfileRate(10000)
				runtime.SetMutexProfileFraction(10)
			} else {
				runtime.SetBlockProfileRate(0)
				runtime.SetMutexProfileFraction(0)
			}
		})
		mux.HandleFunc("/debug/pprof/", pprof.Index)
		mux.HandleFunc("/debug/pprof/profile", pprof.Profile)
		mux.HandleFunc("/debug/pprof/symbol", pprof.Symbol)
		mux.HandleFunc("/debug/pprof/trace", pprof.Trace)
	}
	return mux
}

// ---------------------------------------------------------------- one log line per request

// reqLog is what the request's log line and metrics say: never the prompt, never a key.
type reqLog struct {
	start           time.Time
	requestID       string
	clientRequestID string
	user            string
	route           string
	deployment      string
	stream          bool
	attempts        int
	upstream        time.Duration
	refusal         string
	cost            string
	charge          string
	unit            string
	chargeErr       string
	// estimated are the parts of the charge the core estimated ("input", "output",
	// "input,output"; empty when the provider's counts were used).
	estimated string
	// streamEnd is why a streamed answer ended ("clean", "cut", "too_large"; "" when not streamed
	// or when it failed before content).
	streamEnd string
	// gone: the client left before the answer began.
	gone bool
}

// routeLabel is the route as a metric label: a config route name, else "other".
func (s *Server) routeLabel(route string) string {
	if s.state().routes[route] {
		return route
	}
	return "other"
}

// finish writes the request's log line and its metrics.
func (s *Server) finish(sw *statusWriter, l *reqLog) {
	total := time.Since(l.start)
	over := total - l.upstream
	if over < 0 {
		over = 0
	}
	status := sw.code()
	if l.gone {
		status = 499 // nobody read the answer
	}
	metrics.Requests.WithLabelValues(s.routeLabel(l.route), l.deployment, strconv.Itoa(status)).Inc()
	if l.upstream > 0 {
		metrics.Overhead.WithLabelValues(strconv.FormatBool(l.stream)).Observe(over.Seconds())
	}
	if l.refusal != "" {
		metrics.Refusals.WithLabelValues(l.refusal).Inc()
	}
	level := slog.LevelInfo
	if status >= 500 {
		level = slog.LevelError
	}
	attrs := []slog.Attr{slog.String("request_id", l.requestID), slog.String("client_request_id", l.clientRequestID), slog.String("user", l.user),
		slog.String("route", l.route), slog.String("deployment", l.deployment), slog.Int("status", status),
		slog.Bool("stream", l.stream), slog.Int("attempts", l.attempts),
		slog.Int64("duration_ms", total.Milliseconds()), slog.Int64("upstream_ms", l.upstream.Milliseconds()),
		slog.Float64("overhead_ms", float64(over.Microseconds())/1000)}
	if l.refusal != "" {
		attrs = append(attrs, slog.String("refusal", l.refusal))
	}
	if l.charge != "" {
		attrs = append(attrs, slog.String("cost_usd", l.cost), slog.String("charge", l.charge), slog.String("unit", l.unit))
		if l.estimated != "" {
			attrs = append(attrs, slog.String("estimated_parts", l.estimated))
		}
	}
	if l.streamEnd != "" {
		attrs = append(attrs, slog.String("stream_end", l.streamEnd))
	}
	if l.chargeErr != "" {
		attrs = append(attrs, slog.String("charge_error", l.chargeErr))
	}
	slog.LogAttrs(context.Background(), level, "request", attrs...)
}
