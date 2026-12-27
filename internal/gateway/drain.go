package gateway

import (
	"net/http"
	"sync"
	"time"
)

// Graceful stop. On SIGTERM or SIGINT, cmd/provant stops accepting connections, sets the server
// draining (/readyz answers 503 on every listener still open), waits for the requests in flight for
// up to PROVANT_SHUTDOWN_TIMEOUT_S, waits for their handlers to return (a request cut at the
// deadline still finishes its charge), then calls Close: the exporters stop with their cursors
// consistent, the ledger writer commits what is queued and in flight, the webhook workers stop, and
// the store is closed.

// busy counts the requests in a handler.
type busy struct {
	mu   sync.Mutex
	n    int
	idle *sync.Cond
}

func (b *busy) enter() {
	b.mu.Lock()
	b.n++
	b.mu.Unlock()
}

func (b *busy) leave() {
	b.mu.Lock()
	b.n--
	if b.n == 0 && b.idle != nil {
		b.idle.Broadcast()
	}
	b.mu.Unlock()
}

// track counts every request of h while its handler runs.
func (s *Server) track(h http.Handler) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		s.busy.enter()
		defer s.busy.leave()
		h.ServeHTTP(w, r)
	})
}

// SetDraining marks the server as stopping: /readyz answers 503 from now on, on every listener.
func (s *Server) SetDraining() { s.draining.Store(true) }

// Draining tells whether SetDraining was called.
func (s *Server) Draining() bool { return s.draining.Load() }

// SetCutting is called just before the connections still open are closed: a request that ends from now
// on is ended by the server, not by its client.
func (s *Server) SetCutting() { s.cutting.Store(true) }

// InFlight is the number of requests in a handler now.
func (s *Server) InFlight() int {
	s.busy.mu.Lock()
	defer s.busy.mu.Unlock()
	return s.busy.n
}

// WaitIdle waits until no request is in a handler, for up to d: true when none is left.
func (s *Server) WaitIdle(d time.Duration) bool {
	done := make(chan struct{})
	go func() {
		s.busy.mu.Lock()
		if s.busy.idle == nil {
			s.busy.idle = sync.NewCond(&s.busy.mu)
		}
		for s.busy.n > 0 {
			s.busy.idle.Wait()
		}
		s.busy.mu.Unlock()
		close(done)
	}()
	select {
	case <-done:
		return true
	case <-time.After(d):
		return false
	}
}

// metricsWriteTimeout bounds the writing of one answer on the metrics listener (a scrape is
// written in well under a second).
const metricsWriteTimeout = 30 * time.Second

// MetricsServer is the listener of PROVANT_METRICS_LISTEN: the main listener's header limit and
// read-header, read and idle timeouts (limits.*), and a write timeout of 30 s. A client that drips
// its headers or its body is cut off, and an idle keep-alive connection is closed.
func (s *Server) MetricsServer(addr string) *http.Server {
	ms := s.HTTPServer(addr, s.MetricsHandler())
	ms.WriteTimeout = metricsWriteTimeout
	return ms
}

// MetricsHandler is the separate metrics listener (PROVANT_METRICS_LISTEN): /metrics without a
// token (and Go's /debug/pprof/ with PROVANT_PPROF=1), /healthz, and /readyz, which answers 503
// while the server drains.
func (s *Server) MetricsHandler() http.Handler {
	mux := http.NewServeMux()
	mux.Handle("/", MetricsHandler())
	mux.HandleFunc("GET /healthz", func(w http.ResponseWriter, r *http.Request) { w.Write([]byte("ok\n")) })
	mux.HandleFunc("GET /readyz", s.readyz)
	return mux
}
