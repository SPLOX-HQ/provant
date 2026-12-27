package gateway

import (
	"context"
	"errors"
	"fmt"
	"io"
	"log/slog"
	"net"
	"net/http"
	"os"
	"strconv"
	"time"

	"github.com/SPLOX-HQ/provant/internal/envint"
	"github.com/SPLOX-HQ/provant/internal/metrics"
)

// maxUpstreamBody is the cap on a non-streamed provider answer, PROVANT_MAX_UPSTREAM_BODY_MB
// (default 64): a larger answer is an upstream failure, read no further.
func maxUpstreamBody() int64 {
	return int64(envint.Get("PROVANT_MAX_UPSTREAM_BODY_MB", 64, 1)) << 20
}

var errTooLarge = errors.New("upstream answer larger than PROVANT_MAX_UPSTREAM_BODY_MB")

// maxStreamLine is the stream line cap: the longest line of a provider's stream the gateway reads
// (PROVANT_MAX_STREAM_LINE_MB, default 16). A stream's lines are read one piece at a time and
// never kept whole, except the line being read; a line longer than this ends the attempt: before
// any content an upstream failure (upstream_body_too_large, the router may try the next target),
// after content the stream is cut and charged as any cut stream.
func maxStreamLine() int64 {
	return int64(envint.Get("PROVANT_MAX_STREAM_LINE_MB", 16, 1)) << 20
}

// readCapped reads a provider's answer up to max bytes: errTooLarge beyond.
func readCapped(r io.Reader, max int64) ([]byte, error) {
	b, err := io.ReadAll(io.LimitReader(r, max+1))
	if err == nil && int64(len(b)) > max {
		return nil, errTooLarge
	}
	return b, err
}

// A non-streaming generation can be silent until completion. Keep caller cancellation
// and transport safeguards (dial, TLS, keepalive), not a stream silence timer.
func attemptContext(ctx context.Context, lim Limits, maxSecs int) (context.Context, context.CancelFunc) {
	if lim.LivenessOnly {
		return context.WithCancel(ctx)
	}
	return context.WithTimeout(ctx, secs(maxSecs))
}

// Both streaming paths retain the first-byte and inter-byte watchdog even
// without a whole-stream deadline. Its cause distinguishes a timeout from a disconnect.
func streamContext(ctx context.Context, lim Limits) (context.Context, context.CancelFunc, *time.Timer) {
	sctx, cancelMax := attemptContext(ctx, lim, lim.StreamMaxSecs)
	sctx, cancel := context.WithCancelCause(sctx)
	watchdog := time.AfterFunc(secs(lim.UpstreamHeaderSecs), func() { cancel(context.DeadlineExceeded) })
	return sctx, func() { watchdog.Stop(); cancel(nil); cancelMax() }, watchdog
}

// deadlineOf is err marked as a deadline when ctx ended by one (its watchdog's or its own).
func deadlineOf(ctx context.Context, err error) error {
	if err != nil && errors.Is(context.Cause(ctx), context.DeadlineExceeded) && !isDeadline(err) {
		return fmt.Errorf("%w: %v", context.DeadlineExceeded, err)
	}
	return err
}

// isDeadline reports whether err is a deadline: the attempt's own timeout, or a network timeout.
func isDeadline(err error) bool {
	if errors.Is(err, context.DeadlineExceeded) || errors.Is(err, os.ErrDeadlineExceeded) {
		return true
	}
	var ne net.Error
	return errors.As(err, &ne) && ne.Timeout()
}

// unbilled records a stream whose answer reached the client and was not charged: one ERROR line
// (the request id, the deployment, the reason) and provant_unbilled_total{reason}.
func unbilled(c *call, t *target, reason string) {
	metrics.Unbilled.WithLabelValues(reason).Inc()
	slog.Error("stream not billed", "request_id", c.requestID, "deployment", t.Deployment, "reason", reason)
}

func (s *Server) nowUnix() int64 { return s.Now().Unix() }

// retryAfter asks the core how many seconds a client, or a deployment, waits after a failure (its
// command `retry_after_h`). 0: none, as when the core gives no answer.
func (c *call) retryAfter(failure object) int64 {
	var a struct{ Seconds int64 }
	if err := c.ns.h.RunJSON("retry_after_h", failure, &a); err != nil {
		slog.Error("retry_after failed", "request_id", c.requestID, "err", err)
		return 0
	}
	return a.Seconds
}

func setRetryAfter(w http.ResponseWriter, seconds int64) {
	if seconds > 0 {
		w.Header().Set("Retry-After", strconv.FormatInt(seconds, 10))
	}
}
