package main

import (
	"context"
	"log/slog"
	"net/http"
	"os"
	"time"

	"github.com/SPLOX-HQ/provant/internal/envint"
	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// drain stops the process on SIGTERM or SIGINT without losing a charge:
//
//  1. the listener stops accepting connections, and /readyz answers 503 on every listener still
//     open (the metrics listener stays open until the end);
//  2. the requests and streams in flight finish, for up to PROVANT_SHUTDOWN_TIMEOUT_S (default
//     120); what is still open then is cut (a cut stream that sent content is charged at its end,
//     by the core's estimate for what the provider did not report: see docs/OPERATIONS.md);
//  3. once every handler has returned (a request cut at the deadline still finishes its charge),
//     the gateway closes: the exporters stop with their cursors consistent, the ledger writer
//     commits what is queued and the batch in flight, the webhook workers stop;
//  4. the store is closed and the metrics listener stops.
//
// main returns, and the process exits 0, only after drain returns.
func drain(srv *gateway.Server, st *store.Store, hs, ms *http.Server, sig os.Signal) {
	timeout := time.Duration(envint.Get("PROVANT_SHUTDOWN_TIMEOUT_S", 120, 0)) * time.Second
	t0 := time.Now()
	srv.SetDraining()
	slog.Info("draining", "signal", sig.String(), "in_flight", srv.InFlight(), "timeout_s", int(timeout/time.Second))
	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	err := hs.Shutdown(ctx)
	cancel()
	if err != nil {
		slog.Warn("drain timeout: cutting the requests still in flight", "in_flight", srv.InFlight())
		srv.SetCutting()
		hs.Close()
	}
	if !srv.WaitIdle(60 * time.Second) {
		slog.Error("handlers still running 60 s after the cut", "in_flight", srv.InFlight())
	}
	srv.Close()
	st.Close()
	if ms != nil {
		mctx, mcancel := context.WithTimeout(context.Background(), 5*time.Second)
		ms.Shutdown(mctx)
		mcancel()
	}
	slog.Info("drained", "took_ms", time.Since(t0).Milliseconds())
}
