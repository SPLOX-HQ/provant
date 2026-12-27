// provant: a self-hosted AI gateway that tells end users apart, limits and bills them. Every
// routing and money decision is made by the proved core; this program is its HTTP glue.
//
//	PROVANT_CONFIG             path of the config file (default /etc/provant/provant.json)
//	PROVANT_DB                 postgres://... or sqlite:/path/provant.db (default sqlite:provant.db)
//	PROVANT_DB_MAX_CONNS       Postgres pool size (default 20)
//	PROVANT_ADMIN_TOKEN        an admin token with every scope, id "admin" (or PROVANT_ADMIN_TOKEN_FILE,
//	                            read again at every reload and SIGHUP)
//	PROVANT_ADMIN_TOKENS_FILE  a JSON list of admin tokens {id, scopes, token|token_file|token_sha256},
//	                            read again at every reload (rotation without restart)
//	PROVANT_METRICS_TOKEN      a token with the metrics scope only, id "metrics"
//	PROVANT_LISTEN             listen address (overrides the config's "listen"; default :8096)
//	PROVANT_METRICS_LISTEN     a second listener serving GET /metrics without a token (e.g. 127.0.0.1:9096)
//	PROVANT_TLS_CERT/_KEY      PEM files: serve HTTPS (overrides the config's "tls")
//	PROVANT_LOG_LEVEL          debug | info (default) | warn | error
//	PROVANT_LOG_FORMAT         json (default) | text
//	PROVANT_TRUST_PROXY        1: the client address of rate limits is X-Forwarded-For's first
//	PROVANT_CORE               lib (the core linked into this binary, default) or exec (the core as separate processes)
//	PROVANT_CORE_BIN           the core binary of exec (default: the config's "app", else /usr/local/bin/provant-core)
//	PROVANT_MAX_STREAM_CONTENT_MB  the most content one stream forwards, in MiB (default 32, 0 = no cap)
//
// `provant help` lists the commands.
package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"log"
	"log/slog"
	"net/http"
	"os"
	"os/signal"
	"strings"
	"syscall"
	"time"

	"github.com/SPLOX-HQ/provant/internal/gateway"
	"github.com/SPLOX-HQ/provant/internal/metrics"
	"github.com/SPLOX-HQ/provant/internal/store"
)

const usage = `Usage:
  provant [config]          serve the gateway
  provant mcp [config]      the admin MCP server on stdin and stdout (JSON-RPC, one message per line)
  provant openapi [config]  print the OpenAPI 3.1 document as YAML
  provant migrate           apply the migrations to PROVANT_DB and print schema_version
  provant backup <file>     SQLite: a consistent copy of PROVANT_DB while it serves
  provant version           print the version
  provant help              print this text

The config file defaults to PROVANT_CONFIG, else /etc/provant/provant.json.
docs/OPERATIONS.md lists the environment variables.
`

func env(k, def string) string {
	if v := os.Getenv(k); v != "" {
		return v
	}
	return def
}

// setupLog makes log/slog (and the standard log package) write one JSON object per line to
// stderr at PROVANT_LOG_LEVEL.
func setupLog() {
	var level slog.Level
	if err := level.UnmarshalText([]byte(env("PROVANT_LOG_LEVEL", "info"))); err != nil {
		level = slog.LevelInfo
	}
	opts := &slog.HandlerOptions{Level: level}
	var h slog.Handler = slog.NewJSONHandler(os.Stderr, opts)
	if env("PROVANT_LOG_FORMAT", "json") == "text" {
		h = slog.NewTextHandler(os.Stderr, opts)
	}
	slog.SetDefault(slog.New(h))
}

func fatal(msg string, args ...any) {
	slog.Error(msg, args...)
	os.Exit(1)
}

func main() {
	setupLog()
	cfgPath := env("PROVANT_CONFIG", "/etc/provant/provant.json")
	args := os.Args[1:]
	cmd := "serve"
	if len(args) > 0 {
		switch args[0] {
		case "serve", "mcp", "openapi", "migrate", "backup":
			cmd, args = args[0], args[1:]
		case "version", "--version":
			fmt.Println("provant", gateway.Version)
			return
		case "help", "--help", "-h":
			fmt.Print(usage)
			return
		}
	}
	if len(args) > 1 || len(args) == 1 && strings.HasPrefix(args[0], "-") {
		fmt.Fprint(os.Stderr, "provant: unknown arguments: ", strings.Join(args, " "), "\n\n", usage)
		os.Exit(2)
	}
	store.MigrateLog = func(m store.Migration, took time.Duration) {
		slog.Info("migration applied", "version", m.Version, "name", m.Name, "took_ms", took.Milliseconds())
	}
	switch cmd {
	case "migrate":
		st, err := store.Open(env("PROVANT_DB", "sqlite:provant.db"))
		if err != nil {
			fatal("database", "err", err)
		}
		vs, err := st.SchemaVersion(context.Background())
		if err != nil {
			fatal("schema_version", "err", err)
		}
		json.NewEncoder(os.Stdout).Encode(map[string]any{"dialect": st.Dialect, "schema_version": vs})
		st.Close()
		return
	case "backup":
		if len(args) != 1 {
			fatal("usage: provant backup <file>")
		}
		st, err := store.Open(env("PROVANT_DB", "sqlite:provant.db"))
		if err != nil {
			fatal("database", "err", err)
		}
		if err := st.Backup(context.Background(), args[0]); err != nil {
			fatal("backup", "err", err)
		}
		st.Close()
		fmt.Println("backup written:", args[0])
		return
	}
	if len(args) > 0 {
		cfgPath = args[0]
	}
	if _, err := os.Stat(cfgPath); err != nil { // before the database is opened, which creates a SQLite file
		fatal("config refused", "config", cfgPath, "err", err)
	}
	// A setting with no safe reading stops the start, before anything is opened or listened on.
	if _, err := gateway.StreamContentCap(); err != nil {
		fatal("environment refused", "err", err)
	}
	// PROVANT_ADMIN_TOKEN_FILE, when set, wins over PROVANT_ADMIN_TOKEN; the gateway reads it at
	// start and at every reload (internal/gateway/security.go).
	token := os.Getenv("PROVANT_ADMIN_TOKEN")
	if token == "" && os.Getenv("PROVANT_ADMIN_TOKEN_FILE") == "" && os.Getenv("PROVANT_ADMIN_TOKENS_FILE") == "" {
		slog.Warn("no PROVANT_ADMIN_TOKEN, PROVANT_ADMIN_TOKEN_FILE nor PROVANT_ADMIN_TOKENS_FILE: only the config's admin_tokens open the admin API")
	}
	st, err := store.Open(env("PROVANT_DB", "sqlite:provant.db"))
	if err != nil {
		fatal("database", "err", err)
	}
	slog.Info("storage", "dialect", st.Dialect)
	metrics.RegisterDB(st.DB)
	srv, err := gateway.New(cfgPath, st, token, nil)
	if err != nil {
		fatal("config refused", "config", cfgPath, "err", err)
	}
	switch cmd {
	case "mcp":
		err := srv.ServeMCP(os.Stdin, os.Stdout)
		srv.Close()
		st.Close()
		if err != nil {
			log.Fatal(err)
		}
		return
	case "openapi":
		os.Stdout.Write(srv.OpenAPIYAML())
		srv.Close()
		st.Close()
		return
	}
	slog.Info("core: "+srv.Core.Mode(), "mode", srv.Core.Mode())
	exps, err := gateway.ExportersFromEnv()
	if err != nil {
		fatal("billing export", "err", err)
	}
	for _, c := range exps {
		x, err := srv.AddExporter(c)
		if err != nil {
			fatal("billing export", "err", err)
		}
		x.Start()
		slog.Info("billing export on", "exporter", c.Name, "batch", c.Batch, "interval_s", int(c.Interval/time.Second))
	}
	listen := os.Getenv("PROVANT_LISTEN")
	if listen == "" {
		listen = srv.Listen()
	}
	hs := srv.HTTPServer(listen, srv.Handler())
	var ms *http.Server
	if ml := os.Getenv("PROVANT_METRICS_LISTEN"); ml != "" {
		ms = srv.MetricsServer(ml)
		go func() {
			slog.Info("metrics listening", "addr", ml)
			if err := ms.ListenAndServe(); err != nil && !errors.Is(err, http.ErrServerClosed) {
				fatal("metrics listener", "err", err)
			}
		}()
	}
	// drained is closed once a SIGTERM or SIGINT drain is complete: main returns only then.
	drained := make(chan struct{})
	sig := make(chan os.Signal, 2)
	signal.Notify(sig, syscall.SIGHUP, syscall.SIGINT, syscall.SIGTERM)
	go func() {
		draining := false
		for s := range sig {
			if s == syscall.SIGHUP {
				if err := srv.Reload(); err != nil {
					slog.Error("reload refused, old config kept", "err", err)
				} else {
					slog.Info("config reloaded")
				}
				continue
			}
			if draining {
				slog.Warn("already draining: the signal is ignored", "signal", s.String())
				continue
			}
			draining = true
			go func() {
				drain(srv, st, hs, ms, s)
				close(drained)
			}()
		}
	}()
	cert, key := srv.TLSFiles()
	if c, k := os.Getenv("PROVANT_TLS_CERT"), os.Getenv("PROVANT_TLS_KEY"); c != "" || k != "" {
		cert, key = c, k
	}
	if cert != "" {
		slog.Info("provant listening (TLS)", "addr", listen)
		err = hs.ListenAndServeTLS(cert, key)
	} else {
		slog.Info("provant listening "+listen, "addr", listen)
		err = hs.ListenAndServe()
	}
	if err != nil && !errors.Is(err, http.ErrServerClosed) {
		fatal("listener", "err", err)
	}
	// The listener is closed: the drain goes on (requests in flight, the ledger, the webhooks,
	// the exporters, the store); the process exits 0 once it is complete.
	<-drained
	slog.Info("stopped")
}
