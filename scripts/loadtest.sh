#!/usr/bin/env bash
# The load and soak test of docs/LOAD.md: Postgres (a container on 127.0.0.1:8097), the mock
# upstream with realistic latency (non-stream 800 ms; streams: first event at 300 ms, 200 chunks
# over 5 s) on :8101, the gateway on :8100 with real billing (plans, 2000+ users, counters and
# ledger on Postgres), webhooks to cmd/loadtest's receiver on :8102, the metrics listener on
# :8103. On a shared machine LOAD_PORT_BASE=N moves them to N (Postgres), N+1 (the gateway), N+2
# (the mock), N+3 (the webhook receiver) and N+4 (metrics), and LOAD_NAME_PREFIX names the
# Postgres container (PREFIXload-pg). The gateway, the mock and the load tool run in one scope
# capped at LOAD_MEMORY_MAX (default 8G) and CPUQuota=600%; the run is stopped after LOAD_TIME_LIMIT
# (default 45m) whatever happens. The gateway runs with the shipped defaults: no PROVANT_*
# setting beyond the database, the admin token, the metrics listener and pprof; DB_CONNS,
# GW_PROCS and HEALTH_CACHE_MS set PROVANT_DB_MAX_CONNS, GOMAXPROCS and PROVANT_HEALTH_CACHE_MS
# only when given. The ramp runs RAMP_RUNS times (default 3): runs 1.. in tmp/load/ramp-N/, the
# last one with the other scenarios. Results: tmp/load/results.{json,md}, the gateway's log
# tmp/load/gateway.log; LOG_DIR=DIR keeps a compressed copy of all of it in DIR.
#
#   ./scripts/loadtest.sh                     every scenario (3 ramps, 2000 streams, 15-minute soak)
#   SCENARIO=soak SOAK=2m ./scripts/loadtest.sh
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$(pwd)
OUT="$ROOT/tmp/load"
if [ -n "${LOAD_PORT_BASE:-}" ]; then
  P_PG=$LOAD_PORT_BASE P_GW=$((LOAD_PORT_BASE + 1)) P_MOCK=$((LOAD_PORT_BASE + 2))
  P_HOOK=$((LOAD_PORT_BASE + 3)) P_METRICS=$((LOAD_PORT_BASE + 4))
else
  P_PG=8097 P_GW=8100 P_MOCK=8101 P_HOOK=8102 P_METRICS=8103
fi
PGC="${LOAD_NAME_PREFIX:-provant-}load-pg"
mkdir -p "$OUT"
[ -n "${NO_BUILD:-}" ] || ./scripts/build.sh
go build -o "$OUT/loadtest" ./cmd/loadtest

cleanup() {
  [ -n "${STATSPID:-}" ] && kill "$STATSPID" 2>/dev/null || true
  [ -n "${GWPID:-}" ] && kill "$GWPID" 2>/dev/null || true
  [ -n "${MOCKPID:-}" ] && kill "$MOCKPID" 2>/dev/null || true
  docker rm -f "$PGC" >/dev/null 2>&1 || true
}
trap cleanup EXIT

docker rm -f "$PGC" >/dev/null 2>&1 || true
docker run -d --name "$PGC" -e POSTGRES_PASSWORD=load -p 127.0.0.1:$P_PG:5432 postgres:16-alpine \
  -c max_connections=200 -c shared_buffers=256MB -c synchronous_commit=on >/dev/null
for _ in $(seq 1 60); do docker exec "$PGC" pg_isready -U postgres >/dev/null 2>&1 && break; sleep 1; done
sleep 2
PG="postgres://postgres:load@127.0.0.1:$P_PG/postgres?sslmode=disable"

umask 077
head -c 24 /dev/urandom | od -An -tx1 | tr -d ' \n' >"$OUT/admin.token"
head -c 24 /dev/urandom | od -An -tx1 | tr -d ' \n' >"$OUT/hook.secret"
echo "mock-provider-key" >"$OUT/mock.key"
sed -e "s#MOCK_URL#http://127.0.0.1:$P_MOCK#g" -e "s#HOOK_URL#http://127.0.0.1:$P_HOOK/hook#" \
  -e "s#MOCK_KEY_FILE#$OUT/mock.key#" -e "s#HOOK_SECRET_FILE#$OUT/hook.secret#" \
  test/load/provant.load.json >"$OUT/provant.json"

# Everything of the test in one capped scope; the inner script starts the mock and the gateway and
# runs the load tool, and is killed after LOAD_TIME_LIMIT.
cat >"$OUT/run.sh" <<EOF
#!/usr/bin/env bash
set -u
cd "$ROOT"
MOCK_LISTEN=127.0.0.1:$P_MOCK MOCK_LATENCY_MS=800 MOCK_TTFT_MS=300 MOCK_CHUNKS=200 MOCK_STREAM_MS=5000 \
  dist/mockupstream >"$OUT/mock.log" 2>&1 &
MOCKPID=\$!
extra=()
[ -n "\${DB_CONNS:-}" ] && extra+=("PROVANT_DB_MAX_CONNS=\$DB_CONNS")
[ -n "\${GW_PROCS:-}" ] && extra+=("GOMAXPROCS=\$GW_PROCS")
[ -n "\${HEALTH_CACHE_MS:-}" ] && extra+=("PROVANT_HEALTH_CACHE_MS=\$HEALTH_CACHE_MS")
echo "gateway settings beyond the defaults: \${extra[*]:-none}" | tee "$OUT/settings.txt"
env PROVANT_DB='$PG' PROVANT_ADMIN_TOKEN_FILE="$OUT/admin.token" \
  PROVANT_LOG_LEVEL=\${LOG_LEVEL:-warn} PROVANT_METRICS_LISTEN=127.0.0.1:$P_METRICS PROVANT_PPROF=1 "\${extra[@]}" \
  PROVANT_LISTEN=127.0.0.1:$P_GW PROVANT_ALLOW_EXAMPLE_KEYS=1 dist/provant "$OUT/provant.json" >"$OUT/gateway.log" 2>&1 &
GWPID=\$!
echo \$GWPID >"$OUT/gateway.pid"
for _ in \$(seq 1 60); do curl -fsS http://127.0.0.1:$P_GW/readyz >/dev/null 2>&1 && break; sleep 0.5; done
lt() {
  GOMAXPROCS=2 "$OUT/loadtest" -gateway http://127.0.0.1:$P_GW -admin-token-file "$OUT/admin.token" \
    -hook-secret-file "$OUT/hook.secret" -hook-listen 127.0.0.1:$P_HOOK -pid \$GWPID -pg '$PG' \
    -pprof http://127.0.0.1:$P_METRICS -soak "\${SOAK:-15m}" -streams "\${STREAMS:-2000}" -streams-hold "\${STREAMS_HOLD:-60s}" \
    -step "\${STEP:-30s}" -ramp "\${RAMP:-50,100,200,400,600,800,1000,1200,1500}" \
    -soak-rps "\${SOAK_RPS:-100}" -soak-streams "\${SOAK_STREAMS:-150}" "\$@"
}
sc="\${SCENARIO:-all}"
if [ "\$sc" = all ] || [ "\$sc" = ramp ]; then
  for i in \$(seq 1 \$(( \${RAMP_RUNS:-3} - 1 ))); do
    echo "ramp run \$i"
    lt -scenario ramp -out "$OUT/ramp-\$i" >"$OUT/ramp-\$i.log" 2>&1
    sleep 5
  done
fi
lt -scenario "\$sc" -out "$OUT"
rc=\$?
grep -c '"level":"ERROR"' "$OUT/gateway.log" >"$OUT/gateway.errors" || true
kill \$GWPID \$MOCKPID 2>/dev/null
wait \$GWPID 2>/dev/null
exit \$rc
EOF
chmod +x "$OUT/run.sh"
t0=$(date +%s)
run=(timeout --signal=TERM --kill-after=30s "${LOAD_TIME_LIMIT:-45m}" "$OUT/run.sh")
if [ -z "${PROVANT_NO_SCOPE:-}" ] && systemd-run --user --scope --quiet true >/dev/null 2>&1; then
  run=(systemd-run --user --scope --quiet -p "MemoryMax=${LOAD_MEMORY_MAX:-8G}" -p MemorySwapMax=0 -p CPUQuota=600% "${run[@]}")
fi
rm -rf "$OUT"/ramp-* "$OUT/prof" "$OUT/results."*
# Postgres's own CPU and memory every 10 s (docker stats), for the profile of the database bound.
( while true; do echo "$(date +%T) $(docker stats --no-stream --format '{{.CPUPerc}} {{.MemUsage}}' "$PGC" 2>/dev/null)"; sleep 10; done ) >"$OUT/pg-stats.log" 2>&1 &
STATSPID=$!
set +e
SCENARIO="${SCENARIO:-all}" SOAK="${SOAK:-15m}" "${run[@]}" 2>&1 | tee "$OUT/run.log"
rc=${PIPESTATUS[0]}
set -e
echo "load test finished in $(( $(date +%s) - t0 )) s, exit $rc (124: LOAD_TIME_LIMIT was hit)" | tee -a "$OUT/run.log"
echo "gateway ERROR log lines: $(cat "$OUT/gateway.errors" 2>/dev/null || echo ?)"
rm -f "$OUT/admin.token" "$OUT/hook.secret" "$OUT/mock.key"
if [ -n "${LOG_DIR:-}" ]; then
  # The raw logs and samples, kept: the next run overwrites tmp/load, and make clean removes it.
  mkdir -p "$LOG_DIR"
  tar -C "$OUT" --exclude=loadtest --exclude=run.sh --exclude=provant.json -cJf "$LOG_DIR/raw.tar.xz" .
  cp "$OUT/results.md" "$OUT/results.json" "$OUT/run.log" "$OUT/settings.txt" "$LOG_DIR/" 2>/dev/null || true
  for i in "$OUT"/ramp-*/results.md; do [ -f "$i" ] && cp "$i" "$LOG_DIR/$(basename "$(dirname "$i")").md"; done
  echo "logs kept in $LOG_DIR"
fi
exit $rc
