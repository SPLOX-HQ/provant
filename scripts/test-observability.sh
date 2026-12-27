#!/usr/bin/env bash
# The gateway binary's observability on Postgres: traffic (charges, a stream, a refusal, a failing
# deployment, admin calls, a reload), then
#   /metrics refused without a token, served with a metrics token and on PROVANT_METRICS_LISTEN,
#     every family present; every metric name deploy/ uses is exported; promtool checks the rules
#   /healthz 200; /readyz 200, then 503 while the database is paused, 200 again after
#   the log: JSON lines, one per request with its fields, no secret value, no prompt
#
#   scripts/test-observability.sh PG_BASE_URL PG_CONTAINER
# Ports (scripts/ports.sh): gateway 127.0.0.1:PORT_GW, mock PORT_MOCK, metrics listener PORT_METRICS; all
# stopped at the end.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/ports.sh
base=$1
pgc=$2
GW=127.0.0.1:$PORT_GW
MOCK=127.0.0.1:$PORT_MOCK
MET=127.0.0.1:$PORT_METRICS
db=provant_obs_$$
work=$(mktemp -d)
pids=()
psql_do() { psql -q -v ON_ERROR_STOP=1 "$base" -c "$1"; }
url=$(echo "$base" | sed -E "s#/[^/?]+(\?|$)#/$db\1#")
cleanup() {
  docker unpause "$pgc" >/dev/null 2>&1 || true
  for p in "${pids[@]}"; do kill "$p" 2>/dev/null || true; done
  wait 2>/dev/null || true
  psql_do "DROP DATABASE IF EXISTS $db WITH (FORCE)" >/dev/null 2>&1 || true
  rm -rf "$work"
}
trap cleanup EXIT
umask 077
psql_do "CREATE DATABASE $db"
ADMIN=$(head -c 18 /dev/urandom | od -An -tx1 | tr -d ' \n')
METRICS=$(head -c 18 /dev/urandom | od -An -tx1 | tr -d ' \n')
PROVIDER="mock-provider-key-$(head -c 6 /dev/urandom | od -An -tx1 | tr -d ' \n')"
echo "$PROVIDER" >"$work/mock.key"
sed -e "s#MOCK_URL#http://$MOCK#g" -e "s#MOCK_KEY_FILE#$work/mock.key#" -e "s#\"listen\": \"127.0.0.1:0\"#\"listen\": \"$GW\"#" -e "s#HOOK_URL##" \
  internal/gateway/testdata/e2e.json >"$work/provant.json"
MOCK_LISTEN=$MOCK dist/mockupstream >"$work/mock.log" 2>&1 &
pids+=($!)
PROVANT_DB="$url" PROVANT_ADMIN_TOKEN="$ADMIN" PROVANT_METRICS_TOKEN="$METRICS" PROVANT_METRICS_LISTEN=$MET \
  PROVANT_LOG_LEVEL=info PROVANT_ALLOW_EXAMPLE_KEYS=1 dist/provant "$work/provant.json" >"$work/gw.log" 2>&1 &
pids+=($!)
for _ in $(seq 1 60); do curl -fsS "http://$GW/readyz" >/dev/null 2>&1 && break; sleep 0.5; done

admin() { curl -sS -o /dev/null -w '%{http_code}' "http://$GW$1" -H "Authorization: Bearer $ADMIN" -H 'content-type: application/json' "${@:2}"; }
chat() { curl -sS -o /dev/null -w '%{http_code} ' "http://$GW/v1/chat/completions" -H 'Authorization: Bearer sk-app-e2e' \
  -H 'content-type: application/json' -d "$1"; }
admin /v1/admin/users -X POST -d '{"id":"obs","plan":"pro"}' >/dev/null
for i in 1 2 3; do chat '{"model":"default","max_tokens":100,"user":"obs","messages":[{"role":"user","content":"PROMPT-CANARY-obs"}]}'; done
chat '{"model":"default","max_tokens":100,"user":"obs","stream":true,"messages":[{"role":"user","content":"PROMPT-CANARY-obs"}]}'
chat '{"model":"fallback","max_tokens":100,"user":"obs","messages":[{"role":"user","content":"PROMPT-CANARY-obs"}]}'
chat '{"model":"default","max_tokens":100,"user":"nobody","messages":[{"role":"user","content":"PROMPT-CANARY-obs"}]}'
echo
admin /v1/admin/reload -X POST >/dev/null
code=$(curl -sS -o /dev/null -w '%{http_code}' "http://$GW/metrics")
[ "$code" = 401 ] || { echo "/metrics without a token: $code"; exit 1; }
curl -fsS "http://$GW/metrics" -H "Authorization: Bearer $METRICS" >"$work/metrics.txt"
curl -fsS "http://$MET/metrics" >"$work/metrics2.txt"
echo "/metrics: 401 without a token, $(wc -l <"$work/metrics.txt") lines with the metrics token, $(wc -l <"$work/metrics2.txt") on the metrics listener"
missing=0
for f in provant_requests_total provant_gateway_overhead_seconds provant_upstream_latency_seconds provant_upstream_errors_total \
         provant_streams_active provant_streams_total provant_core_call_seconds provant_admit_refusals_total \
         provant_ledger_tx_seconds provant_ledger_tx_conflicts_total provant_webhook_outbox_pending provant_webhook_outbox_oldest_age_seconds \
         provant_webhook_outbox_dead provant_webhook_deliveries_total provant_webhook_attempts_total \
         provant_handle_loads_total provant_handles_live provant_config_reloads_total provant_admin_requests_total \
         provant_auth_failures_total provant_rate_limited_total provant_unbilled_total provant_estimated_charges_total provant_core_slots \
         go_sql_open_connections go_sql_in_use_connections \
         go_sql_wait_duration_seconds_total go_goroutines go_memstats_heap_alloc_bytes process_resident_memory_bytes; do
  if grep -q "^$f[{ _]" "$work/metrics.txt"; then echo "  family $f"; else echo "  MISSING $f"; missing=1; fi
done
grep -q 'provant_requests_total{deployment="[^"]\+",route="default",status="200"}' "$work/metrics.txt" || { echo "no request by route/deployment/status"; missing=1; }
grep -q 'provant_core_call_seconds_count{command="admit_h"}' "$work/metrics.txt" || { echo "no core call latency of admit_h"; missing=1; }
for r in charge_failed charge_refused; do
  grep -q "^provant_unbilled_total{reason=\"$r\"} 0$" "$work/metrics.txt" || { echo "no provant_unbilled_total{reason=\"$r\"}"; missing=1; }
done
for p in input output; do
  grep -q "^provant_estimated_charges_total{part=\"$p\"} 0$" "$work/metrics.txt" || { echo "no provant_estimated_charges_total{part=\"$p\"}"; missing=1; }
done
[ $missing = 0 ]
# deploy/: every metric name the dashboard and the alerts read is exported
names=$(grep -ohE '\b(provant|go_sql|go|process)_[a-z_]+' deploy/grafana/provant-dashboard.json deploy/prometheus/alerts.yml | sort -u)
for n in $names; do
  # a histogram is exported as its _bucket, _sum and _count series, never under its bare name
  grep -qE "^$n(_bucket|_sum|_count)?[{ ]" "$work/metrics.txt" || { echo "deploy/ reads $n, not exported"; exit 1; }
done
echo "deploy/: $(echo "$names" | wc -l) metric names, all exported"
python3 -c 'import json,sys; json.load(open(sys.argv[1]))' deploy/grafana/provant-dashboard.json
if docker image inspect prom/prometheus:v3.7.3 >/dev/null 2>&1 || docker pull -q prom/prometheus:v3.7.3 >/dev/null 2>&1; then
  docker run --rm --name "${ACCEPT_NAME_PREFIX:-provant-}promtool-$$" -v "$PWD/deploy/prometheus:/r:ro" --entrypoint promtool prom/prometheus:v3.7.3 check rules /r/alerts.yml
else
  python3 -c 'import sys,yaml; d=yaml.safe_load(open(sys.argv[1])); print(len(d["groups"][0]["rules"]), "rules parse")' deploy/prometheus/alerts.yml
fi
# health and readiness
[ "$(curl -sS -o /dev/null -w '%{http_code}' "http://$GW/healthz")" = 200 ]
r1=$(curl -sS -w ' %{http_code}' "http://$GW/readyz")
docker pause "$pgc" >/dev/null
r2=$(curl -sS -m 10 -w ' %{http_code}' "http://$GW/readyz" || true)
h2=$(curl -sS -m 5 -o /dev/null -w '%{http_code}' "http://$GW/healthz" || true)
docker unpause "$pgc" >/dev/null
sleep 1
r3=$(curl -sS -w ' %{http_code}' "http://$GW/readyz")
echo "readyz: $r1 | database paused: $r2 (healthz $h2) | resumed: $r3"
[[ "$r1" == *" 200" ]] && [[ "$r2" == *" 503" ]] && [[ "$r2" == *unreachable* ]] && [ "$h2" = 200 ] && [[ "$r3" == *" 200" ]]
# the log
reqs=$(grep -c '"msg":"request"' "$work/gw.log" || true)
python3 - "$work/gw.log" <<'EOF'
import json, sys
n = 0
for line in open(sys.argv[1]):
    d = json.loads(line)  # every line is JSON
    if d.get("msg") == "request":
        n += 1
        for f in ("time", "level", "request_id", "user", "route", "deployment", "status", "duration_ms", "overhead_ms"):
            assert f in d, (f, line)
        if d["status"] == 200:
            assert "charge" in d and "cost_usd" in d, line
print(n, "request lines, every line JSON with its fields")
EOF
for s in "$ADMIN" "$METRICS" "$PROVIDER" "PROMPT-CANARY" "e2e-state-secret"; do
  if grep -qF -- "$s" "$work/gw.log" "$work/metrics.txt"; then echo "a secret or the prompt is in the log or the metrics"; exit 1; fi
done
echo "PASS observability: $reqs request log lines, no secret or prompt in the log or /metrics; every family exported; readyz 503 while the database is paused"
