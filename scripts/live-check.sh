#!/usr/bin/env bash
# Live cloud check: one provant against the real Bedrock (Converse) and Azure OpenAI (chat and
# Responses), with the credentials in the environment. At most 2 calls per target (non-stream,
# stream); for each it prints the HTTP status, the deployment, the usage and the ledger's charge.
# A cloud whose environment is missing is skipped (no network). Exits nonzero on a failure.
#
#   AWS_ACCESS_KEY_ID, AWS_SECRET_ACCESS_KEY, AWS_REGION [, AWS_SESSION_TOKEN]
#     [LIVE_BEDROCK_MODEL: a Bedrock model id or inference profile the account may invoke]
#   AZURE_OPENAI_ENDPOINT (https://<resource>.openai.azure.com), AZURE_OPENAI_API_KEY,
#     AZURE_OPENAI_DEPLOYMENT (a deployment that serves chat completions and the Responses API)
#   LIVE_PORT (default 8121)
#
# Secrets never reach the output: the Azure key goes to a 0600 file of a temporary directory
# that is removed at the end, AWS credentials stay in the environment, and nothing the script
# prints echoes a header or the config.
set -uo pipefail
cd "$(dirname "$0")/.."
ROOT=$(pwd)
PORT="${LIVE_PORT:-8121}"
BASE="http://127.0.0.1:$PORT"

have_aws=0; have_azure=0
[ -n "${AWS_ACCESS_KEY_ID:-}" ] && [ -n "${AWS_SECRET_ACCESS_KEY:-}" ] && [ -n "${AWS_REGION:-}" ] && have_aws=1
[ -n "${AZURE_OPENAI_ENDPOINT:-}" ] && [ -n "${AZURE_OPENAI_API_KEY:-}" ] && [ -n "${AZURE_OPENAI_DEPLOYMENT:-}" ] && have_azure=1
[ $have_aws = 1 ] || echo "SKIP  bedrock: AWS_ACCESS_KEY_ID, AWS_SECRET_ACCESS_KEY or AWS_REGION not set"
[ $have_azure = 1 ] || echo "SKIP  azure: AZURE_OPENAI_ENDPOINT, AZURE_OPENAI_API_KEY or AZURE_OPENAI_DEPLOYMENT not set"
if [ $have_aws = 0 ] && [ $have_azure = 0 ]; then
  echo "nothing to check"
  exit 0
fi
for t in curl jq; do command -v $t >/dev/null || { echo "FAIL  $t is required"; exit 1; }; done

work=$(mktemp -d)
pid=""
cleanup() {
  [ -n "$pid" ] && kill "$pid" 2>/dev/null && wait "$pid" 2>/dev/null
  rm -rf "$work"
}
trap cleanup EXIT
umask 077

# The gateway of this checkout: the core library (make core) once, then go build.
if [ ! -s core/lib/libprovantcore.a ]; then
  echo "building the core library (make core)"
  make core >"$work/core.log" 2>&1 || { echo "FAIL  make core"; tail -20 "$work/core.log"; exit 1; }
fi
go build -o "$work/provant" ./cmd/provant >"$work/build.log" 2>&1 || { echo "FAIL  go build"; tail -20 "$work/build.log"; exit 1; }

ADMIN=$(head -c 18 /dev/urandom | od -An -tx1 | tr -d ' \n')
APPKEY="sk-app-live-$(head -c 6 /dev/urandom | od -An -tx1 | tr -d ' \n')"
printf '%s' "${AZURE_OPENAI_API_KEY:-}" >"$work/azure.key"

providers='{}'; deployments='[]'; routes='{}'; secrets='{}'; keyroutes='[]'
if [ $have_aws = 1 ]; then
  providers=$(jq -c --arg u "https://bedrock-runtime.$AWS_REGION.amazonaws.com" \
    '. + {bedrock: {module: "bedrock_converse", url: $u, key: "aws"}}' <<<"$providers")
  deployments=$(jq -c --arg n "${LIVE_BEDROCK_MODEL:-anthropic.claude-3-haiku-20240307-v1:0}" \
    '. + [{model: "live", provider: "bedrock", name: $n, issuer: "anthropic"}]' <<<"$deployments")
  routes=$(jq -c --arg d "bedrock/${LIVE_BEDROCK_MODEL:-anthropic.claude-3-haiku-20240307-v1:0}" \
    '. + {bedrock: {strategy: {deployment: $d}, on: ["overloaded"]}}' <<<"$routes")
  keyroutes=$(jq -c '. + ["bedrock"]' <<<"$keyroutes")
fi
if [ $have_azure = 1 ]; then
  ep="${AZURE_OPENAI_ENDPOINT%/}/openai/v1"
  secrets=$(jq -c --arg f "$work/azure.key" '. + {azure: $f}' <<<"$secrets")
  providers=$(jq -c --arg u "$ep" '. + {azurechat: {module: "chat/none/never", url: $u, key: "azure"},
    azureresp: {module: "responses/azure", url: $u, key: "azure"}}' <<<"$providers")
  deployments=$(jq -c --arg n "$AZURE_OPENAI_DEPLOYMENT" '. + [{model: "live", provider: "azurechat", name: $n, issuer: "openai"},
    {model: "live", provider: "azureresp", name: $n, issuer: "openai"}]' <<<"$deployments")
  routes=$(jq -c --arg c "azurechat/$AZURE_OPENAI_DEPLOYMENT" --arg r "azureresp/$AZURE_OPENAI_DEPLOYMENT" \
    '. + {"azure-chat": {strategy: {deployment: $c}, on: ["overloaded"]}, "azure-responses": {strategy: {deployment: $r}, on: ["overloaded"]}}' <<<"$routes")
  keyroutes=$(jq -c '. + ["azure-chat", "azure-responses"]' <<<"$keyroutes")
fi
jq -n --arg listen "127.0.0.1:$PORT" --arg key "$APPKEY" --argjson providers "$providers" --argjson deployments "$deployments" \
  --argjson routes "$routes" --argjson secrets "$secrets" --argjson keyroutes "$keyroutes" '{
  listen: $listen, secrets: $secrets, default_user: "live-check", virtual_key_route_key: $key,
  config: {version: 1, providers: $providers,
    models: {live: {capabilities: {tools: true, vision: true, reasoning: false, context: 128000, max_output: 4096},
      price: {in: 1, out: 4, cache_read: 0.1, cache_write: 1}}},
    deployments: $deployments, routes: $routes, health: {allowed_fails: 3, cooldown_seconds: 60},
    keys: {($key): {routes: $keyroutes}}},
  billing: {unit: "usd", plans: {live: {}}, default_plan: "live", prices: {markup_percent: 0}}}' >"$work/provant.json"

# redacted prints its argument with every secret value of this run replaced.
redacted() {
  local t=$1 v
  for v in "${AZURE_OPENAI_API_KEY:-}" "${AWS_SECRET_ACCESS_KEY:-}" "${AWS_SESSION_TOKEN:-}" "${AWS_ACCESS_KEY_ID:-}" "$ADMIN" "$APPKEY"; do
    [ -n "$v" ] && t=${t//"$v"/[redacted]}
  done
  printf '%s\n' "$t"
}
PROVANT_DB="sqlite:$work/live.db" PROVANT_ADMIN_TOKEN="$ADMIN" PROVANT_STATE_SECRET="$ADMIN" \
  PROVANT_CORE_BIN="$ROOT/core/app" "$work/provant" "$work/provant.json" >"$work/gw.log" 2>&1 &
pid=$!
for _ in $(seq 1 60); do curl -fsS "$BASE/readyz" >/dev/null 2>&1 && break; sleep 0.5; done
if ! curl -fsS "$BASE/readyz" >/dev/null 2>&1; then
  echo "FAIL  provant did not start:"
  redacted "$(tail -20 "$work/gw.log")"
  exit 1
fi

fails=0
# call <name> <path> <body>: one request, then the ledger's record of it.
call() {
  local name=$1 path=$2 body=$3 rid
  rid="live-$(head -c 6 /dev/urandom | od -An -tx1 | tr -d ' \n')"
  local code
  code=$(curl -sS -o "$work/out" -D "$work/hdr" -w '%{http_code}' --max-time 120 "$BASE$path" \
    -H "Authorization: Bearer $APPKEY" -H "X-Request-Id: $rid" -H 'content-type: application/json' -d "$body")
  local dep id
  dep=$(grep -i '^x-provant-deployment:' "$work/hdr" | tr -d '\r' | cut -d' ' -f2-)
  # The ledger key is provant's own request id, the answer's X-Request-Id; the one sent is kept as
  # the row's client_request_id.
  id=$(grep -i '^x-request-id:' "$work/hdr" | tr -d '\r' | cut -d' ' -f2-)
  sleep 0.3 # a stream's charge is recorded after its end
  local rec=""
  [ -z "$id" ] || rec=$(curl -sS "$BASE/v1/admin/ledger/$id" -H "Authorization: Bearer $ADMIN")
  if [ "$code" = 200 ] && jq -e --arg c "$rid" '.request_id and .client_request_id == $c' >/dev/null 2>&1 <<<"$rec"; then
    echo "PASS  $name: status $code, deployment ${dep:-?}, model $(jq -r '.model' <<<"$rec"), usage $(jq -c '.metered.tokens' <<<"$rec"), charge $(jq -c '.charge' <<<"$rec") $(jq -c '.unit' <<<"$rec")"
  else
    echo "FAIL  $name: status $code, deployment ${dep:-?}"
    redacted "$(head -c 600 "$work/out")"
    fails=$((fails + 1))
  fi
}
chat_body() { jq -nc --arg m "$1" --argjson s "$2" '{model: $m, max_tokens: 32, stream: $s, messages: [{role: "user", content: "Say hello in five words."}]}'; }
resp_body() { jq -nc --arg m "$1" --argjson s "$2" '{model: $m, max_output_tokens: 32, stream: $s, input: "Say hello in five words."}'; }

if [ $have_aws = 1 ]; then
  call "bedrock converse (non-stream)" /v1/chat/completions "$(chat_body bedrock false)"
  call "bedrock converse (stream)" /v1/chat/completions "$(chat_body bedrock true)"
fi
if [ $have_azure = 1 ]; then
  call "azure openai chat (non-stream)" /v1/chat/completions "$(chat_body azure-chat false)"
  call "azure openai chat (stream)" /v1/chat/completions "$(chat_body azure-chat true)"
  call "azure openai responses (non-stream)" /v1/responses "$(resp_body azure-responses false)"
  call "azure openai responses (stream)" /v1/responses "$(resp_body azure-responses true)"
fi
if [ $fails -gt 0 ]; then
  echo "FAIL  $fails call(s) failed"
  exit 1
fi
echo "ALL PASS"
