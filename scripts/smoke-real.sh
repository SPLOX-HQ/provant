#!/usr/bin/env bash
# Real smoke test, run once by hand: dist/provant (the core in-process) with provant.example.json
# plus a Vertex provider, and exactly four real provider calls, each on a route with one
# deployment, so nothing is retried or failed over:
#   1. Vertex gemini-3.8-flash, non-stream   (service-account key -> OAuth token)
#   2. Vertex gemini-3.8-flash, stream
#   3. Anthropic claude-haiku-5-5, non-stream
#   4. OpenRouter gemini-3.8-flash, stream
# Never loops. Results go to smoke-results/ (headers and bodies; no key or token is written).
#   VERTEX_KEY_FILE=… ANTHROPIC_KEY_FILE=… OPENROUTER_KEY_FILE=… ./scripts/smoke-real.sh
set -euo pipefail
cd "$(dirname "$0")/.."
: "${VERTEX_KEY_FILE:?set VERTEX_KEY_FILE to a Vertex service-account key file}"
: "${ANTHROPIC_KEY_FILE:?set ANTHROPIC_KEY_FILE to a file holding an Anthropic key}"
: "${OPENROUTER_KEY_FILE:?set OPENROUTER_KEY_FILE to a file holding an OpenRouter key}"
: "${VERTEX_REGION:=global}"
PORT="${SMOKE_PORT:-8098}"
OUT=smoke-results
mkdir -p "$OUT"
[ -x dist/provant ] || ./scripts/build.sh
TMP=$(mktemp -d)
trap 'kill $PID 2>/dev/null; wait $PID 2>/dev/null; rm -rf "$TMP"' EXIT

VERTEX_KEY_FILE="$VERTEX_KEY_FILE" ANTHROPIC_KEY_FILE="$ANTHROPIC_KEY_FILE" OPENROUTER_KEY_FILE="$OPENROUTER_KEY_FILE" \
VERTEX_REGION="$VERTEX_REGION" python3 - "$TMP/provant.json" <<'EOF'
import json, os, sys
text = open("provant.example.json").read()
f = json.loads(text)
project = json.load(open(os.environ["VERTEX_KEY_FILE"]))["project_id"]
f.pop("listen", None)
f["secrets"] = {"anth": os.environ["ANTHROPIC_KEY_FILE"], "or": os.environ["OPENROUTER_KEY_FILE"],
                "vx": os.environ["VERTEX_KEY_FILE"]}
f["webhooks"] = {"url": "", "usage_recorded": False}
c = f["config"]
c["providers"]["vx"] = {"module": "gemini/vertex", "project": project, "region": os.environ["VERTEX_REGION"], "key": "vx"}
c["deployments"].append({"model": "flash", "provider": "vx", "name": "gemini-3.8-flash", "issuer": "google"})
c["routes"]["vertex"] = {"strategy": {"deployment": "vx/gemini-3.8-flash"}}
c["routes"]["anthonly"] = {"strategy": {"deployment": "anth/claude-haiku-5-5"}}
for k in c["keys"].values():
    if "routes" in k:
        k["routes"] += ["vertex", "anthonly"]
for p in f["billing"]["plans"].values():
    if "routes" in p:
        p["routes"] += ["vertex", "anthonly"]
json.dump(f, open(sys.argv[1], "w"), indent=1)
EOF

ADMIN=$(head -c 16 /dev/urandom | od -An -tx1 | tr -d ' \n')
# The example config names its app key "env:PROVANT_APP_KEY": a random one for this run.
APPKEY="sk-app-$(head -c 16 /dev/urandom | od -An -tx1 | tr -d ' \n')"
PROVANT_DB="sqlite:$TMP/provant.db" PROVANT_LISTEN="127.0.0.1:$PORT" PROVANT_ADMIN_TOKEN="$ADMIN" PROVANT_APP_KEY="$APPKEY" \
PROVANT_STATE_SECRET=smoke-state PROVANT_CORE=lib dist/provant "$TMP/provant.json" >>"$OUT/gateway.log" 2>&1 &
PID=$!
base="http://127.0.0.1:$PORT"
for _ in $(seq 1 50); do curl -fsS "$base/healthz" >/dev/null 2>&1 && break; sleep 0.2; done
A=(-H "Authorization: Bearer $ADMIN" -H 'content-type: application/json')
curl -fsS "${A[@]}" -X POST "$base/v1/admin/users" -d '{"id":"smoke-user","plan":"pro"}' >/dev/null

# SMOKE_ONLY="name ..." runs only those calls (a rerun must not repeat a call that already answered).
call() { # name route stream prompt
  local name=$1 route=$2 stream=$3 prompt=$4
  if [ -n "${SMOKE_ONLY:-}" ] && ! [[ " $SMOKE_ONLY " == *" $name "* ]]; then return 0; fi
  echo "== $name (route $route, stream $stream)"
  local body
  body=$(printf '{"model":"%s","max_tokens":200,"user":"smoke-user","stream":%s,"messages":[{"role":"user","content":"%s"}]}' "$route" "$stream" "$prompt")
  if [ "$stream" = true ]; then
    body=${body%\}}',"stream_options":{"include_usage":true}}'
  fi
  curl -sS -N -m 120 -D "$OUT/$name.headers" -o "$OUT/$name.body" "$base/v1/chat/completions" \
    -H "Authorization: Bearer $APPKEY" -H 'content-type: application/json' -H "X-Request-Id: smoke-$name" -d "$body" || true
  grep -i '^x-provant\|^HTTP' "$OUT/$name.headers" || true
  head -c 1500 "$OUT/$name.body"; echo
}
call vertex-nonstream vertex false "Say hello in five words."
call vertex-stream vertex true "Count from 1 to 5."
call anthropic-nonstream anthonly false "Say hello in five words."
call openrouter-stream cheap true "Count from 1 to 5."
sleep 1
echo "== ledger"
for id in vertex-nonstream vertex-stream anthropic-nonstream openrouter-stream; do
  if [ -n "${SMOKE_ONLY:-}" ] && ! [[ " $SMOKE_ONLY " == *" $id "* ]]; then continue; fi
  # The ledger is keyed by the gateway's request id (X-Request-Id of the answer); smoke-$id is the
  # client's, kept as client_request_id.
  rid=$(sed -n 's/^[Xx]-[Rr]equest-[Ii]d: *//p' "$OUT/$id.headers" | tr -d '\r')
  curl -sS "${A[@]}" "$base/v1/admin/ledger/$rid" > "$OUT/ledger-$id.json"
  python3 -c "import json,sys; r=json.load(open(sys.argv[1])); x=r.get('record',r); print(sys.argv[2], x.get('deployment'), 'tokens', x.get('metered',{}).get('tokens'), 'cost', x.get('cost'), 'charge', x.get('charge'))" "$OUT/ledger-$id.json" "$id" || cat "$OUT/ledger-$id.json"
done
curl -sS "${A[@]}" "$base/v1/admin/users/smoke-user/usage" > "$OUT/usage.json"
# No secret may be in the results.
for f in "$VERTEX_KEY_FILE" "$ANTHROPIC_KEY_FILE" "$OPENROUTER_KEY_FILE"; do
  python3 - "$f" "$OUT" <<'EOF'
import json, os, sys
raw = open(sys.argv[1]).read().strip()
try:
    needles = [json.loads(raw)["private_key_id"]]
except Exception:
    needles = [raw]
for root, _, files in os.walk(sys.argv[2]):
    for n in files:
        t = open(os.path.join(root, n), errors="replace").read()
        if any(x and x in t for x in needles) or "ya29." in t:
            sys.exit("secret material found in " + n)
EOF
done
echo "no key or token in $OUT/"
