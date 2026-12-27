#!/usr/bin/env bash
# Checks everything, end to end (make accept): builds the core and the binaries, checks the proofs,
# the sources and the documents, runs the tests on SQLite and on Postgres (PROVANT_CORE=lib unless
# set, and exec where the two are compared), the benchmarks and their targets, real processes and
# two replicas, a backup and a restore, the commands of the README, and last the docker
# compose stack built from source, with one request through it. Upstreams are mocks: no provider is
# called and nothing is paid for.
#
# Prints PASS or FAIL per step and stops at the first failure. Each step's output is in tmp/acceptance
# (ACCEPT_LOG). Needs Docker, Go, elan, jq, python3 with the package openai, and the tools of
# scripts/static-checks.sh, and takes long. Everything it starts is removed when it ends, and the last
# step checks that no container, volume, network, image or port of the run is left.
#
# Knobs for a shared machine (scripts/ports.sh):
#   ACCEPT_PORT_BASE    every fixed port of the run, its scripts and the tests that start real
#                       processes is in ACCEPT_PORT_BASE .. +99 (default 8400)
#   ACCEPT_NAME_PREFIX  every container, compose project, volume, network and built image of the
#                       run is named with it (default: provant-accept*, and the compose stack builds
#                       ghcr.io/splox-hq/provant:local); with a prefix the stack builds
#                       <prefix>provant:accept and removes it, and ghcr.io/splox-hq/provant:local is left alone
set -uo pipefail
cd "$(dirname "$0")/.."
ROOT=$(pwd)
# Both the short history replay and later steps use OpenAI's own SDK.
python3 -c 'import openai' 2>/dev/null || { echo "python3 has no package openai: pip install openai" >&2; exit 1; }
. scripts/ports.sh
LOG="${ACCEPT_LOG:-$ROOT/tmp/acceptance}"
mkdir -p "$LOG"
PG_PORT="${ACCEPT_PG_PORT:-$PORT_PG}"
GW_PORT="${ACCEPT_GW_PORT:-$PORT_COMPOSE}"
NAMES="${ACCEPT_NAME_PREFIX:-provant-}"
PG_NAME="${NAMES}accept-pg-$$"
PG_VOL="${NAMES}accept-pgdata-$$" # named, so that a run killed before its cleanup leaves it visible
PROJECT="${NAMES}accept"
if [ -n "$ACCEPT_NAME_PREFIX" ]; then IMAGE="${ACCEPT_NAME_PREFIX}provant:accept"; else IMAGE="ghcr.io/splox-hq/provant:local"; fi
COMPOSE=(env PROVANT_IMAGE="$IMAGE" PROVANT_PORT="$GW_PORT" docker compose -p "$PROJECT" -f docker-compose.mock.yml)
export PROVANT_CORE="${PROVANT_CORE:-lib}"
export PROVANT_CORE_BIN="$ROOT/core/app"
PG_URL="postgres://postgres:accept@127.0.0.1:$PG_PORT/postgres?sslmode=disable"
# The listeners in the port range before the run (another service's, e.g. a TLS proxy on 8443):
# the last step fails on any listener in the range that is not one of these.
listeners_in_range() {
  ss -ltnH | awk '{print $4}' | sed -E 's/.*:([0-9]+)$/\1/' \
    | awk -v lo="$ACCEPT_PORT_BASE" -v hi="$((ACCEPT_PORT_BASE + 99))" '$1 >= lo && $1 <= hi' | sort -un
}
LISTENERS_BEFORE=$(listeners_in_range | tr '\n' ' ')
# The machine's own ghcr.io/splox-hq/provant:local, if any: a run with a prefix neither retags nor removes it.
LOCAL_IMAGE_BEFORE=$(docker image inspect ghcr.io/splox-hq/provant:local --format '{{.Id}}' 2>/dev/null || echo none)

cleanup() {
  docker rm -fv "$PG_NAME" >/dev/null 2>&1 || true
  docker volume rm "$PG_VOL" >/dev/null 2>&1 || true
  "${COMPOSE[@]}" down -v --remove-orphans >/dev/null 2>&1 || true
  [ -z "$ACCEPT_NAME_PREFIX" ] || docker rmi "$IMAGE" >/dev/null 2>&1 || true
}
trap cleanup EXIT

# step NAME COMMAND...: runs the command, its output in a log file named after the step.
# The command runs in a subshell. Called from an `if` condition, a step function's own `set -e`
# would be ignored by bash (the function then failed only when its last command did) and would stay
# set in this shell afterwards; in a subshell it takes effect and ends with the step.
STEP_LOG=
step() {
  local name="$1"; shift
  local rc
  STEP_LOG="$LOG/$(printf '%s' "$name" | tr -c 'A-Za-z0-9.,+-' '_' | cut -c1-100).log"
  ( "$@" ) >"$STEP_LOG" 2>&1
  rc=$?
  if [ "$rc" = 0 ]; then
    echo "PASS  $name"
  else
    echo "FAIL  $name (log: $STEP_LOG)"
    tail -40 "$STEP_LOG"
    exit 1
  fi
}
# show PATTERN: the lines of the last step's output that match it.
show() { { grep -E -- "$1" "$STEP_LOG" || true; } | sed 's/^/        /'; }

# Every go test of the run is in its own memory-capped scope (MemoryMax=8G, no swap) where systemd-run
# can start one, so that a test that leaks does not take the machine with it.
if [ -z "${PROVANT_NO_SCOPE:-}" ] && systemd-run --user --scope --quiet true >/dev/null 2>&1; then
  GO_SCOPE=(systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0)
else
  GO_SCOPE=()
fi
go_test() { "${GO_SCOPE[@]}" go test "$@"; }
# go test on SQLite, then on the run's Postgres (started below, before the steps that use it).
go_test_both() { echo "== SQLite"; go_test "$@" || return 1; echo "== Postgres"; PROVANT_TEST_DB="$PG_URL" "${GO_SCOPE[@]}" go test "$@"; }
# A command with the core as set for the run, then with PROVANT_CORE=exec.
lib_and_exec() { echo "== $PROVANT_CORE"; "$@" || return 1; echo "== exec"; ( export PROVANT_CORE=exec; "$@" ); }

# ---- Build and proofs

step "init.sh: core, static binaries, provant.json, .env" ./scripts/init.sh
show 'built'

binary_links() {
  set -e
  go build -o "$LOG/provant-dyn" ./cmd/provant
  ldd "$LOG/provant-dyn"
  if ldd "$LOG/provant-dyn" | grep -E -v 'linux-vdso|libc\.so|libm\.so|ld-linux'; then
    echo "the cgo binary links more than libc"; return 1
  fi
  file dist/provant
  file dist/provant | grep -q 'statically linked'
  local out
  out=$(PROVANT_CORE=fast PROVANT_DB=sqlite::memory: "$LOG/provant-dyn" provant.mock.json 2>&1 || true)
  echo "$out" | tail -1
  # the JSON log escapes the quotes: PROVANT_CORE=\"fast\"
  grep -qE 'PROVANT_CORE=\\?"fast\\?"' <<<"$out"
  rm -f "$LOG/provant-dyn"
}
step "binary: links libc only, dist/ is static, an unknown PROVANT_CORE is refused" binary_links

from_source() {
  set -e
  make core
  test -s core/lib/libprovantcore.a
  test -x core/app
  if git ls-files | grep -E '(^|/)\.lake/|^core/lib/|^core/app$|^dist/'; then
    echo "build output is tracked"; return 1
  fi
  echo "no build output tracked"
  # A path into somebody's home folder works on one machine only. The Dockerfile's /root is the
  # image's own.
  local hits
  hits=$(git grep -nIE '(^|[^A-Za-z0-9_./-])/(root|home/[A-Za-z0-9_-]+|Users/[A-Za-z0-9_-]+)/' -- . ':!Dockerfile' || true)
  echo "tracked files naming a path in a home folder: [${hits}]"
  [ -z "$hits" ]
}
step "sources: make core builds from them, no build output or home folder in them" from_source
show '^(core/app|no build|tracked)'

proofs() {
  local t0=$SECONDS
  make proofs || return 1
  echo "proofs: $((SECONDS - t0)) s"
}
check_proofs() {
  step "make proofs: every proof, the axioms they rest on, the laws the documents name" proofs
  show '^(proofs:|Build completed|.Final.correct.|.Critic.holds.|Final.correct and|PASS laws|FAIL laws)'
}
# When a standalone proof build is running, let the other checks go first. Never omit the gate.
proofs_last=${ACCEPT_PROOFS_LAST:-0}
if [ "$proofs_last" != 1 ]; then check_proofs; fi
step "core: its command line tests (core/tests)" ./scripts/test-core.sh
show '^(PASS|FAIL)'
step "history: real SDK to gateway to local recorded stream, including a reasoning-only reply" lib_and_exec python3 scripts/history_client.py
show '^(PASS|FAIL)'
if [ -n "${ACCEPT_HISTORY_CLIENT:-}" ]; then
  step "history: downstream runtime client" lib_and_exec "$ACCEPT_HISTORY_CLIENT" "$ROOT"
  show '^(PASS|FAIL)'
fi

# ---- Sources

step "secrets: none in a tracked file" ./scripts/check-secrets.sh
show '^(secret values|tracked files)'
glue() { ./scripts/check-glue-copy.sh && ./scripts/check-glue-copy-selfcheck.sh; }
step "glue: corelib/Glue.lean holds core/Main.lean's, byte for byte" glue
show '^(Glue.lean|left out|refused)'

# Go does no arithmetic on money: no big.Rat (or big.Int) Add/Sub/Mul/Quo in internal/ outside
# tests; math/big is only used to parse and format exact num/den for display. Every other
# .Add( in internal/ is a time, an atomic counter or a WaitGroup, listed and checked below.
money_grep() {
  local files hits other
  files=$(grep -rlE 'math/big' internal/ --include='*.go' | grep -v '_test.go' || true)
  echo "non-test files of internal/ that import math/big: ${files:-none}"
  echo "\$ grep -nE '\\.(Add|Sub|Mul|Quo)\\(' $files"
  hits=$( [ -z "$files" ] || grep -nE '\.(Add|Sub|Mul|Quo)\(' $files || true)
  echo "result: [${hits}]"
  [ -z "$hits" ] || return 1
  echo "\$ grep -rnE '\\.(Add|Sub|Mul|Quo)\\(' internal/ --include='*.go' | grep -v _test.go  (all of them, not only math/big files)"
  grep -rnE '\.(Add|Sub|Mul|Quo)\(' internal/ --include='*.go' | grep -v '_test.go' | sed 's/^/  /' || true
  other=$(grep -rnE '\.(Add|Sub|Mul|Quo)\(' internal/ --include='*.go' | grep -v '_test.go' \
    | grep -vE '([nN]ow\(?\)?)\.(Add|Sub)\(|(\.|\s)(loads|unloads|next|wg|Inits|Fails|Calls|Failed|Delivered)\.Add\(1\)' || true)
  echo "of which not a time (now.Add, now.Sub), an atomic counter or a WaitGroup: [${other}]"
  [ -z "$other" ]
}
step "money: no arithmetic on amounts in Go" money_grep
show '^(non-test|\$|result|of which)'
step "provider names: none in runtime code outside the provider adapters" ./scripts/check-provider-names.sh
show '^(code lines|PASS|FAIL)'

# Any finding, or a tool that is not installed, fails the step; the self-check plants one finding
# at a time in a temporary copy and sees the step fail each time.
step "static checks: gofmt, go vet, go mod tidy, staticcheck, govulncheck" ./scripts/static-checks.sh
show '^(gofmt|go vet|go mod tidy|staticcheck|govulncheck)'
step "static checks: fail on planted findings and on a missing tool" ./scripts/static-checks-selfcheck.sh
show '^(untouched|planted|staticcheck missing|PASS)'

# ---- The core, in process (lib) and as a process (exec)

# The process package also runs the three large stream tests, which get 30m together below.
step "go test ./... on SQLite (PROVANT_CORE=$PROVANT_CORE)" go_test -timeout 30m -count=1 ./...
step "corpus: exec and lib give the same answers" go_test -count=1 -v -run 'TestCorpusExecEqualsLib|TestUnknownMode' ./internal/core/
show 'exec == lib'
step "corpus: every answer as recorded" go_test -count=1 -v -run 'TestCorpusBaseline' ./internal/core/
show 'PASS '
step "corpus: reports, charges, estimates, request members, reply ids" go_test -count=1 -v -run '^TestCorpusAccounting$' ./internal/core/
show 'PASS '
step "corpus: a Responses stream that contradicts itself is refused when decoded" go_test -count=1 -v -run '^TestCorpusDecodeContradiction$' ./internal/core/
show 'PASS '
step "corpus: a stream session that contradicts itself ends with an error" go_test -count=1 -v -run '^TestCorpusSessionContradiction$' ./internal/core/
show 'PASS '
step "corpus: config cases, huge exponents" go_test -count=1 -v -run 'TestCorpusConfig|TestHugeExponent' ./internal/core/
show 'PASS '
step "handles: the same answers with and without one, session replay, reports, JSON" \
  go_test -count=1 -v -run 'TestHandleEqualsPlain|TestSessionReplay|TestStreamThroughHandle|TestReportAnswers|TestReportMergeAnswers|TestJSONPrinter|TestHugeExponent' ./internal/core/
show '_test.go:[0-9]+: '
step "race: 32 goroutines in the core while 8 load and unload handles" go_test -race -count=1 -v -run 'TestLibConcurrent' ./internal/core/
step "memory: no growth over 400,000 calls of each kind" \
  env PROVANT_RSS_TEST=1 "${GO_SCOPE[@]}" go test -count=1 -timeout 20m -v -run 'TestRSSFlat' ./internal/core/
show '(RSS|calls each)'
step "stack: every command with 100,000 elements, deep nesting and long streams, no crash" \
  env PROVANT_STACK_TEST=1 "${GO_SCOPE[@]}" go test -count=1 -timeout 60m -v -run '^(TestStackSafety|TestSlotStackRelease)$' ./internal/core/
show '(stack safety:|crashed|CRASH|TIMEOUT|stream of|stream_report|request.messages|arguments|messages \||slots. stacks)'
step "core slots, in the source: no thread, no wait loop, both trampolines assemble" ./scripts/check-slots.sh
show '^(internal|lib.go|trampoline|PASS)'
step "core slots, running: stacks and guard pages, threads, settings, a CPU profile" \
  env PROVANT_SLOT_PROFILE=1 "${GO_SCOPE[@]}" go test -count=1 -v -run '^(TestSlotMaps|TestSlotProbe|TestSlotStack|TestSlotThreads|TestSlotStartFails|TestSlotSettings|TestSlotProfile)$' ./internal/core/
show '(SLOT-|PASS )'
step "deep and long inputs through the gateway: 200 and one ledger row each" \
  env PROVANT_DEEP_TEST=1 PROVANT_TEST_DB=sqlite "${GO_SCOPE[@]}" go test -count=1 -timeout 30m -v -run '^TestDeepInputs$' ./internal/gateway/
show 'PASS '

# ---- Speed

step "weighted choice: equal shares over 300,000 draws, also with one target failed" go run ./cmd/weighted -app core/app -check
show '^(\| p/|[a-z].*:$)'
step "bench: exec, lib, and lib through a handle" \
  go_test -run XXX -bench 'Admit|Charge|LedgerStep|UsageView|StreamFeed' -benchtime 2000x -count 3 ./internal/core/
show '^Benchmark'
# The targets are judged on the fastest run, because load from other processes only adds time
# (scripts/bench-judge.py, tested by scripts/test-bench-judge.sh). scripts/bench-targets.sh repeats
# a round of 7 runs, at most 4 rounds, only when it missed on a busy machine (a load average of at
# least half its CPUs); a round that misses on a machine not busy fails at once.
step "bench judge: decides on the fastest run, repeats a missed round only on a busy machine" ./scripts/test-bench-judge.sh
show '^(LedgerStep.*fastest|control|rounds|PASS)'
step "bench targets: admit under 200 us, ledger_step under 50 us (lib, through a handle)" \
  ./scripts/bench-targets.sh "$LOG/bench_targets_runs.log" AdmitLibHandle=200000 LedgerStepLibHandle=50000 -- \
  "${GO_SCOPE[@]}" go test -run XXX -bench 'AdmitLibHandle|LedgerStepLibHandle' -benchtime 2000x -count 7 ./internal/core/
show '(^round| run [0-9]+:|fastest|FAIL)'
step "bench: a core slot costs at most 3 % of time and 5 % of CPU over a direct call" \
  env BENCH_SLOTS_TABLE="$LOG/bench-slots-table.md" ./scripts/bench-slots.sh
show '^(RUN|slot cost| *\|)'

# ---- The gateway and the store on both databases

step "gateway and store tests on SQLite" env PROVANT_TEST_DB=sqlite "${GO_SCOPE[@]}" go test -count=1 -v ./internal/gateway/ ./internal/store/
show '--- (PASS|FAIL)' | head -60
show '(only load, unload, report and \*_h|PASS one load at start|PASS reports by|PASS report chunks)'

pg_up() {
  docker run -d --name "$PG_NAME" -v "$PG_VOL:/var/lib/postgresql/data" -e POSTGRES_PASSWORD=accept \
    -p "127.0.0.1:$PG_PORT:5432" postgres:16-alpine >/dev/null || return 1
  for _ in $(seq 1 60); do
    docker exec "$PG_NAME" pg_isready -U postgres >/dev/null 2>&1 && sleep 1 && return 0
    sleep 1
  done
  return 1
}
step "postgres container on 127.0.0.1:$PG_PORT" pg_up
step "gateway and store tests on Postgres" env PROVANT_TEST_DB="$PG_URL" "${GO_SCOPE[@]}" go test -count=1 -v ./internal/gateway/ ./internal/store/
show '--- (PASS|FAIL)' | head -60
show '(only load, unload, report and \*_h|PASS one load at start|PASS reports by|PASS report chunks|PASS group commit|PASS ledger batch)'
step "migrations: 3 processes at once on a fresh Postgres database" ./scripts/test-migrate-concurrent.sh "$PG_URL"
show '^(migration applied|process|PASS)'
step "backup and restore on SQLite: the same report afterwards" ./scripts/test-backup-restore.sh sqlite
show '^PASS'
step "backup and restore on Postgres: the same report afterwards" ./scripts/test-backup-restore.sh postgres "$PG_URL"
show '^PASS'
step "restore.sh keeps the charges that are only in SQLite's WAL" ./scripts/test-restore-wal.sh
show 'PASS '
step "observability: /metrics, the names in deploy/, promtool, /readyz, JSON logs" ./scripts/test-observability.sh "$PG_URL" "$PG_NAME"
show '^(/metrics|deploy/|readyz|SUCCESS|[0-9]+ request lines|PASS)'
step "two replicas on one Postgres: 200 parallel charges, webhooks once, health shared" \
  env PROVANT_TEST_DB="$PG_URL" "${GO_SCOPE[@]}" go test -count=1 -v -run TestTwoReplicas ./test/replicas/
show '^(two replicas|health shared)'

# ---- Requests, keys and limits

step "SigV4: the vectors of the AWS test suite, a Bedrock path, the region of a host" go_test -count=1 -v -run 'SigV4|RegionOfHost' ./internal/cloudauth/
step "OAuth: service account to token, cached, refreshed, errors" go_test -count=1 -v -run 'TestToken' ./internal/cloudauth/
step "admin token rotation: by reload, SIGHUP and restart" go_test -count=1 -v -run '^TestAdminTokenFileRotation$' ./test/process/
show 'PASS '
step "authentication comes before any other answer, repeated failures are blocked" \
  env PROVANT_TEST_DB=sqlite PROVANT_REQUIRE_SDK=1 "${GO_SCOPE[@]}" go test -count=1 -v -run '^(TestAuthFirst|TestAuthFailBlock)$' ./internal/gateway/
show 'PASS '
request_ids() {
  go_test_both -count=1 -v -run '^(TestRequestIDNotAKey|TestRequestIDRateLimits|TestIdempotencyKey)$' ./internal/gateway/ &&
    PROVANT_TEST_DB="$PG_URL" "${GO_SCOPE[@]}" go test -count=1 -v -run '^TestIdempotencyReplicas$' ./test/process/
}
step "X-Request-Id never saves a charge, Idempotency-Key does" request_ids
show 'PASS |^== '
step "labels, users and ids that no database can store: 400 before the upstream" \
  go_test_both -count=1 -v -run '^(TestBoundaryFields|TestBoundaryEndpoints|TestNulLabelMoney)$' ./internal/gateway/
show 'PASS |^== '
step "drain: SIGTERM and SIGINT let requests finish, the timeout cuts and charges them" \
  go_test_both -count=1 -v -run '^(TestDrain|TestDrainTimeout)$' ./test/process/
show 'PASS '
after_commit() {
  go_test_both -count=1 -v -run '^(TestSequentialAfterDone|TestStreamEndChargeFails)$' ./internal/gateway/ &&
    go_test_both -count=1 -v -run '^(TestStreamEndKill|TestStreamEndTerm)$' ./test/process/
}
step "a stream's last event is sent after its charge is committed" after_commit
show 'PASS |^== '
outbox() {
  go_test_both -race -count=1 -v -run '^(TestOutbox|TestOutboxClaimRace|TestOutboxGroupOrder)$' ./internal/store/ &&
    go_test_both -race -count=1 -v -run '^(TestOutboxRetries|TestOutboxDeadRetry|TestWebhookRedirectNotFollowed)$' ./internal/gateway/ &&
    go_test_both -count=1 -v -timeout 20m -run '^(TestOutboxReceiverDown|TestOutboxLoad|TestOutboxKill|TestOutboxTerm|TestOutboxReplicas|TestRefusalOutboxCommit)$' ./test/process/
}
step "webhook outbox: no event lost or sent twice by a slow receiver, a kill or two replicas" outbox
show 'PASS |^== '
plans() {
  go_test_both -race -count=1 -v -run '^TestPlanUnknown$' ./internal/gateway/ &&
    go_test_both -count=1 -v -timeout 10m -run '^(TestPlanRollout|TestPlanRemoved)$' ./test/process/
}
step "plans a replica's file lacks: its users get 403, all else is applied" plans
show 'PASS |^== '
stripe() {
  go_test_both -race -count=1 -v -run '^(TestExportStripeMidPage|TestExportLease|TestExportStripeMeterValues|TestExportStripe|TestExportConcurrent|TestMoneyExportAmounts)$' ./internal/gateway/ &&
    ( export PROVANT_EXPORT_RATE_TEST=1; go_test_both -count=1 -v -run '^TestExportStripeRate$' ./internal/gateway/ )
}
step "Stripe export: exact values in order, one lease, at least 150 events a second" stripe
show 'PASS |^== '
race_tests() {
  go_test -race -count=1 -v -run '^(TestSlotThreads|TestSlotProbe|TestLibConcurrent|TestCorpusConfig|TestExecSessionRestartConcurrent)$' ./internal/core/ &&
    go_test_both -race -count=1 -v -run '^(TestAuthFirst|TestAuthFailBlock|TestBoundaryFields|TestBoundaryEndpoints|TestNulLabelMoney|TestRequestIDNotAKey|TestRequestIDRateLimits|TestIdempotencyKey|TestOutboxRetries|TestOutboxDeadRetry|TestWebhookRedirectNotFollowed|TestProviderRedirectNotFollowed|TestPlanUnknown|TestExportStripeMidPage|TestExportLease|TestExportConcurrent|TestHealthClientErrors|TestSequentialAfterDone|TestStreamEndChargeFails|TestGroupCommit|TestGroupCommitFailure|TestExampleKeysRefused|TestErrorHygiene|TestUsageInvalid|TestDBDeadline|TestUpstreamBodyCap|TestRetryAfter|TestRetryAfterNoTarget|TestMetricsListenerTimeouts)$' ./internal/gateway/ &&
    go_test_both -race -count=1 ./internal/store/ &&
    PROVANT_TESTPROC_RACE=1 PROVANT_TEST_DB="$PG_URL" "${GO_SCOPE[@]}" go test -race -count=1 -v -run '^TestTwoReplicas$' ./test/replicas/ &&
    ( export PROVANT_TESTPROC_RACE=1; go_test_both -race -count=1 -v -run '^(TestDrain|TestDrainTimeout)$' ./test/process/ )
}
step "race detector: core, gateway, store, replicas and drain" race_tests
show '^(ok|--- PASS|== )'
app_keys() {
  ./scripts/test-init-env.sh &&
    go_test -count=1 -v -run '^(TestExampleKeysCoverRepo|TestExampleKeysRefused)$' ./internal/gateway/ &&
    go_test -count=1 -v -run '^TestExampleKeyStart$' ./test/process/
}
step "app keys: init.sh generates one, the published example keys are refused" app_keys
show 'PASS |^== '

# ---- Documents

step "README: its commands run as written, and nothing is left" env README_IMAGE="${ACCEPT_NAME_PREFIX:-accept-}provant-readme:test" ./scripts/test-readme.sh
show '^(PASS|FAIL) '
docs() { ./scripts/check-docs.sh && ./scripts/check-docs-selfcheck.sh; }
step "documents: migrations, tables, links, the openapi command, file modes" docs
show '^(PASS|FAIL) |: (FAILS|PASS)'
docs_claims() { ./scripts/check-docs-claims.sh && ./scripts/check-docs-claims-selfcheck.sh; }
step "documents: only what is proved is called proved, the estimate is stated" docs_claims
show '^(PASS|FAIL) |: (FAILS|PASS)'
laws() { ./scripts/check-laws.sh && ./scripts/check-laws-selfcheck.sh; }
step "documents: the laws they name and count are those of the core" laws
show '^(PASS|FAIL) |: (FAILS|PASS)'
step "documents: every table row has its header's columns" ./scripts/check-md-tables.py README.md CONTRIBUTING.md SECURITY.md docs/*.md core/README.md core/docs/*.md
show '^(tables|bad rows)'
step "documents: the environment variables are those the code reads" ./scripts/check-env-table.sh
show '^PASS '

# ---- Behaviour of the gateway

step "health: a provider's 400s leave a deployment up, its 500s pause it" env PROVANT_TEST_DB=sqlite "${GO_SCOPE[@]}" go test -count=1 -v -run '^TestHealthClientErrors$' ./internal/gateway/
show 'PASS '
step "redirects are not followed, by providers or webhooks" env PROVANT_TEST_DB=sqlite "${GO_SCOPE[@]}" go test -count=1 -v -run 'TestClientDoesNotFollow|TestNoFollowingClientsInRuntime|TestProviderRedirectNotFollowed|TestWebhookRedirectNotFollowed' ./internal/outbound/ ./internal/gateway/
show 'PASS '
step "config: members in any order, a duplicate member refused" go_test -count=1 -v -run '^TestSortedConfigStarts$' ./test/process/
show 'PASS '
step "config: an unknown field is warned about by its path" go_test -count=1 -v -run '^TestConfigUnknownFields$' ./internal/gateway/
show 'PASS '
step "missing or refused usage: answered, and charged by the estimate" go_test_both -count=1 -v -run '^TestUsageInvalid$' ./internal/gateway/
show 'PASS |^== '
step "huge exponents on every endpoint: the same answer in exec and lib, in time" go_test -count=1 -v -run '^TestHugeExponentEndpoints$' ./internal/gateway/
show 'PASS '
step "errors show no upstream body, address, database text or secret" go_test_both -count=1 -v -run '^TestErrorHygiene$' ./internal/gateway/
show 'PASS |^== '
step "ledger.csv: no cell can start a formula" go_test_both -count=1 -v -run '^(TestLedgerCSVInjection|TestCSVText)$' ./internal/gateway/
show 'PASS |^== '
step "timeouts: the metrics listener, every database call of a request" go_test_both -count=1 -v -run '^(TestMetricsListenerTimeouts|TestDBDeadline)$' ./internal/gateway/
show 'PASS |RUN |^== '
body_cap() {
  go_test_both -count=1 -v -run '^TestUpstreamBodyCap$' ./internal/gateway/ &&
    go_test -count=1 -v -run '^TestUpstreamBodyCapRSS$' ./test/process/
}
step "an answer over the upstream body cap: 502 or the next target, memory bounded" body_cap
show 'PASS |^== '
exec_restart() {
  go_test -race -count=1 -v -run '^(TestExecSessionRestart|TestExecSessionRestartConcurrent)$' ./internal/core/ &&
    go_test -count=1 -v -run '^TestExecSessionRestartE2E$' ./test/process/
}
step "exec mode: a core session that dies is restarted, with its configs" exec_restart
show 'PASS '
step "Retry-After: whole seconds, from the limit, the upstream or the resting target" go_test_both -count=1 -v -run '^(TestRetryAfter|TestRetryAfterNoTarget)$' ./internal/gateway/
show 'PASS |^== '
step "amount headers are the exact fractions of the ledger" go_test_both -count=1 -v -run '^TestExactAmountHeaders$' ./internal/gateway/
show 'PASS |^== '
step "a virtual key's user is the user the upstream gets" go_test_both -count=1 -v -run '^TestVirtualKeyUser$' ./internal/gateway/
show 'PASS |^== '
step "routes: /v1/models/{id}, a JSON 404, openapi.yaml has every route" go_test -count=1 -v -run '^(TestRoutesDocumented|TestModelsAndUnknownPaths)$' ./internal/gateway/
show 'PASS '
step "user ids that start with key: are refused" go_test_both -count=1 -v -run '^TestReservedUserIDs$' ./internal/gateway/
show 'PASS |^== '
step "licensing: the licence files, the versions built in, relinking with another GMP" ./scripts/check-licensing.sh
show '.'

# ---- Streams

step "stream ends: each kind is charged once, by usage or by the estimate" lib_and_exec go_test_both -count=1 -v -run '^(TestStreamEndsCharged|TestStreamCompleteSameAsRaw)$' ./internal/gateway/
show 'PASS |^== '
step "a stream that ends before any content is not charged" lib_and_exec go_test_both -count=1 -v -run '^TestStreamNotChargedBeforeContent$' ./internal/gateway/
show 'PASS |^== '
step "a stream that contradicts itself is refused when read whole" lib_and_exec go_test_both -count=1 -v -run '^TestStreamContradictionOneShot$' ./internal/gateway/
show 'PASS |^== '
step "a stream that contradicts itself ends with upstream_malformed and is charged" lib_and_exec go_test_both -count=1 -v -run '^TestStreamContradiction$' ./internal/gateway/
show 'PASS |^== '
step "stream ends under the race detector" go_test_both -race -count=1 -v -run '^(TestStreamEndsCharged|TestStreamDisconnectRace|TestStreamEndChargeFails)$' ./internal/gateway/
show 'PASS |^== '
big_streams() {
  go_test -count=1 -v -run '^TestNoRawStream$' ./internal/gateway/ &&
    go_test -count=1 -timeout 1200s -v -run '^TestBigStreamRSS$' ./test/process/
}
step "200 MB streams and lines: one row or none, under 512 MiB of memory" big_streams
show 'PASS '
estimates_shown() {
  go_test_both -count=1 -v -run '^TestEstimateShown$' ./internal/gateway/ &&
    go_test_both -count=1 -v -run '^TestEstimatedParts$' ./internal/store/
}
step "an estimated charge is marked wherever it is shown" estimates_shown
show 'PASS |^== '
content_cap() {
  echo "== lib"; go_test_both -count=1 -timeout 1200s -v -run '^(TestStreamContentCapEnv|TestStreamContentCap|TestStreamContentCapOff)$' ./internal/gateway/ || return 1
  echo "== exec"; ( export PROVANT_CORE=exec; go_test_both -count=1 -timeout 1200s -v -run '^(TestStreamContentCap|TestStreamContentCapOff)$' ./internal/gateway/ ) || return 1
  echo "== store"; go_test_both -count=1 -v -run '^TestStreamEnd$' ./internal/store/ || return 1
  echo "== process"; go_test -count=1 -timeout 1200s -v -run '^(TestStreamCapRSS|TestStreamContentCapStart)$' ./test/process/
}
step "a stream over PROVANT_MAX_STREAM_CONTENT_MB is cut and charged, memory bounded" content_cap
show 'PASS |^== '
step "memory of stream sessions: large tool calls, texts and events" go_test -count=1 -timeout 1800s -v -run '^(TestSessionMemoryRSS|TestStreamCapRSS|TestBigStreamRSS)$' ./test/process/
show 'PASS '
step "request members: passed, translated or refused by name in each provider format" go_test -count=1 -v -run '^(TestParamsPerDialect|TestParamsMixedRoute)$' ./internal/gateway/
show 'PASS '
step "reply ids, creation times and usage in OpenAI's meaning" lib_and_exec go_test -count=1 -v -run '^(TestReplyStamps|TestUsageOpenAIMeaning)$' ./internal/gateway/
show 'PASS |^== '
step "bytes_per_token 0 is refused at start and on reload" go_test -count=1 -v -run '^TestBytesPerTokenRefused$' ./test/process/
show 'PASS '

# ---- Providers, admin API, export

step "Vertex: bearer token, URLs, a token error" go_test -count=1 -v -run 'TestVertex' ./internal/gateway/
show 'PASS '
step "Bedrock: signed Invoke and Converse calls" go_test -count=1 -v -run 'TestBedrockSigV4' ./internal/gateway/
show 'PASS '
step "Azure OpenAI and Foundry: header and URLs" go_test -count=1 -v -run 'TestAzureShape' ./internal/gateway/
show 'PASS '
step "OpenAPI 3.1: valid, every admin route, openapi.yaml current" go_test -count=1 -v -run 'TestOpenAPI' ./internal/gateway/
show 'PASS '
step "MCP over stdio: tools listed, a read, a change in the database" go_test -count=1 -v -run 'TestMCPStdio' ./internal/gateway/
show 'PASS '
step "MCP over HTTP: 401 without an admin token, tools, a call" go_test -count=1 -v -run 'TestMCPHTTP' ./internal/gateway/
show 'PASS '
step "audit log: a row for every change over REST and MCP, none for a read" go_test -count=1 -v -run 'TestAuditREST|TestMCP|TestAudit' ./internal/gateway/ ./internal/store/
show 'PASS '
step "admin tokens: scopes, rotation by reload, token ids in the audit log" go_test -count=1 -v -run 'TestAdminTokenScopes' ./internal/gateway/
show 'PASS '
step "limits: body, headers, streams, upstream timeout, admin rate, failed logins" go_test -count=1 -v -run 'TestLimits' ./internal/gateway/
show 'PASS '
step "metrics, readiness and built-in TLS" go_test -count=1 -v -run 'TestMetricsHealth|TestTLS' ./internal/gateway/
show 'PASS '
step "redaction: no secret or prompt in logs, metrics, webhooks, answers or the database" go_test -count=1 -v -run 'TestRedaction' ./internal/gateway/
show 'PASS '
step "virtual keys: names, expiry, revocation, rotation, limits, report by key" go_test -count=1 -v -run 'TestVirtualKeys|TestKeyLimits|TestKeyChargeBoth|TestReportByKey' ./internal/gateway/
show 'PASS '
step "/v1/models by allow-list, /v1/responses to a Responses target" go_test -count=1 -v -run 'TestModels|TestResponses$' ./internal/gateway/
show 'PASS '
step "/v1/responses to a chat target: the stream's events, its charge, refused fields" go_test -count=1 -v -run 'TestResponsesChatTarget' ./internal/gateway/
show 'PASS '
step "/v1/embeddings: inputs, limits, charge and ledger row" go_test -count=1 -v -run 'TestEmbeddings' ./internal/gateway/
show 'PASS '
step "meter values: fractions carried, the same values after a crash" go_test -count=1 -v -run 'TestExportStripeMeterValues' ./internal/gateway/
show 'PASS '
step "billing export under the race detector: retries, a crash, totals equal the ledger" go_test -race -count=1 -v -run 'TestExport' -skip 'TestExportStripeRate' ./internal/gateway/
show 'PASS '

# The steps above use the run's Postgres; it is removed here.
pg_down() { docker rm -fv "$PG_NAME" && docker volume rm "$PG_VOL"; }
step "postgres container and its volume removed" pg_down

live_check_offline() {
  set -e
  bash -n scripts/live-check.sh
  if command -v shellcheck >/dev/null; then shellcheck scripts/live-check.sh; echo "shellcheck: clean"; else echo "shellcheck: not installed"; fi
  local out
  out=$(env -u AWS_ACCESS_KEY_ID -u AWS_SECRET_ACCESS_KEY -u AWS_REGION -u AZURE_OPENAI_ENDPOINT \
    -u AZURE_OPENAI_API_KEY -u AZURE_OPENAI_DEPLOYMENT LIVE_PORT="$PORT_LIVE" ./scripts/live-check.sh)
  echo "$out"
  grep -q 'SKIP  bedrock' <<<"$out"
  grep -q 'SKIP  azure' <<<"$out"
  # The local mock upstream stands in for Azure OpenAI: no real cloud is called.
  go build -o "$LOG/mockupstream" ./cmd/mockupstream
  MOCK_LISTEN="127.0.0.1:$PORT_LIVE_MOCK" "$LOG/mockupstream" >"$LOG/live-mock.log" 2>&1 &
  local mp=$!
  sleep 1
  local key="mock-azure-$$"
  local rc=0
  out=$(AZURE_OPENAI_ENDPOINT="http://127.0.0.1:$PORT_LIVE_MOCK" AZURE_OPENAI_API_KEY="$key" AZURE_OPENAI_DEPLOYMENT=mock-live \
    LIVE_PORT="$PORT_LIVE" ./scripts/live-check.sh) || rc=$?
  kill "$mp" 2>/dev/null || true; wait "$mp" 2>/dev/null || true
  rm -f "$LOG/mockupstream"
  echo "$out"
  [ "$rc" = 0 ]
  [ "$(grep -c '^PASS' <<<"$out")" = 4 ]
  if grep -q "$key" <<<"$out"; then echo "the key was printed"; return 1; fi
  echo "live-check against the local mock as Azure: 4 calls PASS, the key not printed"
}
step "live-check.sh: skips without credentials, runs against a local mock" live_check_offline
show '^(PASS|SKIP|shellcheck|live-check)'

# ---- The image and the compose stack

step "docker compose up --build, with the mock provider" "${COMPOSE[@]}" up -d --build

through_compose() {
  set -e
  set -a; . ./.env; set +a
  local base="http://127.0.0.1:$GW_PORT"
  for _ in $(seq 1 60); do curl -fsS "$base/healthz" >/dev/null 2>&1 && break; sleep 1; done
  docker image inspect "$IMAGE" --format '{{.Config.Env}}' | grep -q 'PROVANT_CORE=lib'
  curl -fsS -o /dev/null -X POST "$base/v1/admin/users" -H "Authorization: Bearer $PROVANT_ADMIN_TOKEN" \
    -H 'content-type: application/json' -d '{"id":"compose-user","plan":"pro"}' || true
  local out; out=$(mktemp)
  local code
  code=$(curl -sS -o "$out" -D "$out.h" -w '%{http_code}' "$base/v1/chat/completions" \
    -H "Authorization: Bearer $PROVANT_APP_KEY" -H 'content-type: application/json' -H 'X-Label-Team: accept' \
    -d '{"model":"default","max_tokens":64,"user":"compose-user","messages":[{"role":"user","content":"hello through compose"}]}')
  echo "status $code"
  grep -i '^x-provant' "$out.h"
  cat "$out"; echo
  [ "$code" = 200 ]
  grep -qi '^x-provant-charge:' "$out.h"
  grep -q 'Hello from mock' "$out"
  curl -fsS "$base/v1/admin/users/compose-user/usage" -H "Authorization: Bearer $PROVANT_ADMIN_TOKEN"; echo
  "${COMPOSE[@]}" logs provant 2>&1 | grep -E 'core: lib'
  rm -f "$out" "$out.h"
}
step "a request through the compose stack" through_compose
show '^(status|x-provant|X-Provant|.*core: lib)'
step "the image holds the licence files and the versions docs/LICENSING.md gives" ./scripts/check-image-licensing.sh "$IMAGE"
show '.'
step "docker compose down" "${COMPOSE[@]}" down -v --remove-orphans
[ -z "$ACCEPT_NAME_PREFIX" ] || step "image $IMAGE removed" docker rmi "$IMAGE"

nothing_left() {
  set -e
  local left
  if [ -n "$ACCEPT_NAME_PREFIX" ]; then
    # Every object named with the run's prefix (scripts/test-readme.sh's stack and image too).
    left=$(docker ps -a --format 'container {{.Names}}' | grep -E "^container $ACCEPT_NAME_PREFIX" || true
           docker volume ls --format 'volume {{.Name}}' | grep -E "^volume $ACCEPT_NAME_PREFIX" || true
           docker network ls --format 'network {{.Name}}' | grep -E "^network $ACCEPT_NAME_PREFIX" || true
           docker images --format 'image {{.Repository}}:{{.Tag}}' | grep -E "^image $ACCEPT_NAME_PREFIX" || true)
  else
    left=$(docker ps -a --format 'container {{.Names}}' | grep -E "^container ($PG_NAME|$PROJECT-|provant-readme-)" || true
           docker volume ls --format 'volume {{.Name}}' | grep -E "^volume ($PG_VOL|($PROJECT|provant-readme)_)" || true
           docker network ls --format 'network {{.Name}}' | grep -E "^network ($PROJECT|provant-readme)_" || true)
  fi
  echo "containers, volumes, networks, images of the run left: [${left}]"
  [ -z "$left" ] || return 1
  local now extra=""
  now=$(listeners_in_range | tr '\n' ' ')
  for p in $now; do case " $LISTENERS_BEFORE " in *" $p "*) ;; *) extra="$extra $p" ;; esac; done
  echo "listeners on $ACCEPT_PORT_BASE-$((ACCEPT_PORT_BASE + 99)) before the run: [${LISTENERS_BEFORE% }], now: [${now% }], new: [${extra# }]"
  [ -z "$extra" ] || return 1
  if [ -n "$ACCEPT_NAME_PREFIX" ]; then
    local img
    img=$(docker image inspect ghcr.io/splox-hq/provant:local --format '{{.Id}}' 2>/dev/null || echo none)
    echo "ghcr.io/splox-hq/provant:local before the run: ${LOCAL_IMAGE_BEFORE:0:19}, now: ${img:0:19}"
    [ "$img" = "$LOCAL_IMAGE_BEFORE" ] || return 1
  fi
  echo "nothing of the acceptance run left"
}
step "nothing of the run is left: containers, volumes, networks, images, listeners" nothing_left
show '^(containers|listeners|ghcr.io/splox-hq/provant:local|nothing)'
if [ "$proofs_last" = 1 ]; then check_proofs; fi
echo "ALL PASS"
