#!/usr/bin/env bash
# Runs the README as a reader would: the blocks marked
# `<!-- readme-test: NAME -->`, exactly as written, in the order they appear in README.md (the
# quickstart) and then in docs/REFERENCE.md (the admin examples), the teardown, `down`, last, in
# this checkout and in one shell session: each block starts with the environment the previous one
# left. The README starts a published image from a fresh clone; here the `git clone` line is left out, the image
# is built from this checkout and the port is README_PORT, so the test covers the code beside it. Only environment variables differ from a reader's run:
#   PROVANT_PORT         the port compose publishes  (README_PORT, default PORT_README of scripts/ports.sh)
#   COMPOSE_PROJECT_NAME  the compose project         (${ACCEPT_NAME_PREFIX}provant-readme)
#   PROVANT_IMAGE        the image compose builds    (README_IMAGE, removed afterwards; default
#                         ghcr.io/splox-hq/provant:local, kept)
#   PATH                  a curl in front of the real one that writes each call's status to a log
# It fails unless every block exits 0, the curl and SDK blocks print the mock's answer, every curl
# call answers 2xx, and nothing of the stack is left afterwards. Then it runs ./scripts/init.sh on
# the same fresh checkout and checks the modes of the files init.sh and init-env.sh wrote.
#
# The checkout's .env, provant.json and secrets/ are moved aside while it runs, so init.sh starts
# as on a fresh clone, and put back afterwards; a ledger.csv the blocks write is removed. Keys and
# tokens in the output are masked.
set -uo pipefail
cd "$(dirname "$0")/.."
ROOT=$(pwd)
. scripts/ports.sh
export PROVANT_PORT="${README_PORT:-$PORT_README}"
export COMPOSE_PROJECT_NAME="${ACCEPT_NAME_PREFIX}provant-readme"
export PROVANT_IMAGE="${README_IMAGE:-ghcr.io/splox-hq/provant:local}"
# An image named for this run (README_IMAGE) is removed afterwards; the default one is kept.

for t in docker python3 jq curl; do
  command -v "$t" >/dev/null || { echo "test-readme: $t is needed" >&2; exit 1; }
done

WORK=$(mktemp -d)
SAVED="$WORK/saved"
mkdir -p "$SAVED" "$WORK/bin"
had_csv=0; [ -e ledger.csv ] && had_csv=1
for f in .env provant.json secrets; do
  [ -e "$f" ] && mv "$f" "$SAVED/"
done
restore() {
  docker compose -f docker-compose.mock.yml down -v --remove-orphans >/dev/null 2>&1 || true
  rm -rf .env provant.json secrets
  for f in .env provant.json secrets; do
    [ -e "$SAVED/$f" ] && mv "$SAVED/$f" .
  done
  [ "$had_csv" = 1 ] || rm -f ledger.csv
  [ -z "${README_IMAGE:-}" ] || docker rmi "$README_IMAGE" >/dev/null 2>&1 || true
  rm -rf "$WORK"
}
trap restore EXIT

# The curl in front: the real curl, plus one line per call in $WORK/curl.log (curl >= 8.3).
CURL_LOG="$WORK/curl.log"
REAL_CURL=$(command -v curl)
cat >"$WORK/bin/curl" <<EOF
#!/bin/sh
exec "$REAL_CURL" "\$@" -w '%output{>>$CURL_LOG}%{http_code} %{method} %{url_effective}\n'
EOF
chmod +x "$WORK/bin/curl"
export PATH="$WORK/bin:$PATH"

# The marked blocks, in order, the teardown last: NN-NAME.sh or NN-NAME.py.
python3 - "$WORK" <<'EOF'
import re, sys
work = sys.argv[1]
blocks = []
for doc in ("README.md", "docs/REFERENCE.md"):
    lines = open(doc).read().split("\n")
    i = 0
    while i < len(lines):
        m = re.match(r"<!-- readme-test: ([a-z]+)", lines[i])
        if m:
            j = i + 1
            fence = re.match(r"```(sh|python)\s*$", lines[j])
            if not fence:
                sys.exit(f"{doc}:{j+1}: a readme-test marker must be followed by a sh or python block")
            k = j + 1
            while lines[k] != "```":
                k += 1
            blocks.append((m.group(1), fence.group(1), "\n".join(lines[j+1:k]) + "\n"))
            i = k
        i += 1
blocks = [b for b in blocks if b[0] != "down"] + [b for b in blocks if b[0] == "down"]
names = [b[0] for b in blocks]
for need in ("up", "curl", "sdk", "admin", "down"):
    if need not in names:
        sys.exit(f"README.md and docs/REFERENCE.md have no readme-test block named {need}")
for n, (name, lang, body) in enumerate(blocks):
    ext = "sh" if lang == "sh" else "py"
    if name == "up":
        body, k = re.subn(r"(?m)^(git clone|export PROVANT_IMAGE=).*\n", "", body)
        if k != 2 or body.count("--no-build") != 1:
            sys.exit("the up block no longer clones, names the image and starts it")
        body = body.replace("--no-build", "--build") + "curl -fsS --retry 60 --retry-all-errors --retry-delay 2 http://localhost:$PROVANT_PORT/readyz\n"
    if name == "curl":
        body = body.replace("localhost:8096", "localhost:$PROVANT_PORT")
    open(f"{work}/{n:02d}-{name}.{ext}", "w").write(body)
EOF
[ $? = 0 ] || exit 1

mask() { sed -E 's/(sk-(app|u)-)[A-Za-z0-9_-]{6,}/\1<masked>/g; s/("(key|token|secret)" *: *")[^"]+/\1<masked>/g'; }

STATE="$WORK/state"
export -p >"$STATE"
fail=0
for b in "$WORK"/[0-9][0-9]-*; do
  name=$(basename "$b"); name=${name#??-}; name=${name%.*}
  echo "== block $name"
  echo "== block $name" >>"$CURL_LOG"
  case "$b" in
    *.sh) bash -c 'set -eo pipefail; . "$1"; . "$2"; export -p > "$1"' _ "$STATE" "$b" 2>&1 | mask | tee "$WORK/out-$name" ;;
    *.py) bash -c '. "$1"; exec python3 "$2"' _ "$STATE" "$b" 2>&1 | mask | tee "$WORK/out-$name" ;;
  esac
  rc=${PIPESTATUS[0]}
  if [ "$rc" != 0 ]; then
    echo "FAIL block $name exited $rc"
    fail=1
    break
  fi
  echo "PASS block $name exited 0"
done

if [ $fail = 0 ]; then
  for b in curl sdk; do
    if grep -q 'Hello from mock' "$WORK/out-$b"; then
      echo "PASS the $b block printed the mock's answer"
    else
      echo "FAIL the $b block did not print the mock's answer"; fail=1
    fi
  done
  if grep -qi '^x-provant-charge:' "$WORK/out-curl"; then
    echo "PASS the curl block's answer carries X-Provant-Charge"
  else
    echo "FAIL the curl block's answer has no X-Provant-Charge header"; fail=1
  fi
  calls=$(grep -cv '^==' "$CURL_LOG")
  admin=$(sed -n '/^== block admin/,/^== block /p' "$CURL_LOG" | grep -cv '^==')
  bad=$(grep -v '^==' "$CURL_LOG" | grep -v '^2[0-9][0-9] ' || true)
  if [ -n "$bad" ]; then
    echo "FAIL calls that did not answer 2xx:"; echo "$bad"; fail=1
  else
    echo "PASS all $calls curl calls answered 2xx ($admin in the admin examples)"
  fi
  # The quickstart ran init-env.sh only; init.sh, on the same fresh checkout, writes provant.json
  # and secrets/ beside the .env it leaves as it is (its core and binary builds are no-ops after
  # the acceptance run's first step). The files are readable by their owner only;
  # provant.json belongs to the image's uid when init.sh ran as root, so a stack could read it.
  if ! ./scripts/init.sh >"$WORK/init.log" 2>&1; then
    echo "FAIL ./scripts/init.sh on the fresh checkout:"; tail -20 "$WORK/init.log"; fail=1
  fi
  want="600 $( [ "$(id -u)" = 0 ] && echo 65532 || id -u)"
  perms="$(stat -c '%a %u' provant.json) / .env $(stat -c '%a' .env) / secrets $(stat -c '%a' secrets)"
  if [ "$(stat -c '%a %u' provant.json)" = "$want" ] && [ "$(stat -c '%a' .env)" = 600 ] && [ "$(stat -c '%a' secrets)" = 700 ]; then
    echo "PASS init.sh's files: provant.json $perms"
  else
    echo "FAIL init.sh's files: provant.json $perms (want provant.json $want, .env 600, secrets 700)"; fail=1
  fi
  left=$(docker ps -a --filter "label=com.docker.compose.project=$COMPOSE_PROJECT_NAME" --format '{{.Names}}';
         docker volume ls --filter "label=com.docker.compose.project=$COMPOSE_PROJECT_NAME" --format '{{.Name}}')
  if [ -n "$left" ]; then
    echo "FAIL left after the down block: $left"; fail=1
  else
    echo "PASS the stack is down (no container or volume of $COMPOSE_PROJECT_NAME)"
  fi
fi
[ $fail = 0 ] && echo "PASS README quickstart, SDK snippet and admin examples ran verbatim"
exit $fail
