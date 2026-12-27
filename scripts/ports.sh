# Sourced by scripts/acceptance.sh and the scripts it runs: every fixed port of the acceptance run,
# as an offset from ACCEPT_PORT_BASE (default 8400), so that the whole run stays inside
# ACCEPT_PORT_BASE .. ACCEPT_PORT_BASE+99. Offsets 0-39 are the scripts' (below); 40-89 belong to
# the Go tests that run real processes (internal/testproc: test/process, test/replicas), which
# never use offset 43 (8443 is often a TLS proxy's).
# The scripts' eight ports take the first offsets of 0-39 that nothing listens on when they are
# first computed (on an idle range: 0 to 7), so that a service of the machine already on a port of
# the range is stepped over rather than collided with. They are computed once and exported
# (ACCEPT_PORTS_SET): the scripts the run starts, which source this file again while the run's own
# listeners are up, get the same ports.
# ACCEPT_NAME_PREFIX (default empty) prefixes every container, compose project, volume, network and
# built image of the run.

ACCEPT_PORT_BASE="${ACCEPT_PORT_BASE:-8400}"
ACCEPT_NAME_PREFIX="${ACCEPT_NAME_PREFIX:-}"
export ACCEPT_PORT_BASE ACCEPT_NAME_PREFIX

port() { echo $((ACCEPT_PORT_BASE + $1)); }

# port_in_use PORT: something listens on TCP PORT (any address).
port_in_use() {
  if command -v ss >/dev/null 2>&1; then
    ss -Hltn 2>/dev/null | awk '{print $4}' | grep -qE "[:.]$1\$"
  else
    (exec 3<>"/dev/tcp/127.0.0.1/$1") 2>/dev/null
  fi
}

if [ -z "${ACCEPT_PORTS_SET:-}" ] || [ "${ACCEPT_PORTS_SET}" != "$ACCEPT_PORT_BASE" ]; then
  _free=()
  for _o in $(seq 0 39); do
    port_in_use "$(port "$_o")" || _free+=("$(port "$_o")")
    [ "${#_free[@]}" -ge 8 ] && break
  done
  if [ "${#_free[@]}" -lt 8 ]; then
    echo "scripts/ports.sh: fewer than 8 free ports in $ACCEPT_PORT_BASE-$((ACCEPT_PORT_BASE + 39))" >&2
    return 1 2>/dev/null || exit 1
  fi
  PORT_PG=${_free[0]}          # the acceptance Postgres container
  PORT_COMPOSE=${_free[1]}     # the compose stack's gateway
  PORT_README=${_free[2]}      # the compose stack of scripts/test-readme.sh
  PORT_MOCK=${_free[3]}        # the mock provider of test-backup-restore.sh and test-observability.sh
  PORT_GW=${_free[4]}          # their gateway
  PORT_METRICS=${_free[5]}     # test-observability.sh's metrics listener
  PORT_LIVE_MOCK=${_free[6]}   # live-check.sh offline: the mock as Azure
  PORT_LIVE=${_free[7]}        # live-check.sh offline: its gateway
  ACCEPT_PORTS_SET=$ACCEPT_PORT_BASE
  unset _free _o
fi
export ACCEPT_PORTS_SET PORT_PG PORT_COMPOSE PORT_README PORT_MOCK PORT_GW PORT_METRICS PORT_LIVE_MOCK PORT_LIVE
