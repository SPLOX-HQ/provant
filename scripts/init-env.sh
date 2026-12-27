#!/usr/bin/env bash
# Writes DIR/.env (default: the checkout's) with random secrets, or adds the app key to an older
# .env that has none. Called by scripts/init.sh. Prints no secret.
#   PROVANT_ADMIN_TOKEN     an admin token with every scope
#   PROVANT_APP_KEY         the app key clients send; the configs name it as "env:PROVANT_APP_KEY"
#   PROVANT_STATE_SECRET    the HMAC secret of the stick state
#   PROVANT_WEBHOOK_SECRET  the webhook signing secret
#   POSTGRES_PASSWORD        the compose Postgres password
# An existing .env is never rewritten: only a missing PROVANT_APP_KEY line is appended.
set -euo pipefail
dir="${1:-$(cd "$(dirname "$0")/.." && pwd)}"
env="$dir/.env"
rnd() { head -c "$1" /dev/urandom | od -An -tx1 | tr -d ' \n'; }
if [ ! -f "$env" ]; then
  umask 077
  {
    echo "PROVANT_ADMIN_TOKEN=$(rnd 24)"
    echo "PROVANT_APP_KEY=sk-app-$(rnd 24)"
    echo "PROVANT_STATE_SECRET=$(rnd 32)"
    echo "PROVANT_WEBHOOK_SECRET=$(rnd 32)"
    echo "POSTGRES_PASSWORD=$(rnd 16)"
  } >"$env"
  echo ".env written (the admin token is PROVANT_ADMIN_TOKEN and the app key PROVANT_APP_KEY in .env)"
elif ! grep -q '^PROVANT_APP_KEY=.' "$env"; then
  # An older .env: add the app key the configs now name as "env:PROVANT_APP_KEY", nothing else.
  [ -z "$(tail -c 1 "$env")" ] || echo >>"$env"
  echo "PROVANT_APP_KEY=sk-app-$(rnd 24)" >>"$env"
  echo ".env: PROVANT_APP_KEY added (a generated app key: give it to your clients)"
fi
