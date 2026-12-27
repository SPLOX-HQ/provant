#!/usr/bin/env bash
# Prepares a checkout to run: the core (core/app and core/lib), the static binaries in dist/,
# provant.json from the example, .env with random secrets (the admin token and the app key among
# them), and empty provider key files in secrets/ for you to fill.
# Nothing is overwritten that already exists; a .env without an app key gets one added. No secret
# is printed.
set -euo pipefail
cd "$(dirname "$0")/.."

# The core, built from core/, as core/app (PROVANT_CORE=exec) and as the static library
# core/lib/libprovantcore.a linked into provant (PROVANT_CORE=lib, the default). An unchanged core is
# not compiled again.
./scripts/build-core.sh

# provant and mockupstream, statically linked (cgo, the core inside), into dist/ for the image.
./scripts/build.sh

# provant.json may hold app keys: only its owner may read it. The image runs as uid 65532. So that the
# container can read the file, root gives it to that uid; for another user, .env gets PROVANT_UID below.
if [ ! -f provant.json ]; then
  (umask 077 && cp provant.example.json provant.json)
  chmod 600 provant.json
  if [ "$(id -u)" = 0 ]; then chown 65532:65532 provant.json; fi
  echo "provant.json created from provant.example.json (mode 600)"
fi

mkdir -p secrets
chmod 700 secrets
for f in anthropic.key openrouter.key; do
  [ -f "secrets/$f" ] || { : > "secrets/$f"; chmod 644 "secrets/$f"; echo "secrets/$f created (empty: put the provider key in it)"; }
done

# .env with random secrets, or the app key added to an older .env (scripts/init-env.sh).
scripts/init-env.sh "$(pwd)"
if [ "$(id -u)" != 0 ] && [ -O provant.json ] && ! grep -q '^PROVANT_UID=' .env; then
  echo "PROVANT_UID=$(id -u)" >> .env
  echo ".env: PROVANT_UID=$(id -u) added, so that the container can read your provant.json"
fi
