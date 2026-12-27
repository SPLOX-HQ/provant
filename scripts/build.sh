#!/usr/bin/env bash
# Builds dist/provant and dist/mockupstream as static binaries: cgo links the core library
# (core/lib, from scripts/build-core.sh) and the Lean runtime into provant, and the glibc parts
# are linked statically too, so the image can be FROM scratch.
set -euo pipefail
cd "$(dirname "$0")/.."
[ -f core/lib/libprovantcore.a ] || { echo "core/lib/libprovantcore.a missing: run scripts/build-core.sh" >&2; exit 1; }
mkdir -p dist
# glibc warns that getaddrinfo/dlopen in a static binary need the shared libc at runtime; the
# netgo and osusergo tags keep Go off those paths, and the core never calls them.
# The go command does not see a change of the library itself: its checksum in the flags is what makes
# it link again.
core=$(sha256sum core/lib/libprovantcore.a | cut -d' ' -f1)
CGO_ENABLED=1 go build -trimpath -tags netgo,osusergo \
  -ldflags "-s -w -linkmode external -extldflags \"-static\" -X main.coreLibrary=$core" -o dist/provant ./cmd/provant 2>&1 \
  | sed -E '/statically linked applications requires at runtime|in function|^\/usr\/bin\/ld: .*warning|^# github.com\/SPLOX-HQ\/provant\/cmd\/provant/d'
CGO_ENABLED=0 go build -trimpath -ldflags '-s -w' -o dist/mockupstream ./cmd/mockupstream
# The image has no package manager: it gets a CA bundle (the Docker build takes its own).
[ -n "${PROVANT_NO_CA:-}" ] || cp /etc/ssl/certs/ca-certificates.crt dist/ca-certificates.crt
# Static: no program interpreter and no dynamic section (readelf from binutils; `file` is not in
# every build image, golang:1.26.12 has none).
if readelf -lW dist/provant | grep -q 'INTERP' || readelf -dW dist/provant | grep -q 'NEEDED'; then
  echo "dist/provant is not static" >&2; exit 1
fi
echo "dist/provant ($(du -h dist/provant | cut -f1), static) and dist/mockupstream built"
