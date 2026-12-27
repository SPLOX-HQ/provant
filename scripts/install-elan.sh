#!/usr/bin/env bash
# Installs elan, the Lean toolchain manager, and the toolchain core/lean-toolchain names, into
# ~/.elan (~/.elan/bin is not added to PATH). Used by CI and the Dockerfile.
#
# The release is fixed here. elan's own elan-init.sh always installs the newest one.
set -euo pipefail
cd "$(dirname "$0")/.."
version=4.5.0
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
curl -sSfL "https://github.com/leanprover/elan/releases/download/v$version/elan-$(uname -m)-unknown-linux-gnu.tar.gz" | tar -xz -C "$tmp"
"$tmp/elan-init" -y --no-modify-path --default-toolchain "$(cat core/lean-toolchain)"
