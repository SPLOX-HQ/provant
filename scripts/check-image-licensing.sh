#!/usr/bin/env bash
# The image carries LICENSE, NOTICE, THIRD_PARTY_LICENSES and docs/LICENSING.md under
# /licenses (COPY in the Dockerfile), byte for byte the repo's, and the glibc versions
# docs/LICENSING.md states for the image are the image's. The image is FROM scratch and has no
# shell: its files are read by docker create and docker export.
#
#   scripts/check-image-licensing.sh IMAGE
#
# The container it creates is named ${ACCEPT_NAME_PREFIX:-accept-}licenses-PID and removed.
set -euo pipefail
cd "$(dirname "$0")/.."
image=${1:?usage: scripts/check-image-licensing.sh IMAGE}
fail() { echo "FAIL $*"; exit 1; }
name="${ACCEPT_NAME_PREFIX:-accept-}licenses-$$"
work=$(mktemp -d)
cleanup() { docker rm -f "$name" >/dev/null 2>&1 || true; rm -rf "$work"; }
trap cleanup EXIT
docker create --name "$name" "$image" >/dev/null
docker export "$name" | tar -x -C "$work" --wildcards 'licenses/*' usr/local/bin/provant '*/libc.so.6'
for f in LICENSE NOTICE THIRD_PARTY_LICENSES; do
  [ -f "$work/licenses/$f" ] || fail "$image has no /licenses/$f"
  cmp -s "$f" "$work/licenses/$f" || fail "$image's /licenses/$f differs from the repo's"
done
[ -f "$work/licenses/LICENSING.md" ] || fail "$image has no /licenses/LICENSING.md"
cmp -s docs/LICENSING.md "$work/licenses/LICENSING.md" || fail "$image's /licenses/LICENSING.md differs from docs/LICENSING.md"
echo "$image: /licenses/LICENSE, NOTICE, THIRD_PARTY_LICENSES, LICENSING.md, each equal to the repo's"
first() { awk -v re="$1" '$0 ~ re && !n++'; }
banner() { strings "$1" | sed -n 's/^GNU C Library (.*) stable release version \([0-9.]*[0-9]\)[.,]*.*/\1/p' | first .; }
doc_version() { A="$1" C="$2" awk -F'|' '$2 ~ ENVIRON["A"] && $3 ~ ENVIRON["C"] { gsub(/ /, "", $4); print $4; exit }' docs/LICENSING.md; }
static=$(banner "$work/usr/local/bin/provant")
libc=$(find "$work" -name 'libc.so.6' | first .)
[ -n "$libc" ] || fail "$image has no libc.so.6"
shared=$(banner "$libc")
want_static=$(doc_version 'image `/usr/local/bin/provant`' 'glibc \(static\)')
want_shared=$(doc_version 'image `/usr/local/bin/provant-core`' 'glibc \(shared\)')
[ -n "$static" ] && [ "$static" = "$want_static" ] || fail "the image's provant links glibc $static, docs/LICENSING.md says $want_static"
[ -n "$shared" ] && [ "$shared" = "$want_shared" ] || fail "the image's libc.so.6 is glibc $shared, docs/LICENSING.md says $want_shared"
echo "$image: glibc $static linked into /usr/local/bin/provant, glibc $shared shared for provant-core (docs/LICENSING.md agrees)"
echo "PASS the image carries the licences under /licenses and the glibc versions docs/LICENSING.md states"
