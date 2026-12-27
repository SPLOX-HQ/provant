#!/usr/bin/env bash
# Relinks the static provant binary with a GMP or a glibc of your own (LGPL-3.0 section 4 for GMP,
# LGPL-2.1 section 6 for glibc; docs/LICENSING.md): the same go build as scripts/build.sh, from the
# repo's sources and the core archives in core/lib (scripts/build-core.sh builds them from core/),
# with the libraries you name linked instead of the shipped ones.
#
#   scripts/relink.sh [--gmp PATH/libgmp.a] [--glibc DIR] [-o OUT]
#
#   --gmp FILE    a static GMP archive (e.g. built from gmp-6.3.0 with ./configure --enable-static
#                 --disable-shared): linked instead of core/lib/libgmp.a
#   --glibc DIR   a static glibc (the lib directory of a glibc install: libc.a, libm.a, libmvec.a,
#                 libpthread.a, librt.a, libdl.a, crt1.o, crti.o, crtn.o): linked instead of the
#                 build host's
#   -o OUT        the binary to write (default dist/provant.relinked)
#
# The linker's trace (every archive and object it read) is written to OUT.trace, so you can check
# which libgmp.a and libc.a went in. The result is checked to be static, as scripts/build.sh does.
set -euo pipefail
cd "$(dirname "$0")/.."
gmp="" glibc="" out=dist/provant.relinked
while [ $# -gt 0 ]; do
  case "$1" in
    --gmp) gmp=$2; shift 2 ;;
    --glibc) glibc=$2; shift 2 ;;
    -o) out=$2; shift 2 ;;
    *) echo "usage: scripts/relink.sh [--gmp PATH/libgmp.a] [--glibc DIR] [-o OUT]" >&2; exit 2 ;;
  esac
done
[ -f core/lib/libprovantcore.a ] || { echo "core/lib/libprovantcore.a missing: run scripts/build-core.sh" >&2; exit 1; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
ldflags=() extld="-static -Wl,--trace"
if [ -n "$gmp" ]; then
  [ -f "$gmp" ] || { echo "--gmp $gmp: no such file" >&2; exit 1; }
  # CGO_LDFLAGS comes before internal/core's #cgo LDFLAGS on the link line, so this directory is
  # searched for -lgmp before core/lib.
  mkdir -p "$work/gmp"
  ln -s "$(cd "$(dirname "$gmp")" && pwd)/$(basename "$gmp")" "$work/gmp/libgmp.a"
  ldflags+=("-L$work/gmp")
fi
if [ -n "$glibc" ]; then
  [ -f "$glibc/libc.a" ] || { echo "--glibc $glibc: no libc.a in it" >&2; exit 1; }
  d=$(cd "$glibc" && pwd)
  ldflags+=("-L$d")
  extld="$extld -B$d/ -L$d"
fi
mkdir -p "$(dirname "$out")"
CGO_LDFLAGS="${ldflags[*]:-}" CGO_ENABLED=1 go build -trimpath -tags netgo,osusergo \
  -ldflags "-s -w -linkmode external -extldflags \"$extld\"" -o "$out" ./cmd/provant >"$out.trace" 2>&1 || {
  grep -v -E "statically linked applications requires at runtime|in function|^/usr/bin/ld: .*warning" "$out.trace" | tail -20 >&2
  exit 1
}
if readelf -lW "$out" | grep -q 'INTERP' || readelf -dW "$out" | grep -q 'NEEDED'; then
  echo "$out is not static" >&2; exit 1
fi
echo "$out: static, relinked from the repo's sources and core/lib"
for lib in libgmp.a libc.a; do
  from=$(grep -m1 -o "[^ (]*/$lib" "$out.trace" || echo '?')
  case "$from" in
    "$work/gmp/libgmp.a") from=$(cd "$(dirname "$gmp")" && pwd)/$(basename "$gmp") ;;
  esac
  sed -i "s#$work/gmp/libgmp.a#$from#g" "$out.trace"
  printf '  %s from %s\n' "$lib" "$from"
done
