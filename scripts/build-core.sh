#!/usr/bin/env bash
# Builds the proved core from the sources in core/, twice:
#   core/app                   the `app` binary (PROVANT_CORE=exec)
#   core/lib/libprovantcore.a  the same modules plus Export.lean as a static C library, linked into
#                              the Go binary by cgo (PROVANT_CORE=lib, the default)
#
# The library needs two files that are not part of the proved sources: corelib/Glue.lean (Main's
# glue and the handle registry of the library process) and corelib/Export.lean (the C entry
# points). They are copied into core/ at build time and are ignored by git there.
#
# The build runs on a staged copy (core/.lake/provant-src, ignored by git), so its outputs stay
# apart from those of `make proofs`, which runs lake in core/ itself.
#
# The Lean build runs in a memory-capped scope (MemoryMax=10G, no swap) where systemd-run can start
# one, and directly where it cannot (a container, a login without a user session) or when
# PROVANT_NO_SCOPE is set.
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$(pwd)
CORE="$ROOT/core"

for f in Glue.lean Export.lean; do
  cmp -s "corelib/$f" "$CORE/$f" || cp "corelib/$f" "$CORE/$f"
done

# The staged sources: core/ without build outputs. The stage's own .lake is kept between builds, so
# an unchanged source is not compiled again.
STAGE="$CORE/.lake/provant-src"
mkdir -p "$STAGE"
find "$STAGE" -mindepth 1 -maxdepth 1 ! -name .lake -exec rm -rf {} +
(cd "$CORE" && tar --exclude=./.lake --exclude=./app --exclude=./lib -cf - .) | (cd "$STAGE" && tar -xf -)

if [ -x "$HOME/.elan/bin/lake" ]; then LAKE="${LAKE:-$HOME/.elan/bin/lake}"; else LAKE="${LAKE:-lake}"; fi
run() {
  if [ -z "${PROVANT_NO_SCOPE:-}" ] && systemd-run --user --scope --quiet true >/dev/null 2>&1; then
    nice -n 19 systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 "$@"
  else
    "$@"
  fi
}
t0=$(date +%s)
(cd "$STAGE" && run "$LAKE" build app Provant:static) || exit 1

# lake names the archive lib<package>_<target>.a, with the package name of the lakefile.
package=$(sed -n '/^name = /{s/^name = "\(.*\)"$/\1/p;q;}' "$CORE/lakefile.toml")
archive="$STAGE/.lake/build/lib/lib${package}_Provant.a"
[ -f "$archive" ] || { echo "lake built Provant:static but there is no $archive" >&2; exit 1; }

# One archive: the app's modules (as its link line lists them, Main excluded) and Provant's.
mkdir -p "$CORE/lib"
objs=$(tr ' ' '\n' <"$STAGE/.lake/build/bin/app.rsp" | tr -d '"' | grep '\.o' | grep -v '/ir/Main\.c\.o')
tmp=$(mktemp -d)
cd "$tmp"
for o in $objs; do
  rel=${o#"$STAGE/.lake/build/ir/"}
  cp "$o" "$(echo "$rel" | tr '/' '_')"
done
ar x "$archive"
rm -f "$CORE/lib/libprovantcore.a.tmp"
ar rcs "$CORE/lib/libprovantcore.a.tmp" ./*
cd "$ROOT"
rm -rf "$tmp"
mv "$CORE/lib/libprovantcore.a.tmp" "$CORE/lib/libprovantcore.a"
install -m 0755 "$STAGE/.lake/build/bin/app" "$CORE/app"

# The Lean runtime the archive needs, copied beside it so the Go build reads one directory.
TC=$(cd "$CORE" && run "$LAKE" env lean --print-prefix)
for a in lib/lean/libInit.a lib/lean/libStd.a lib/lean/libleanrt.a lib/libc++.a lib/libc++abi.a \
         lib/libunwind.a lib/libgmp.a lib/libuv.a; do
  cp "$TC/$a" core/lib/
done
# libc++.a, libc++abi.a and libunwind.a carry .deplibs sections (ELF "link this library too"
# notes: pthread, rt, dl). Go 1.26.12 refuses archives with embedded linker options in #cgo
# LDFLAGS, so the copies go without them; internal/core/lib.go names -lpthread, -lrt and -ldl
# itself.
for a in libc++.a libc++abi.a libunwind.a; do
  objcopy --remove-section=.deplibs "core/lib/$a" "core/lib/$a.tmp"
  mv "core/lib/$a.tmp" "core/lib/$a"
done
mkdir -p core/lib/include
cp -r "$TC/include/lean" core/lib/include/
echo "core/app and core/lib/libprovantcore.a built from core/ ($(du -h core/lib/libprovantcore.a | cut -f1), $(( $(date +%s) - t0 )) s)"
