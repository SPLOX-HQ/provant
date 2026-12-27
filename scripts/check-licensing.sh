#!/usr/bin/env bash
# provant is released under Apache-2.0 with every third-party licence it carries. Checks, against
# the built artifacts (scripts/build.sh, scripts/build-core.sh first):
#   1. LICENSE (the Apache-2.0 text), NOTICE, THIRD_PARTY_LICENSES and docs/LICENSING.md exist, and
#      README states the licence;
#   2. every Go module of dist/provant and dist/mockupstream (go version -m) has its section, with
#      its version and a licence text, and every NOTICE a module ships is in NOTICE;
#   3. the sections of the Lean runtime, LLVM, libuv, GMP (with the LGPL-3.0 and GPL-3.0 texts),
#      glibc (with the LGPL-2.1 text) and the GCC runtime are there;
#   4. scripts/relink.sh relinks provant with an unmodified libgmp.a from another path: the
#      linker's trace shows GMP taken from there, the binary is static and answers as dist/provant;
#      every archive in the trace belongs to a component of THIRD_PARTY_LICENSES;
#   5. the versions docs/LICENSING.md states (GMP, libuv, LLVM, Lean, the glibc of the static link
#      and the one core/app links against) are the artifacts'.
# The image's /licenses and glibc versions are checked by the acceptance image step
# (scripts/check-image-licensing.sh).
set -euo pipefail
cd "$(dirname "$0")/.."
fail() { echo "FAIL $*"; exit 1; }
T=THIRD_PARTY_LICENSES
D=docs/LICENSING.md

# 1. The files.
for f in LICENSE NOTICE $T $D; do [ -s "$f" ] || fail "$f is missing"; done
grep -q '^ *Apache License$' LICENSE && grep -q 'Version 2.0, January 2004' LICENSE &&
  grep -q 'END OF TERMS AND CONDITIONS' LICENSE || fail "LICENSE is not the Apache-2.0 text"
[ "$(sha256sum LICENSE | cut -d' ' -f1)" = cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30 ] ||
  fail "LICENSE differs from the Apache-2.0 text"
grep -q 'Apache License, Version 2.0' NOTICE || fail "NOTICE does not name the licence"
grep -q 'Apache-2.0' README.md && grep -q 'docs/LICENSING.md' README.md && grep -q 'THIRD_PARTY_LICENSES' README.md ||
  fail "README does not state the licence and link the files"
echo "files: LICENSE (Apache-2.0, sha256 cfc7749b...), NOTICE, $T ($(wc -l <$T) lines), $D; README states the licence"

# 2. Go modules.
[ -x dist/provant ] && [ -x dist/mockupstream ] || fail "dist/ not built (scripts/build.sh)"
n=0
while read -r path ver; do
  n=$((n + 1))
  awk -v want="Module: $path $ver" '
    $0 == want { on = 1; next }
    on && /^Module: / { exit }
    on && /^--- / { files++ }
    on && files && NF { text++ }
    END { exit !(files && text > 3) }' $T || fail "$T: no licence text for module $path $ver"
  dir=$(go env GOMODCACHE)/$(sed -E 's/([A-Z])/!\L\1/g' <<<"$path")@$ver
  for nf in "$dir"/NOTICE*; do
    [ -f "$nf" ] || continue
    grep -qxF "$path $ver (NOTICE)" NOTICE || fail "NOTICE: $path $ver ships a NOTICE that is not in it"
  done
done < <(go version -m dist/provant dist/mockupstream | awk '$1 == "dep" { print $2, $3 }' | sort -u)
[ "$n" -ge 10 ] || fail "only $n modules found in the binaries"
echo "modules: $n Go modules of dist/provant and dist/mockupstream, each with its version and licence text; their NOTICE files in NOTICE"

# 3. The other sections, by their headings and the texts they must carry.
section() { # title regex, then texts that must follow it before the next section
  local title=$1; shift
  local body
  body=$(TITLE="$title" awk '/^=+$/ { next } $0 ~ ENVIRON["TITLE"] { on = 1; next } on && /^[0-9]+\. / { exit } on' $T)
  [ -n "$body" ] || fail "$T: no section $title"
  for want in "$@"; do grep -qF -- "$want" <<<"$body" || fail "$T section $title: no \"$want\""; done
  echo "section: $title"
}
section '^2\. Go go1\.[0-9.]+: the Go runtime' 'Redistribution and use in source and binary forms'
section '^3\. Lean 4 runtime .*\(Apache-2\.0\)$' 'Apache License' 'Version 2.0, January 2004'
section '^4\. LLVM .*libc\+\+ and libc\+\+abi.*libunwind.*\(Apache-2\.0 WITH LLVM-exception\)$' \
  'Apache License' '---- LLVM Exceptions to the Apache 2.0 License ----'
section '^5\. libuv [0-9.]+: .*\(MIT\)$' 'libuv project contributors' 'Permission is hereby granted, free of charge'
section '^6\. GMP [0-9.]+: .*\(LGPL-3\.0-or-later OR GPL-2\.0-or-later\)$' \
  'GNU LESSER GENERAL PUBLIC LICENSE' 'Version 3, 29 June 2007'
section '^7\. The GNU C Library \(glibc\).*\(LGPL-2\.1-or-later\)$' 'GNU LESSER GENERAL PUBLIC LICENSE' 'Version 2.1, February 1999'
section '^8\. The GCC runtime library.*\(GPL-3\.0-or-later WITH GCC-exception-3\.1\)$' 'GCC RUNTIME LIBRARY EXCEPTION' 'Version 3.1, 31 March 2009'
section '^9\. License texts$' 'GNU GENERAL PUBLIC LICENSE' 'Version 3, 29 June 2007' 'Version 2, June 1991'
section "^10\. The image's CA bundle.*\(MPL-2\.0\)$" 'Mozilla Public License Version 2.0'

# 4. The relink, with an unmodified GMP archive from another path.
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/gmp"
cp core/lib/libgmp.a "$work/gmp/libgmp.a"
scripts/relink.sh --gmp "$work/gmp/libgmp.a" -o "$work/provant" | sed 's/^/  /'
grep -qE "^$work/gmp/libgmp\.a(\(|$)" "$work/provant.trace" || fail "the relink did not take libgmp.a from $work/gmp"
if grep -q "core/lib/libgmp.a" "$work/provant.trace"; then fail "the relink still read core/lib/libgmp.a"; fi
want=$(mktemp -p "$work") got=$(mktemp -p "$work")
(cd "$work" && PROVANT_DB=sqlite::memory: PROVANT_ALLOW_EXAMPLE_KEYS=1 "$OLDPWD/dist/provant" openapi "$OLDPWD/internal/gateway/testdata/e2e.json" >"$want" 2>/dev/null)
(cd "$work" && PROVANT_DB=sqlite::memory: PROVANT_ALLOW_EXAMPLE_KEYS=1 ./provant openapi "$OLDPWD/internal/gateway/testdata/e2e.json" >"$got" 2>/dev/null)
[ -s "$got" ] && cmp -s "$want" "$got" || fail "the relinked binary does not answer as dist/provant (openapi with the e2e config, through the core)"
echo "relink: scripts/relink.sh --gmp <a copy of libgmp.a in another directory>: static, GMP taken from that path (linker trace), answers as dist/provant"
# Every archive and object the linker read belongs to a component of THIRD_PARTY_LICENSES.
unknown=$(sed -E 's/\(.*//' "$work/provant.trace" | grep -E '\.(a|o)$' | sort -u | while read -r f; do
  case "$(basename "$f")" in
    libprovantcore.a) ;;                                                   # provant (LICENSE)
    libInit.a | libStd.a | libleanrt.a) ;;                                  # section 3
    libc++.a | libc++abi.a | libunwind.a) ;;                                # section 4
    libuv.a) ;;                                                             # section 5
    libgmp.a) ;;                                                            # section 6
    crt1.o | crti.o | crtn.o | libc.a | libdl.a | libm.a | libm-*.a | libmvec.a | libpthread.a | librt.a) ;; # section 7
    crtbeginT.o | crtend.o | libgcc.a | libgcc_eh.a) ;;                     # section 8
    go.o | 0*.o) case "$f" in */go-link-*) ;; *) echo "$f" ;; esac ;;       # Go (sections 1, 2)
    *) echo "$f" ;;
  esac
done)
[ -z "$unknown" ] || fail "the link read archives of no component of $T: $unknown"
echo "linked: every archive and object in the linker's trace belongs to a component of $T ($(sed -E 's/\(.*//' "$work/provant.trace" | grep -cE '\.(a|o)$') inputs)"

# 5. Versions: docs/LICENSING.md's table against the artifacts.
doc_version() { # the Version column of the row of $D's versions table matching both patterns
  A="$1" C="$2" awk -F'|' '$2 ~ ENVIRON["A"] && $3 ~ ENVIRON["C"] { gsub(/ /, "", $4); print $4; exit }' $D
}
check_version() { # what, doc row patterns, actual
  local doc
  doc=$(doc_version "$2" "$3")
  [ -n "$doc" ] || fail "$D: no version row for $1"
  [ "$doc" = "$4" ] || fail "$1: $D says $doc, the artifact is $4"
  echo "version: $1 $4 ($D agrees)"
}
TC=$HOME/.elan/toolchains/$(sed 's#/#--#; s#:#---#' core/lean-toolchain)
first() { awk -v re="$1" '$0 ~ re && !n++'; } # the first matching line, reading all input (no SIGPIPE)
gmp=$(strings core/lib/libgmp.a | first '^6[.][0-9]+[.][0-9]+$')
cmp -s core/lib/libgmp.a "$TC/lib/libgmp.a" || fail "core/lib/libgmp.a is not the toolchain's"
check_version "GMP (core/lib/libgmp.a, the toolchain's)" 'libgmp' 'GMP' "$gmp"
check_version "libuv (core/lib/libuv.a)" 'libuv' 'libuv' "$(strings core/lib/libuv.a | first '^1[.][0-9]+[.][0-9]+$')"
check_version "LLVM (the toolchain's clang)" 'libc\+\+' 'LLVM' "$("$TC/bin/clang" --version | sed -n 's/^clang version \([0-9.]*\).*/\1/p')"
check_version "Lean (core/lean-toolchain)" 'libInit' 'Lean 4' "$(sed 's/.*://' core/lean-toolchain)"
static=$(strings dist/provant | sed -n 's/^GNU C Library (.*) stable release version \([0-9.]*[0-9]\)\.*$/\1/p' | first .)
[ -n "$static" ] || fail "no glibc banner in dist/provant"
check_version "glibc linked statically into dist/provant" 'dist/provant. built by' 'glibc \(static\)' "$static"
linked=$(strings "$TC/lib/glibc/libc.so" | sed -n 's/^GNU C Library (.*) stable release version \([0-9.]*[0-9]\)[.,].*/\1/p' | first .)
check_version "glibc core/app links against (the toolchain's lib/glibc)" 'core/app., linked against' 'glibc \(linked against\)' "$linked"
top=$(readelf -V core/app | grep -o 'GLIBC_[0-9.]*' | sed 's/GLIBC_//' | sort -V | tail -1)
[ "$(printf '%s\n%s\n' "$top" "$linked" | sort -V | tail -1)" = "$linked" ] || fail "core/app needs GLIBC_$top, above $linked"
grep -q "GLIBC_$top" $D || fail "$D does not name core/app's highest symbol version GLIBC_$top"
echo "PASS LICENSE, NOTICE, THIRD_PARTY_LICENSES and docs/LICENSING.md cover the binaries; the relink with GMP from another path works; the stated versions are the artifacts'"
