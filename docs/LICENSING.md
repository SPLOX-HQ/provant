# Licensing

Provant, with its core (`core/`, `corelib/`), is licensed under the **Apache License 2.0**
([LICENSE](../LICENSE), [NOTICE](../NOTICE)).

The release binaries and the image also carry third-party software, each under its own licence.
[THIRD_PARTY_LICENSES](../THIRD_PARTY_LICENSES) holds every licence text; this page says which
artifact contains what, how it is linked, the exact versions, where their sources are, and how to
relink provant with a modified GMP or glibc. `scripts/check-licensing.sh` (acceptance step
"licensing") checks every statement of the tables below against the built artifacts, and the image
step checks the image's copies under `/licenses`.

## What each artifact contains

Found from the build flags (`scripts/build.sh`, `internal/core/lib.go`'s `#cgo LDFLAGS`,
`scripts/build-core.sh`, the `Dockerfile`) and from the linker's own trace of the archives it read
(`scripts/relink.sh` writes it; the check maps every archive in it to a section of
THIRD_PARTY_LICENSES and fails on any other).

| Artifact | Contains | How |
|---|---|---|
| `dist/provant` | provant (Go), the Go runtime and standard library, the Go modules of `go version -m dist/provant` | static |
| `dist/provant` | the core archive `core/lib/libprovantcore.a` (provant's core, Apache-2.0) | static, cgo |
| `dist/provant` | the Lean 4 runtime: `libInit.a`, `libStd.a`, `libleanrt.a` (Apache-2.0) | static, cgo |
| `dist/provant` | LLVM `libc++.a`, `libc++abi.a` (Apache-2.0 WITH LLVM-exception) | static, cgo |
| `dist/provant` | GMP `libgmp.a` (LGPL-3.0-or-later OR GPL-2.0-or-later) | static, cgo |
| `dist/provant` | libuv `libuv.a` (MIT) | static, cgo |
| `dist/provant` | glibc: `libc.a`, `libm.a`, `libmvec.a`, `libpthread.a`, `librt.a`, `libdl.a`, `crt1.o`, `crti.o`, `crtn.o` (LGPL-2.1-or-later) | static (`-extldflags -static`) |
| `dist/provant` | the GCC runtime: `libgcc.a`, `libgcc_eh.a`, `crtbeginT.o`, `crtend.o` (GPL-3.0-or-later WITH GCC-exception-3.1) | static |
| `dist/mockupstream` | the Go runtime and standard library, the Go modules of `go version -m dist/mockupstream` | static (`CGO_ENABLED=0`) |
| `core/app` | the core and the Lean 4 runtime; LLVM `libc++`, `libc++abi`, `libunwind`; GMP; libuv | static (the Lean toolchain's `leanc`) |
| `core/app` | glibc: `libc.so.6`, `libm.so.6`, `libpthread.so.0`, `libdl.so.2`, `librt.so.1`, `ld-linux-x86-64.so.2` | dynamic: linked against the Lean toolchain's `lib/glibc`, run on the host's glibc |
| image | `/usr/local/bin/provant` and `/usr/local/bin/mockupstream`, as `dist/` above (built in the image's `go` stage) | static |
| image | `/usr/local/bin/provant-core` (`core/app`) and the glibc shared libraries `ldd` names for it, copied from the `core` stage | dynamic |
| image | `/etc/ssl/certs/ca-certificates.crt`: Mozilla's root store from Debian's ca-certificates (MPL-2.0) | data |
| image | `/licenses/LICENSE`, `/licenses/NOTICE`, `/licenses/THIRD_PARTY_LICENSES`, `/licenses/LICENSING.md` | `COPY` |

## Versions

The versions as built; the check reads each from the artifact named.

| Artifact | Component | Version | Found by |
|---|---|---|---|
| `core/lib/libgmp.a` (from the Lean toolchain v4.35.0's `lib/libgmp.a`), in `dist/provant` and `core/app` | GMP | 6.3.0 | the version string in `libgmp.a` |
| `core/lib/libuv.a` (from the toolchain's `lib/libuv.a`), in `dist/provant` and `core/app` | libuv | 1.48.0 | the version string in `libuv.a` |
| `core/lib/libc++.a`, `libc++abi.a` (the toolchain's), in `dist/provant` and `core/app` | LLVM | 23.1.0 | the toolchain's `bin/clang --version` |
| `core/lib/libInit.a`, `libStd.a`, `libleanrt.a` | Lean 4 | v4.35.0 | `core/lean-toolchain` |
| `dist/provant` built by `scripts/build.sh` on the release build host (Ubuntu 24.04, glibc package 2.39-0ubuntu8.13, GCC 13.3.0) | glibc (static) | 2.39 | the banner `GNU C Library (...) stable release version` in `dist/provant` |
| `core/app`, linked against the Lean toolchain v4.35.0's `lib/glibc` (nixpkgs glibc-2.26-131) | glibc (linked against) | 2.26 | the banner in the toolchain's `lib/glibc/libc.so`; `core/app` needs no symbol version above it |
| image `/usr/local/bin/provant`, built in `golang:1.26.12` (Debian 13, glibc package 2.41-12+deb13u6, GCC 14.2.0) | glibc (static) | 2.41 | the banner in the image's `/usr/local/bin/provant` |
| image `/usr/local/bin/provant-core`, with the shared glibc of `debian:trixie` (package 2.41-12+deb13u5) | glibc (shared) | 2.41 | the banner in the image's `libc.so.6` |

`core/app` runs on whatever glibc the host has (2.17 or later: the highest symbol version it
needs is GLIBC_2.17); on the release build host that is 2.39.

## Sources

| Component | Version | Source |
|---|---|---|
| GMP | 6.3.0 | https://gmplib.org/download/gmp/gmp-6.3.0.tar.xz (also https://ftp.gnu.org/gnu/gmp/gmp-6.3.0.tar.xz) |
| glibc | 2.39 (Ubuntu 2.39-0ubuntu8.13) | https://ftp.gnu.org/gnu/glibc/glibc-2.39.tar.xz; Ubuntu's patched source: https://launchpad.net/ubuntu/+source/glibc/2.39-0ubuntu8.13 (`apt-get source glibc=2.39-0ubuntu8.13`) |
| glibc | 2.26 (nixpkgs glibc-2.26-131, in the Lean toolchain) | https://ftp.gnu.org/gnu/glibc/glibc-2.26.tar.xz, with the patches of the nixpkgs derivation named by the store path in the toolchain's `lib/glibc/libc.so` |
| glibc | 2.41 (Debian 2.41-12+deb13u6 and 2.41-12+deb13u5, in the image) | https://ftp.gnu.org/gnu/glibc/glibc-2.41.tar.xz; Debian's patched sources: https://snapshot.debian.org/package/glibc/2.41-12%2Bdeb13u6/ and https://snapshot.debian.org/package/glibc/2.41-12%2Bdeb13u5/ |
| libuv | 1.48.0 | https://dist.libuv.org/dist/v1.48.0/libuv-v1.48.0.tar.gz |
| Lean 4 (runtime, toolchain) | v4.35.0 | https://github.com/leanprover/lean4/releases/tag/v4.35.0 |
| LLVM (libc++, libc++abi, libunwind) | 23.1.0 | https://github.com/llvm/llvm-project, commit ea7d852a70e8bdfaf601d6626a760f9771b2c4b4 (`clang --version` of the toolchain) |
| GCC runtime | 13.3.0 (host), 14.2.0 (image) | https://ftp.gnu.org/gnu/gcc/gcc-13.3.0/, https://ftp.gnu.org/gnu/gcc/gcc-14.2.0/ |
| Go modules | as `go version -m` lists them | the module proxy, e.g. `go mod download -json MODULE@VERSION` |

provant's own source, the core's included, is this repository. One part of it is not ours: the test
vectors in `internal/cloudauth/testdata/aws4` are AWS's Signature Version 4 test suite, as botocore ships
it (Apache-2.0). The tests read them; no artifact contains them.

## Relinking provant with a modified GMP or glibc

The LGPL lets you replace GMP (LGPL-3.0) or glibc (LGPL-2.1) in `dist/provant` with a modified
version. Everything else the link needs is in this repository: the Go sources, the core's sources
(`core/`, `corelib/`), and the build scripts. From a checkout:

```bash
# 1. The core archives, from the core's sources (core/lib; needs the Lean toolchain of
#    core/lean-toolchain, which elan installs).
scripts/build-core.sh

# 2a. Relink with your GMP: a static archive built from the GMP sources
#     (./configure --enable-static --disable-shared && make; the archive is .libs/libgmp.a).
scripts/relink.sh --gmp /path/to/gmp-6.3.0/.libs/libgmp.a -o provant

# 2b. Relink with your glibc: the lib directory of a static glibc install (libc.a, libm.a,
#     libmvec.a, libpthread.a, librt.a, libdl.a, crt1.o, crti.o, crtn.o).
scripts/relink.sh --glibc /path/to/glibc-install/lib -o provant
```

`scripts/relink.sh` runs the same `go build` as `scripts/build.sh`, with your archive's directory
first on the linker's search path, writes a static binary, and writes the linker's trace beside it
(`provant.trace`) and prints which `libgmp.a` and `libc.a` went in. Both options can be given
together. The acceptance step "licensing" runs it once with an unmodified `libgmp.a` copied to
another directory, checks from the trace that the linker took GMP from there, and runs the result.

For the image, put the same change into the `Dockerfile`'s `go` stage (for example
`COPY libgmp.a /gmp/` and `RUN CGO_LDFLAGS=-L/gmp ./scripts/build.sh`) and build it again;
`core/app` is linked dynamically against glibc, so a modified glibc replaces it by replacing the
image's shared libraries.
