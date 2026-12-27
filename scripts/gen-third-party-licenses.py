#!/usr/bin/env python3
"""Writes THIRD_PARTY_LICENSES and NOTICE: the licence of everything the release
binaries and the image carry that is not provant's own code.

    scripts/gen-third-party-licenses.py          # after scripts/build.sh (it reads dist/)

Read from the build host, as the release was built:
  - the Go modules of dist/provant and dist/mockupstream (go version -m), each with the licence
    files of its module directory in the module cache, and their NOTICE files (into NOTICE);
  - Go's own licence ($(go env GOROOT)/LICENSE): the runtime and standard library in both binaries;
  - the Lean toolchain of core/lean-toolchain: its LICENSE (the Lean runtime) and its LICENSES,
    which carries the LLVM text (libc++, libc++abi, libunwind), glibc's and GMP's;
  - /usr/share/common-licenses (GPL-2, GPL-3, MPL-2.0) and the Debian copyright files of libuv
    and of GCC's runtime (its exception text).
scripts/check-licensing.sh checks the result against the built binaries.
"""
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
RULE = "=" * 79
SUB = "-" * 79


def run(*args, **kw):
    return subprocess.run(args, check=True, capture_output=True, text=True, **kw).stdout


def read(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        return f.read()


def modules():
    """{path@version: [binaries]} of the release binaries' dependency modules."""
    mods = {}
    for b in ("dist/provant", "dist/mockupstream"):
        for line in run("go", "version", "-m", b).splitlines():
            f = line.split()
            if len(f) >= 3 and f[0] == "dep":
                mods.setdefault((f[1], f[2]), []).append(b)
            if len(f) >= 3 and f[0] == "=>":  # a replaced module: the replacement's version
                raise SystemExit("replaced modules are not handled: " + line)
    return mods


def escape(path):
    return re.sub(r"[A-Z]", lambda m: "!" + m.group(0).lower(), path)


def section(title, body):
    return f"{RULE}\n{title}\n{RULE}\n\n{body.rstrip()}\n\n"


def toolchain():
    tc = read("core/lean-toolchain").strip()
    p = os.path.expanduser("~/.elan/toolchains/" + tc.replace("/", "--").replace(":", "---"))
    if not os.path.isdir(p):
        raise SystemExit("the Lean toolchain of core/lean-toolchain is not installed: " + p)
    return tc, p


def between(text, start, end):
    i = text.index(start)
    j = text.index(end, i + len(start))
    return text[i:j]


def license_paragraph(copyright_text, name):
    """The text of a standalone `License: name` paragraph of a Debian copyright file."""
    lines = copyright_text.splitlines()
    for i, line in enumerate(lines):
        if line != "License: " + name:
            continue
        out = []
        for l in lines[i + 1:]:
            if not l.startswith(" "):
                break
            out.append("" if l.strip() == "." else l[1:])
        if out:  # a License paragraph with its text (not a Files paragraph's License field)
            return "\n".join(out)
    raise SystemExit("no License: " + name + " paragraph")


def main():
    goroot = run("go", "env", "GOROOT").strip()
    goversion = run("go", "env", "GOVERSION").strip()
    modcache = run("go", "env", "GOMODCACHE").strip()
    tc, tcdir = toolchain()
    tclic = read(os.path.join(tcdir, "LICENSES"))
    llvm = between(tclic, "The LLVM Project is under the Apache License v2.0 with LLVM Exceptions:",
                   "The GNU C Library is distributed under")
    glibc = between(tclic, "The GNU C Library is distributed under", "The GNU MP library is distributed under")
    gmp_lgpl3 = between(tclic, "The GNU MP library is distributed under", "CaDiCaL is under the MIT License")
    clean = lambda s: re.sub(r"\n=+\s*$", "\n", s.strip("=\n")).strip() + "\n"
    llvm, glibc, gmp_lgpl3 = clean(llvm), clean(glibc), clean(gmp_lgpl3)
    gpl2, gpl3 = read("/usr/share/common-licenses/GPL-2"), read("/usr/share/common-licenses/GPL-3")
    uv = read("/usr/share/doc/libuv1t64/copyright")
    gcc = read("/usr/share/doc/cpp-13/copyright")
    gcc_exc = between(gcc, "GCC RUNTIME LIBRARY EXCEPTION", "\nlibquadmath/").strip() + "\n"
    libgmp = os.path.join(tcdir, "lib/libgmp.a")
    gmpv = next(s for s in run("strings", libgmp).split("\n") if re.fullmatch(r"6\.\d+\.\d+", s))
    uvv = next(s for s in run("strings", os.path.join(tcdir, "lib/libuv.a")).split("\n") if re.fullmatch(r"1\.\d+\.\d+", s))
    clangv = re.search(r"clang version (\S+)", run(os.path.join(tcdir, "bin/clang"), "--version")).group(1)

    out = [
        "THIRD-PARTY LICENSES\n"
        "====================\n\n"
        "provant and its core (core/, corelib/) are licensed under the Apache License 2.0\n"
        "(LICENSE). The release binaries and the image also carry the third-party software below,\n"
        "each under its own licence. docs/LICENSING.md says which artifact links what, and how,\n"
        "and how to relink provant with a modified GMP or glibc.\n\n"
        "Contents:\n"
        "  1. Go modules linked into dist/provant and dist/mockupstream\n"
        f"  2. Go {goversion}: the Go runtime and standard library (BSD-3-Clause)\n"
        f"  3. Lean 4 runtime ({tc}: libInit.a, libStd.a, libleanrt.a, include/lean): Apache-2.0\n"
        f"  4. LLVM {clangv} libc++, libc++abi and libunwind (the Lean toolchain's): Apache-2.0 WITH LLVM-exception\n"
        f"  5. libuv {uvv} (the Lean toolchain's libuv.a): MIT\n"
        f"  6. GMP {gmpv} (the Lean toolchain's libgmp.a): LGPL-3.0-or-later OR GPL-2.0-or-later\n"
        "  7. The GNU C Library (glibc): LGPL-2.1-or-later\n"
        "  8. The GCC runtime library (libgcc.a, libgcc_eh.a, crtbeginT.o, crtend.o): GPL-3.0-or-later WITH GCC-exception-3.1\n"
        "  9. License texts: GPL-3.0 (referenced by LGPL-3.0 and by the GCC exception), GPL-2.0\n"
        " 10. The image's CA bundle (/etc/ssl/certs/ca-certificates.crt, Mozilla's root store): MPL-2.0\n\n"
    ]

    # 1. Go modules.
    mods = modules()
    notices = []
    body = []
    for (path, ver), bins in sorted(mods.items()):
        d = os.path.join(modcache, escape(path) + "@" + ver)
        files = sorted(f for f in os.listdir(d)
                       if re.match(r"(?i)^(licen[cs]e|copying|patents)", f) and os.path.isfile(os.path.join(d, f)))
        if not files:
            raise SystemExit(f"no licence file in {d}")
        texts = []
        for f in files:
            texts.append(f"--- {f} ---\n\n" + read(os.path.join(d, f)).rstrip() + "\n")
        for f in sorted(os.listdir(d)):
            if re.match(r"(?i)^notice", f):
                notices.append((path, ver, read(os.path.join(d, f)).rstrip() + "\n"))
        body.append(f"{SUB}\nModule: {path} {ver}\nIn: {', '.join(sorted(set(bins)))}\n{SUB}\n\n" + "\n".join(texts) + "\n")
    out.append(section("1. Go modules linked into dist/provant and dist/mockupstream (go version -m)",
                       "Each module of the two binaries, with its version and the licence files of\n"
                       "its module directory.\n\n" + "".join(body)))
    out.append(section(f"2. Go {goversion}: the Go runtime and standard library, in both binaries (BSD-3-Clause)",
                       read(os.path.join(goroot, "LICENSE"))))
    out.append(section(f"3. Lean 4 runtime ({tc}): libInit.a, libStd.a, libleanrt.a in dist/provant and core/app (Apache-2.0)",
                       "From the Lean toolchain's LICENSE.\n\n" + read(os.path.join(tcdir, "LICENSE"))))
    out.append(section(f"4. LLVM {clangv}: libc++ and libc++abi in dist/provant and core/app, libunwind in core/app "
                       "(Apache-2.0 WITH LLVM-exception)",
                       "From the Lean toolchain's LICENSES (the LLVM Project's licence, with the LLVM\n"
                       "Exceptions to the Apache 2.0 License).\n\n" + llvm))
    out.append(section(f"5. libuv {uvv}: libuv.a in dist/provant and core/app (MIT)",
                       "Copyright (c) 2015-present libuv project contributors.\n"
                       "Copyright Joyent, Inc. and other Node contributors. All rights reserved.\n\n"
                       + license_paragraph(uv, "Expat") + "\n\n"
                       "Parts of libuv carry their own notices: include/uv/tree.h, Copyright 2002 Niels\n"
                       "Provos (BSD-2-Clause); src/inet.c, Copyright 2004 Internet Systems Consortium,\n"
                       "Inc. (\"ISC\"), and src/heap-inl.h, src/idna.c (ISC):\n\n"
                       "BSD-2-Clause:\n\n" + license_paragraph(uv, "BSD-2-clause") + "\n\n"
                       "ISC:\n\n" + license_paragraph(uv, "ISC") + "\n"))
    out.append(section(f"6. GMP {gmpv}: libgmp.a in dist/provant and core/app (LGPL-3.0-or-later OR GPL-2.0-or-later)",
                       "The GNU MP Library is free software; you can redistribute it and/or modify it\n"
                       "under the terms of either:\n\n"
                       "  * the GNU Lesser General Public License as published by the Free Software\n"
                       "    Foundation; either version 3 of the License, or (at your option) any later\n"
                       "    version.\n\n"
                       "or\n\n"
                       "  * the GNU General Public License as published by the Free Software Foundation;\n"
                       "    either version 2 of the License, or (at your option) any later version.\n\n"
                       "or both in parallel, as here. provant uses it under the LGPL-3.0; how to relink\n"
                       "provant with a modified GMP is in docs/LICENSING.md. The GPL-3.0 text the LGPL-3.0\n"
                       "builds on, and the GPL-2.0 text, are in section 9.\n\n" + gmp_lgpl3))
    out.append(section("7. The GNU C Library (glibc): statically in dist/provant, dynamically for core/app (LGPL-2.1-or-later)",
                       "Versions: docs/LICENSING.md. From the Lean toolchain's LICENSES: the LGPL-2.1, and\n"
                       "the licences of the parts of glibc distributed under other terms.\n\n" + glibc))
    out.append(section("8. The GCC runtime library: libgcc.a, libgcc_eh.a, crtbeginT.o, crtend.o in dist/provant "
                       "(GPL-3.0-or-later WITH GCC-exception-3.1)",
                       "The GCC runtime is licensed under the GNU General Public License version 3 (section\n"
                       "9), with the GCC Runtime Library Exception:\n\n" + gcc_exc))
    out.append(section("9. License texts", "GNU General Public License, version 3:\n\n" + gpl3.rstrip() +
                       "\n\n" + SUB + "\n\nGNU General Public License, version 2:\n\n" + gpl2))
    out.append(section("10. The image's CA bundle: /etc/ssl/certs/ca-certificates.crt (MPL-2.0)",
                       "The image carries the CA certificates of the Debian ca-certificates package of its\n"
                       "build stage: Mozilla's root store, under the Mozilla Public License 2.0. It is data\n"
                       "the binaries read, not linked into them.\n\n" + read("/usr/share/common-licenses/MPL-2.0")))
    with open("THIRD_PARTY_LICENSES", "w") as f:
        f.write("".join(out).rstrip() + "\n")

    nb = ["provant\n"
          "Copyright 2026 Splox LTD\n\n"
          "This product, provant, and its core (core/, corelib/) are licensed under the\n"
          "Apache License, Version 2.0 (LICENSE).\n\n"
          "It includes third-party software (THIRD_PARTY_LICENSES, docs/LICENSING.md). The NOTICE\n"
          "texts of the dependencies that ship one follow, as they ship them.\n"]
    for path, ver, text in notices:
        nb.append(f"\n{SUB}\n{path} {ver} (NOTICE)\n{SUB}\n\n{text}")
    with open("NOTICE", "w") as f:
        f.write("".join(nb).rstrip() + "\n")
    print(f"THIRD_PARTY_LICENSES: {len(mods)} Go modules, Go {goversion}, Lean {tc}, LLVM {clangv}, libuv {uvv}, GMP {gmpv}, glibc, GCC runtime; NOTICE: {len(notices)} dependency notices")


if __name__ == "__main__":
    main()
