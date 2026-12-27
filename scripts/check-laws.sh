#!/usr/bin/env bash
# The documents name the laws the core is proved to satisfy, and no others.
#
#   scripts/check-laws.sh [ROOT]      ROOT: a checkout (default: this one)
#
# The laws are the conjuncts of `Critic.Laws` (core/Critic/Claims.lean, `def Laws`), in order;
# `make proofs` builds `Critic.holds`, which proves every one of them. Three checks:
#  1. core/docs/LAWS.md lists exactly those names, in that order, numbered 1 to N (its table rows
#     `| n | `Name` | ...`);
#  2. every CamelCase name that README.md, docs/*.md, core/README.md or a description of openapi.yaml
#     writes as a law is one of them. A name is written as a law when it stands in a sentence that
#     speaks of laws or proofs (law, proved, proof, lemma, theorem) and is not a Go test (Test*,
#     Benchmark*, Fuzz*, Example*), a unit (KiB, MiB, ...), a file name or a dotted identifier
#     (pkg.Name, Final.correct);
#  3. where those documents give the number of laws (a sentence that names Critic.Laws,
#     Critic.holds or LAWS.md and says "N laws" or "all N"), it is the number of conjuncts.
# Prints PASS or FAIL per check, naming file:line, and exits non-zero on any FAIL.
set -euo pipefail
ROOT="${1:-$(cd "$(dirname "$0")/.." && pwd)}"
exec python3 - "$ROOT" <<'EOF_PY'
import glob, json, os, re, sys

root = sys.argv[1]
fail = False

def read(p):
    with open(os.path.join(root, p), encoding="utf-8") as f:
        return f.read()

claims = read("core/Critic/Claims.lean")
m = re.search(r"^def Laws \(S[^)]*\) : Prop :=\n(.*?)\n\n", claims, re.S | re.M)
laws = re.findall(r"\b([A-Z][A-Za-z0-9]*) S\b", m.group(1)) if m else []
if not laws or len(set(laws)) != len(laws):
    print("FAIL laws: could not read the conjuncts of Critic.Laws from core/Critic/Claims.lean")
    sys.exit(1)
lawset = set(laws)

# 1. core/docs/LAWS.md lists exactly the laws of Critic.Laws, in order.
rows = re.findall(r"^\|\s*(\d+)\s*\|\s*`([A-Za-z0-9_]+)`\s*\|", read("core/docs/LAWS.md"), re.M)
listed = [n for _, n in rows]
numbers = [int(i) for i, _ in rows]
if listed == laws and numbers == list(range(1, len(laws) + 1)):
    print(f"PASS laws: core/docs/LAWS.md lists exactly the {len(laws)} laws of Critic.Laws, in order (1 {laws[0]} ... {len(laws)} {laws[-1]})")
else:
    fail = True
    why = []
    for i in range(max(len(listed), len(laws))):
        a = listed[i] if i < len(listed) else None
        b = laws[i] if i < len(laws) else None
        if a != b:
            why.append(f"place {i + 1}: LAWS.md has {a}, Critic.Laws has {b}")
            break
    if numbers != list(range(1, len(numbers) + 1)):
        why.append("its rows are not numbered 1 to %d" % len(numbers))
    missing = [n for n in laws if n not in listed]
    extra = [n for n in listed if n not in lawset]
    if missing:
        why.append("missing: " + ", ".join(missing))
    if extra:
        why.append("not in Critic.Laws: " + ", ".join(extra))
    print(f"FAIL laws: core/docs/LAWS.md does not list the {len(laws)} laws of Critic.Laws in order ({len(listed)} rows): " + "; ".join(why))

lawish = re.compile(r"\blaws?\b|\bprov(?:ed|es|en|e)\b|\bproofs?\b|\blemmas?\b|\btheorems?\b", re.I)
camel = re.compile(r"(?<![\w.])([A-Z][a-z0-9]+(?:[A-Z][a-z0-9]*)+|[A-Z][a-z]*\d+[A-Z][A-Za-z0-9]*)(?![\w(])")
skip_prefix = re.compile(r"(Test|Benchmark|Fuzz|Example)[A-Z0-9]|[KMGTP]iB$")
not_laws = {"ReportFacts", "MergeFacts"}  # files of core/Spec
filename = re.compile(r"[\w./-]+\.(?:lean|md|go|json|sh|yaml|yml|py|sql|txt)\b")
all_laws = re.compile(r"Critic\.(?:Laws|holds)\b|\bLAWS\.md\b")
count = re.compile(r"\b(\d+) laws\b|\ball (\d+)\b", re.I)

def units(text):
    """(first line, text) of each paragraph, list item and table row."""
    out, cur, start = [], [], 0
    for i, line in enumerate(text.split("\n"), 1):
        item = re.match(r"\s*([-*]|\d+\.)\s", line) or line.lstrip().startswith("|")
        if not line.strip() or item:
            if cur:
                out.append((start, " ".join(cur)))
            cur = []
            if not line.strip():
                continue
        if not cur:
            start = i
        cur.append(line.strip())
        if line.lstrip().startswith("|"):
            out.append((start, " ".join(cur)))
            cur = []
    if cur:
        out.append((start, " ".join(cur)))
    return out

def sentences(u):
    return re.split(r"(?<=[.!?])\s+(?=[A-Z`*(\[])|\s\|\s", u)

documents = ["README.md"] + sorted(os.path.relpath(f, root) for f in glob.glob(os.path.join(root, "docs", "*.md"))) + ["core/README.md"]
sources = [(rel, units(read(rel))) for rel in documents]
# openapi.yaml: its description strings, each at its line.
desc = []
for i, line in enumerate(read("openapi.yaml").split("\n"), 1):
    mm = re.match(r'\s*"?description"?\s*:\s*(.*)$', line)
    if mm:
        v = mm.group(1).rstrip(",")
        try:
            v = json.loads(v)
        except ValueError:
            v = v.strip("'\"")
        desc.append((i, str(v)))
sources.append(("openapi.yaml", desc))

bad, cited, places, wrong, counts = [], set(), 0, [], 0
for rel, us in sources:
    for ln, u in us:
        # 3. The number of laws. A table row is read whole: the name and the number are in two cells.
        for s in [u] if u.startswith("|") else sentences(u):
            if all_laws.search(s):
                for a, b in count.findall(s):
                    counts += 1
                    if int(a or b) != len(laws):
                        wrong.append(f"{rel}:{ln}: says {a or b}")
        # 2. Every name written as a law is one.
        for s in sentences(u):
            if not lawish.search(s):
                continue
            for t in camel.findall(filename.sub(" ", s)):
                if skip_prefix.match(t) or t in not_laws:
                    continue
                places += 1
                cited.add(t)
                if t not in lawset:
                    bad.append(f"{rel}:{ln}: {t}")

where = "README.md, docs/*.md, core/README.md and the descriptions of openapi.yaml"
if bad:
    fail = True
    print("FAIL laws: names written as laws that are not laws of Critic.Laws (core/Critic/Claims.lean):")
    for b in bad:
        print("  " + b)
else:
    print(f"PASS laws: {len(cited)} names written as laws ({places} places in {where}), each a law of Critic.Laws")
if wrong:
    fail = True
    print(f"FAIL laws: Critic.Laws has {len(laws)} laws, a document gives another number:")
    for w in wrong:
        print("  " + w)
else:
    print(f"PASS laws: the number of laws, given in {counts} places, is {len(laws)}")

sys.exit(1 if fail else 0)
EOF_PY
