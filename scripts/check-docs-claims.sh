#!/usr/bin/env bash
# The documents claim as proved only what `make proofs` checks, and state how a charge is estimated.
#
#   scripts/check-docs-claims.sh [ROOT]      ROOT: a checkout (default: this one)
#
# In README.md, docs/*.md and core/README.md:
#  1. every proof they cite exists. A cited proof is a CamelCase name in a paragraph or list item
#     that speaks of proofs, laws or lemmas (not a Go test, not a file name), a `snake_case` name in
#     a sentence that speaks of lemmas or theorems (not a core command or a field of the API), or
#     Final.<name> / Critic.<name>. What exists: the conjuncts of Critic.Laws
#     (core/Critic/Claims.lean), the theorems of core/Spec/ReportFacts.lean and
#     core/Spec/MergeFacts.lean, Final.correct, Critic.holds and Critic.Laws;
#  2. every sentence that says something is proved ("the proof that", "proves that", "proved that",
#     "(proved", "is proved", "proved in", "proved by") names its proof, so that check 1 covers it.
#     A claim negated in its own clause ("is not proved") and a heading are exempt.
# In docs/REFERENCE.md, docs/OPERATIONS.md and docs/SECURITY.md:
#  3. the estimate of a stream without reported usage is given: input = ceil(request text bytes /
#     bytes_per_token), output = ceil(forwarded content bytes / bytes_per_token), and the field
#     estimated_parts that marks it.
# Prints PASS or FAIL per check and exits non-zero on any FAIL.
set -euo pipefail
ROOT="${1:-$(cd "$(dirname "$0")/.." && pwd)}"
exec python3 - "$ROOT" <<'EOF'
import glob, os, re, sys

root = sys.argv[1]
docs = ["README.md"] + sorted(os.path.relpath(f, root) for f in glob.glob(os.path.join(root, "docs", "*.md"))) + ["core/README.md"]
fail = False

def read(p):
    with open(os.path.join(root, p), encoding="utf-8") as f:
        return f.read()

# What the gate proves.
claims = read("core/Critic/Claims.lean")
m = re.search(r"^def Laws \(S[^)]*\) : Prop :=\n(.*?)\n\n", claims, re.S | re.M)
laws = set(re.findall(r"\b([A-Z][A-Za-z0-9]*) S\b", m.group(1))) if m else set()
lemmas = set()
for f in ("core/Spec/ReportFacts.lean", "core/Spec/MergeFacts.lean"):
    lemmas |= set(re.findall(r"^(?:theorem|lemma) ([A-Za-z_][A-Za-z0-9_'.]*)", read(f), re.M))
dotted = set()
if re.search(r"^theorem correct\b", read("core/Final.lean"), re.M):
    dotted.add("Final.correct")
if re.search(r"^theorem holds\b", read("core/Critic/Holds.lean"), re.M):
    dotted.add("Critic.holds")
if m:
    dotted.add("Critic.Laws")
if not laws or not lemmas:
    print("FAIL docs claims: could not read the laws and lemmas of the core")
    sys.exit(1)

# snake_case names that are not proofs: core commands and fields, as the Go sources quote them.
fields = set()
for f in glob.glob(os.path.join(root, "internal", "**", "*.go"), recursive=True):
    with open(f, encoding="utf-8") as src:
        fields |= set(re.findall(r'"([a-z]+(?:_[a-z0-9]+)+)[",]', src.read()))

camel = re.compile(r"\b[A-Z][a-z0-9]+(?:[A-Z][a-z0-9]+)+\b")
snake = re.compile(r"`([a-z][a-z0-9]*(?:_[a-z0-9]+)+)`")
dot = re.compile(r"\b(Final|Critic)\.([A-Za-z_][A-Za-z0-9_]*)\b")
proofish = re.compile(r"\bprov(?:ed|es|en)\b|\bproofs?\b|\blaws?\b|\blemmas?\b|\btheorems?\b", re.I)
lemmaish = re.compile(r"\blemmas?\b|\btheorems?\b", re.I)
claim = re.compile(r"\bproofs?\s+that\b|\bprove[sdn]?\s+that\b|\(proved\b|"
                   r"\b(?:is|are|was|were|be|been|being)\s+(?:\w+\s+and\s+)?proved\b|\bproved\s+(?:in|by)\b", re.I)
negation = re.compile(r"\b(?:not|no|never|nor|nothing)\b|n't\b", re.I)

def negated(s, at):
    """Whether the clause before position at (back to a ';', ':', '|', a dash or 'but') negates."""
    clause = re.split(r"[;:|]|\s(?:—|--)\s|,?\s+but\s+", s[:at])[-1]
    return bool(negation.search(clause[-60:]))

def names_proof(s):
    """Whether the sentence names a proof: a law of Critic.Laws, a lemma, a dotted name."""
    return (any(re.search(r"\b" + re.escape(n) + r"\b", s) for n in laws)
            or any(t in lemmas for t in snake.findall(s))
            or any(a + "." + b in dotted for a, b in dot.findall(s)))

def units(text):
    """Paragraphs, with each list item on its own; whitespace joined."""
    out = []
    for para in re.split(r"\n\s*\n", text):
        cur = []
        for line in para.split("\n"):
            if re.match(r"\s*([-*]|\d+\.)\s", line) and cur:
                out.append(" ".join(" ".join(cur).split()))
                cur = []
            cur.append(line)
        if cur:
            out.append(" ".join(" ".join(cur).split()))
    return out

def sentences(unit):
    return re.split(r"(?<=[.!?])\s+(?=[A-Z`*(\[])", unit)

bad, cited, unnamed, claims_seen = [], set(), [], 0
for d in docs:
    for u in units(read(d)):
        if u.lstrip().startswith("#"):
            continue  # a heading ("### What is proved") claims nothing
        for s in sentences(u):
            asserted = [mt for mt in claim.finditer(s) if not negated(s, mt.start())]
            if asserted:
                claims_seen += 1
                if not names_proof(s):
                    unnamed.append(f"{d}: \"{asserted[0].group(0)}\" in: {s[:200]}")
        if not proofish.search(u):
            continue
        plain = re.sub(r"[\w./-]+\.(?:lean|md|go|json|sh)\b", " ", u)
        for s in sentences(plain):
            for t in camel.findall(s):
                if re.match(r"(Test|Benchmark|Fuzz|Example)", t):
                    continue
                cited.add(t)
                if t not in laws:
                    bad.append(f"{d}: {t} is cited as a proof and is not a law of Critic.Laws")
            for a, b in dot.findall(s):
                n = a + "." + b
                cited.add(n)
                if n not in dotted:
                    bad.append(f"{d}: {n} is cited and does not exist")
            if lemmaish.search(s):
                for t in snake.findall(s):
                    if t in fields and t not in lemmas:
                        continue
                    cited.add(t)
                    if t not in lemmas:
                        bad.append(f"{d}: `{t}` is cited as a lemma and is not a theorem of Spec/ReportFacts.lean or Spec/MergeFacts.lean")

if bad:
    fail = True
    print("FAIL docs claims: proofs cited that do not exist:")
    for b in sorted(set(bad)):
        print("  " + b)
else:
    print(f"PASS docs claims: {len(cited)} proofs cited, each one exists (Final.correct, Critic.holds, {len(laws)} laws of Critic.Laws, {len(lemmas)} lemmas of ReportFacts and MergeFacts)")

if unnamed:
    fail = True
    print("FAIL docs claims: something is said to be proved without naming the proof:")
    for b in unnamed:
        print("  " + b)
else:
    print(f"PASS docs claims: every sentence that says something is proved names its proof ({claims_seen} sentences)")

estimate = ["ceil(request text bytes / bytes_per_token)", "ceil(forwarded content bytes / bytes_per_token)", "estimated_parts"]
readers = ["docs/REFERENCE.md", "docs/OPERATIONS.md", "docs/SECURITY.md"]
lacking = [f"{d} lacks {what}" for d in readers for what in estimate if what not in " ".join(read(d).split())]
if lacking:
    fail = True
    print("FAIL docs claims: the estimate of a stream without reported usage is not given: " + "; ".join(lacking))
else:
    print("PASS docs claims: " + ", ".join(readers) + " give the estimate of a stream without reported usage")

sys.exit(1 if fail else 0)
EOF
