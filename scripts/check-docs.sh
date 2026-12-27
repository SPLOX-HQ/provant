#!/usr/bin/env bash
# The documents match the repository in what a reader acts on.
#
#   scripts/check-docs.sh [ROOT]      ROOT: a checkout (default: this one)
#
#  1. migrations: the tables of docs/OPERATIONS.md name exactly the files of
#     internal/store/migrations, each with its number, and Postgres and SQLite have the same files;
#  2. tables: the "Storage" section of docs/REFERENCE.md names every table the migrations create;
#  3. links: every relative link in README.md, CONTRIBUTING.md, SECURITY.md, docs/*.md,
#     core/README.md and core/docs/*.md leads to a file of the repository, and every anchor to a
#     heading (or an id) of its document. Links to other sites are not opened;
#  4. openapi: every `provant openapi CONFIG` command names a config that exists;
#  5. init: scripts/init.sh writes provant.json and .env with mode 600. It is run in a temporary
#     folder, with the two builds it starts left out.
# Prints PASS or FAIL per check and exits non-zero on any FAIL.
set -uo pipefail
ROOT=$(cd "${1:-$(dirname "$0")/..}" && pwd) || exit 1
rc=0

python3 - "$ROOT" <<'EOF' || rc=1
import glob, html, os, re, sys, urllib.parse

root = sys.argv[1]
fail = False

def read(p):
    with open(os.path.join(root, p), encoding="utf-8") as f:
        return f.read()

def report(name, bad, good):
    global fail
    if bad:
        fail = True
        print(f"FAIL {name}:")
        for b in bad:
            print("  " + b)
    else:
        print(f"PASS {name}: {good}")

# 1. The migrations.
names = {d: {os.path.basename(f) for f in glob.glob(os.path.join(root, "internal/store/migrations", d, "*.sql"))}
         for d in ("postgres", "sqlite")}
files = names["postgres"] | names["sqlite"]
bad = [] if files else ["no file under internal/store/migrations"]
bad += [f"{f} exists for one of Postgres and SQLite only" for f in sorted(names["postgres"] ^ names["sqlite"])]
listed = set()
for row in re.findall(r"^\|.*\|\s*$", read("docs/OPERATIONS.md"), re.M):
    for f in re.findall(r"`(\d+_\w+\.sql)`", row):
        listed.add(f)
        number = re.match(r"\|\s*(\d+)\s*\|", row)
        if number and int(number.group(1)) != int(f.split("_")[0]):
            bad.append(f"docs/OPERATIONS.md gives {f} the number {number.group(1)}")
bad += [f"{f} is not in a table of docs/OPERATIONS.md" for f in sorted(files - listed)]
bad += [f"docs/OPERATIONS.md lists {f}, which does not exist" for f in sorted(listed - files)]
report("migrations", bad, f"docs/OPERATIONS.md lists the {len(files)} files of internal/store/migrations")

# 2. The tables they create.
tables = set()
for f in glob.glob(os.path.join(root, "internal/store/migrations/*/*.sql")):
    with open(f, encoding="utf-8") as src:
        tables |= set(re.findall(r'^\s*CREATE\s+TABLE\s+(?:IF\s+NOT\s+EXISTS\s+)?"?(\w+)', src.read(), re.M | re.I))
section = re.search(r"^(#+) [^\n]*\bstorage\b[^\n]*\n(.*?)(?=^#{1,6} |\Z)", read("docs/REFERENCE.md"), re.M | re.S | re.I)
if not tables or not section:
    bad = ["no table found in the migrations" if not tables else "docs/REFERENCE.md has no heading with the word Storage"]
else:
    bad = [f"the storage section of docs/REFERENCE.md does not name `{t}`" for t in sorted(tables) if f"`{t}`" not in section.group(2)]
report("tables", bad, f"docs/REFERENCE.md names the {len(tables)} tables the migrations create")

# 3. The links. Code is taken out first, its line breaks kept so that line numbers stay right.
def prose(text):
    out, fence = [], None
    for line in text.split("\n"):
        m = re.match(r"\s*(`{3,}|~{3,})", line)
        if fence:
            if m and m.group(1).startswith(fence):
                fence = None
            out.append("")
        elif m:
            fence = m.group(1)
            out.append("")
        else:
            out.append(line)
    paragraphs = re.split(r"(\n\s*\n)", "\n".join(out))
    code = re.compile(r"(?<!`)(`+)(?!`)(.+?)(?<!`)\1(?!`)", re.S)
    return "".join(code.sub(lambda m: "x" + "\n" * m.group(0).count("\n"), p) for p in paragraphs)

def anchors(text):
    """The anchors GitHub gives a document: a slug of each heading, and explicit ids."""
    found, seen, fence = set(), {}, None
    for line in text.split("\n"):
        m = re.match(r"\s*(`{3,}|~{3,})", line)
        if m:
            fence = None if fence and m.group(1).startswith(fence) else fence or m.group(1)
            continue
        if fence:
            continue
        found |= set(re.findall(r"<\w+[^>]*\b(?:id|name)=\"([^\"]+)\"", line))
        h = re.match(r"#{1,6}\s+(.*?)\s*#*\s*$", line)
        if h:
            title = re.sub(r"!?\[([^\]]*)\]\([^)]*\)", r"\1", html.unescape(h.group(1)))
            slug = re.sub(r"[^\w\- ]", "", title.lower()).replace(" ", "-")
            n = seen.get(slug, 0)
            seen[slug] = n + 1
            found.add(f"{slug}-{n}" if n else slug)
    return found

documents = [p for p in ("README.md", "CONTRIBUTING.md", "SECURITY.md", "core/README.md") if os.path.exists(os.path.join(root, p))]
documents += sorted(os.path.relpath(f, root) for d in ("docs", "core/docs") for f in glob.glob(os.path.join(root, d, "*.md")))
cache, bad, count = {}, [], 0
link = re.compile(r"\]\(\s*<?([^)\s>]+)>?(?:\s+[\"'][^)]*)?\s*\)|^\s{0,3}\[[^\]]+\]:\s*<?([^\s>]+)|\b(?:href|src)=\"([^\"]+)\"", re.M)
for doc in documents:
    text = prose(read(doc))
    for m in link.finditer(text):
        target = next(g for g in m.groups() if g)
        if re.match(r"[a-zA-Z][a-zA-Z0-9+.-]*:|//", target):
            continue
        count += 1
        at = f"{doc}:{text.count(chr(10), 0, m.start()) + 1}: {target}"
        path, _, anchor = target.partition("#")
        path, anchor = urllib.parse.unquote(path), urllib.parse.unquote(anchor)
        dest = os.path.normpath(os.path.join(os.path.dirname(doc), path)) if path else doc
        if dest.startswith("..") or os.path.isabs(dest):
            bad.append(f"{at} leads out of the repository")
        elif not os.path.exists(os.path.join(root, dest)):
            bad.append(f"{at} leads to no file")
        elif anchor and not dest.endswith(".md"):
            bad.append(f"{at} has an anchor, and {dest} is not a Markdown document")
        elif anchor:
            if dest not in cache:
                cache[dest] = anchors(read(dest))
            if anchor not in cache[dest]:
                bad.append(f"{at}: {dest} has no such heading")
report("links", bad, f"{count} relative links in {len(documents)} documents")

# 4. The openapi command.
commands = [(doc, c) for doc in documents for c in re.findall(r"\bprovant openapi\s+([\w./-]+\.json)\b", read(doc))]
bad = [f"{doc}: provant openapi {c}: there is no {c}" for doc, c in commands if not os.path.exists(os.path.join(root, c))]
if not commands:
    bad = ["no document has the command that writes openapi.yaml (provant openapi CONFIG)"]
report("openapi", bad, ", ".join(sorted({f"{doc} runs it on {c}" for doc, c in commands})))

sys.exit(1 if fail else 0)
EOF

# 5. The modes of the files scripts/init.sh writes. They hold keys.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/scripts"
cp "$ROOT/scripts/init.sh" "$ROOT/scripts/init-env.sh" "$tmp/scripts/"
cp "$ROOT/provant.example.json" "$tmp/"
for build in build-core.sh build.sh; do printf '#!/bin/sh\n' >"$tmp/scripts/$build"; chmod +x "$tmp/scripts/$build"; done
if ! (umask 022 && cd "$tmp" && ./scripts/init.sh) >"$tmp/out" 2>&1; then
  echo "FAIL init: scripts/init.sh failed:"; sed 's/^/  /' "$tmp/out"; rc=1
else
  modes=$(stat -c '%n %a' "$tmp/provant.json" "$tmp/.env" 2>&1 | sed "s|$tmp/||" | paste -sd, | sed 's/,/, /')
  if [ "$modes" = "provant.json 600, .env 600" ]; then
    echo "PASS init: scripts/init.sh writes $modes"
  else
    echo "FAIL init: scripts/init.sh writes $modes (want mode 600)"; rc=1
  fi
fi
exit $rc
