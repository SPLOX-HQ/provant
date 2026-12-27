#!/usr/bin/env python3
"""Markdown table check: every row of a table has its header's column count. GFM splits a cell on
every '|' that is not escaped, inside a code span too, so a literal '|' in a cell must be written
'\\|'. Prints each bad row with file:line, the expected and the found count, then "bad rows: N";
exits 1 when N > 0.

Usage: scripts/check-md-tables.py FILE..."""
import re
import sys


def cells(line):
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith("\\|"):
        s = s[:-1]
    return re.split(r"(?<!\\)\|", s)


SEP = re.compile(r"^\s*\|?\s*:?-{3,}:?\s*(\|\s*:?-{3,}:?\s*)*\|?\s*$")

bad = 0
tables = 0
for path in sys.argv[1:]:
    lines = open(path, encoding="utf-8").read().split("\n")
    in_code = False
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.lstrip().startswith("```"):
            in_code = not in_code
            i += 1
            continue
        if not in_code and ln.lstrip().startswith("|") and i + 1 < len(lines) and SEP.match(lines[i + 1]):
            tables += 1
            n = len(cells(ln))
            j = i + 2
            while j < len(lines) and lines[j].lstrip().startswith("|"):
                m = len(cells(lines[j]))
                if m != n:
                    bad += 1
                    print(f"{path}:{j + 1}: header has {n} columns, row has {m}: {lines[j][:160]}")
                j += 1
            i = j
            continue
        i += 1
print(f"tables: {tables} in {len(sys.argv) - 1} files")
print(f"bad rows: {bad}")
sys.exit(1 if bad else 0)
