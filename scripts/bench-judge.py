#!/usr/bin/env python3
"""Judges benchmark targets on the fastest run.

usage: bench-judge.py FILE NAME=TARGET_NS [NAME=TARGET_NS ...]

FILE is the output of `go test -bench ... -count N`. For each NAME (a benchmark name without its
-GOMAXPROCS suffix) every run is printed, then its fastest, and the target is met when the fastest
run is below TARGET_NS ns/op. The machine is shared: load only adds time, so the fastest run is the
one that measures the code (acceptance.sh's "bench targets" step; scripts/test-bench-judge.sh
checks this judge on a recorded set of runs). Exit 0 when every target is met, else 1.
"""
import re
import sys


def runs_of(text, name):
    out = []
    for line in text.splitlines():
        m = re.match(r"^Benchmark%s(?:-\d+)?\s+\d+\s+([0-9.]+) ns/op" % re.escape(name), line)
        if m:
            out.append(float(m.group(1)))
    return out


def main(argv):
    if len(argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    text = open(argv[1]).read()
    ok = True
    for spec in argv[2:]:
        name, target = spec.split("=", 1)
        target = float(target)
        runs = runs_of(text, name)
        if not runs:
            print("%s: no runs" % name)
            ok = False
            continue
        for i, r in enumerate(runs, 1):
            print("%s run %d: %.0f ns/op" % (name, i, r))
        best = min(runs)
        met = best < target
        print("%s: fastest of %d runs %.0f ns/op (target < %.0f): %s" % (name, len(runs), best, target, "PASS" if met else "FAIL"))
        ok = ok and met
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
