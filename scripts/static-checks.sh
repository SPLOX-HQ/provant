#!/usr/bin/env bash
# Static checks of the Go module in DIR (default: this repository): gofmt -l, go vet ./...,
# go mod tidy -diff, staticcheck ./... and govulncheck ./... (core/ holds Lean, no Go).
# Exits non-zero when any tool reports a finding, fails, or is not installed: a missing tool is a
# failure, never a skip. STATIC_SKIP_VULN=1 leaves govulncheck out, which reads the vulnerability
# database: for the self-check, and for CI, which runs it in a step of its own.
set -uo pipefail
dir="${1:-$(cd "$(dirname "$0")/.." && pwd)}"
cd "$dir" || exit 1
bin=${STATIC_GOBIN:-$(go env GOPATH)/bin}
tool() { command -v "$1" 2>/dev/null || { [ -x "$bin/$1" ] && echo "$bin/$1"; } || true; }
rc=0

files=$(find . -name '*.go' -not -path './core/*' -not -path './.git/*' -not -path './tmp/*' -not -path './dist/*')
bad=$(gofmt -l $files 2>&1)
if [ -n "$bad" ]; then echo "gofmt -l: not formatted: $bad"; rc=1; else echo "gofmt -l: clean"; fi

if go vet ./...; then echo "go vet ./...: clean"; else echo "go vet ./...: FINDINGS"; rc=1; fi

if tidy=$(go mod tidy -diff 2>&1); then echo "go mod tidy -diff: tidy"
else echo "go mod tidy -diff: go.mod or go.sum is not tidy:"; echo "$tidy" | head -20; rc=1
fi

sc=$(tool staticcheck)
if [ -z "$sc" ]; then
  echo "staticcheck: NOT INSTALLED (go install honnef.co/go/tools/cmd/staticcheck@v0.8.2)"; rc=1
elif "$sc" ./...; then echo "staticcheck ./...: clean"
else echo "staticcheck ./...: FINDINGS"; rc=1
fi

if [ "${STATIC_SKIP_VULN:-}" != 1 ]; then
  vc=$(tool govulncheck)
  if [ -z "$vc" ]; then
    echo "govulncheck: NOT INSTALLED (go install golang.org/x/vuln/cmd/govulncheck@v1.11.0)"; rc=1
  elif "$vc" ./...; then echo "govulncheck ./...: no vulnerability reached"
  else echo "govulncheck ./...: FINDINGS"; rc=1
  fi
fi
exit $rc
