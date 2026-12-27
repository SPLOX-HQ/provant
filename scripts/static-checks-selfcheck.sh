#!/usr/bin/env bash
# The static-check step can fail: scripts/static-checks.sh run on a temporary copy of the tracked
# Go files with one finding planted at a time (a staticcheck SA4006, a go vet printf mismatch, an
# unformatted file) and with staticcheck missing from PATH must exit non-zero each time, and the
# untouched copy must pass. The copy shares core/ (the cgo headers) through a symlink.
set -uo pipefail
cd "$(dirname "$0")/.." || exit 1
ROOT=$(pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
copy() {
  rm -rf "$tmp/c"; mkdir -p "$tmp/c"
  git ls-files -z -- '*.go' go.mod go.sum 'internal/**/testdata/*' 'internal/store/migrations/*' \
    | xargs -0 -I{} cp --parents {} "$tmp/c/"
  cp --parents internal/core/lib.c internal/core/lib.h "$tmp/c/"
  ln -s "$ROOT/core" "$tmp/c/core"
}
run() { STATIC_SKIP_VULN=1 "$ROOT/scripts/static-checks.sh" "$tmp/c" >"$tmp/out" 2>&1; }
fail=0
copy
if run; then echo "untouched copy: PASS"; else echo "untouched copy: FAIL (expected PASS)"; cat "$tmp/out"; fail=1; fi

plant() { # name, file, content, grep
  copy
  printf '%s\n' "$3" >"$tmp/c/$2"
  if run; then echo "planted $1: the step PASSED (expected FAIL)"; fail=1
  elif grep -q "$4" "$tmp/out"; then echo "planted $1: the step FAILS ($(grep -m1 "$4" "$tmp/out" | sed 's/^ *//'))"
  else echo "planted $1: failed without naming it"; cat "$tmp/out"; fail=1
  fi
}
plant "SA4006 (staticcheck)" internal/gateway/zz_planted_test.go \
  $'package gateway\n\nimport (\n\t"strings"\n\t"testing"\n)\n\nfunc TestPlanted(t *testing.T) {\n\tx := strings.Repeat("a", 1)\n\tx = strings.Repeat("b", 2)\n\tt.Log(x)\n}' 'SA4006'
plant "printf mismatch (go vet)" internal/gateway/zz_planted_test.go \
  $'package gateway\n\nimport (\n\t"fmt"\n\t"testing"\n)\n\nfunc TestPlanted(t *testing.T) {\n\tt.Log(fmt.Sprintf("%d", "s"))\n}' 'go vet ./...: FINDINGS'
plant "unformatted file (gofmt)" internal/gateway/zz_planted_test.go \
  $'package gateway\n\nimport "testing"\n\nfunc TestPlanted(t *testing.T) {\n  t.Log("planted")\n}' 'gofmt -l: not formatted'

copy
if PATH=$(echo "$PATH" | tr ':' '\n' | grep -v -e "$(go env GOPATH)/bin" | paste -sd:) \
   STATIC_GOBIN="$tmp/no-gobin" STATIC_SKIP_VULN=1 "$ROOT/scripts/static-checks.sh" "$tmp/c" >"$tmp/out" 2>&1; then
  echo "staticcheck missing: the step PASSED (expected FAIL)"; fail=1
elif grep -q 'staticcheck: NOT INSTALLED' "$tmp/out"; then echo "staticcheck missing: the step FAILS (staticcheck: NOT INSTALLED)"
else echo "staticcheck missing: failed for another reason"; cat "$tmp/out"; fail=1
fi
[ $fail = 0 ] && echo "PASS static-check step fails on every planted finding and on a missing tool"
exit $fail
