#!/usr/bin/env bash
# Greps every file git tracks for the secret values this machine holds: the provider key files
# named in SECRET_FILES (space-separated; none by default), the Vertex service-account key named in
# VERTEX_KEY_FILE (its private key lines, key id, client id and e-mail; none by default) and the
# values of .env. Prints only file names and counts, never a value. Exit 1 when any value is found.
#   SECRET_FILES="a b" VERTEX_KEY_FILE=... ./scripts/check-secrets.sh
set -euo pipefail
cd "$(dirname "$0")/.."
pat=$(mktemp)
chmod 600 "$pat"
trap 'rm -f "$pat"' EXIT
sources=0
for f in ${SECRET_FILES:-}; do
  [ -r "$f" ] || continue
  tr -d '\r' <"$f" | sed 's/^[[:space:]]*//; s/[[:space:]]*$//' | awk 'length($0) >= 8' >>"$pat"
  sources=$((sources + 1))
done
vx="${VERTEX_KEY_FILE:-}"
if [ -n "$vx" ] && [ -r "$vx" ]; then
  python3 - "$vx" >>"$pat" <<'EOF'
import json, sys
k = json.load(open(sys.argv[1]))
for f in ("private_key_id", "client_id", "client_email"):
    if len(str(k.get(f, ""))) >= 8:
        print(k[f])
for line in str(k.get("private_key", "")).splitlines():
    if len(line) >= 16 and "PRIVATE KEY" not in line:
        print(line)
EOF
  sources=$((sources + 1))
fi
if [ -r .env ]; then
  sed -n 's/^[A-Za-z_][A-Za-z0-9_]*=//p' .env | sed "s/^['\"]//; s/['\"]$//" | awk 'length($0) >= 8' >>"$pat"
  sources=$((sources + 1))
fi
n=$(wc -l <"$pat")
echo "secret values: $n, from $sources sources"
[ "$n" -gt 0 ] || { echo "no secret source readable: nothing to check" ; exit 0; }
hits=$(git ls-files -z | xargs -0 grep -l -F -f "$pat" -- 2>/dev/null || true)
if [ -n "$hits" ]; then
  echo "secret values found in tracked files:"
  echo "$hits" | sed 's/^/  /'
  exit 1
fi
echo "tracked files: $(git ls-files | wc -l), none contains a secret value"
