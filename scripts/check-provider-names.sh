#!/usr/bin/env bash
# No LLM provider or model is named in runtime code outside the provider adapters, so that nothing
# else in the gateway depends on one. Lists every code line (comments left out) of the non-test Go
# files of internal/ and cmd/ that names one, and fails on any. The only files left out are the
# adapters in ADAPTERS, which also hold the cloud token endpoint, its scope and the host suffixes.
set -uo pipefail
cd "$(dirname "$0")/.."
ADAPTERS='internal/gateway/providers.go'
files=$(git ls-files 'internal/*.go' 'cmd/*.go' | grep -v '_test.go$' | grep -v -x -F -f <(printf '%s\n' $ADAPTERS))
pat='openai|anthropic|claude|\bgpt|gemini|google|vertex|bedrock|azure|mistral|llama|cohere|openrouter|haiku|sonnet|opus|\bflash\b|deepseek|\bxai\b|grok|amazon|\baws\b|titan|text-embedding|foundry|qwen|perplexity|groq'
# shellcheck disable=SC2086
hits=$(grep -n -i -E "$pat" $files | grep -v -E '^[^:]+:[0-9]+:[[:space:]]*//' || true)
echo "provider adapter files left out: $ADAPTERS"
echo "code lines naming a provider or model outside them: $(grep -c . <<<"$hits")"
if [ -n "$hits" ]; then
  echo "FAIL runtime code outside the provider adapters names a provider or model:"
  sed 's/^/  /' <<<"$hits"
  exit 1
fi
echo "PASS no runtime code line outside the provider adapters names a provider or model"
