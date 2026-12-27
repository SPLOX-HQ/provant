#!/usr/bin/env bash
# Data for the tests of a running gateway: sourced, with GW (its address) and TOKEN (its admin token)
# set. The gateway runs on internal/gateway/testdata/e2e.json. `fill` makes an account, users of three
# plans, virtual keys, a balance and its top-ups, charges and streams, then goes over a user's, an
# account's and a balance's limit.
fill_admin() { curl -fsS -o /dev/null -X "$1" "http://$GW$2" -H "Authorization: Bearer $TOKEN" -H 'content-type: application/json' -d "$3"; }
fill_chat() { # user, route, text[, stream]: prints the status, a refusal's too
  curl -sS -o /dev/null -w '%{http_code}\n' "http://$GW/v1/chat/completions" -H 'Authorization: Bearer sk-app-e2e' \
    -H 'content-type: application/json' -H 'X-Label-Team: fill' \
    -d "{\"model\":\"$2\",\"max_tokens\":100,\"user\":\"$1\",\"stream\":${4:-false},\"messages\":[{\"role\":\"user\",\"content\":\"$3\"}]}"
}
fill() {
  local u codes
  fill_admin POST /v1/admin/accounts '{"id":"acme","limits":[{"name":"day","window":"calendar_day","amount":300}]}'
  for u in alice bob carol; do fill_admin POST /v1/admin/users "{\"id\":\"$u\",\"plan\":\"pro\"}"; done
  fill_admin POST /v1/admin/users '{"id":"dave","plan":"free","account":"acme"}'
  fill_admin POST /v1/admin/users '{"id":"erin","plan":"prepaid"}'
  fill_admin POST /v1/admin/keys '{"user":"alice"}'
  fill_admin POST /v1/admin/keys '{"user":"bob","routes":["cheap"]}'
  fill_admin POST /v1/admin/balances/user:erin/credit '{"op_id":"topup-1","amount":10}'
  fill_admin POST /v1/admin/balances/user:erin/credit '{"op_id":"topup-2","amount":{"num":5,"den":2}}'
  fill_admin PATCH /v1/admin/users/carol '{"rpm":1000}'
  codes=$(
    for _ in 1 2 3 4 5 6; do fill_chat alice default "hello tokens:20000"; done
    for _ in 1 2 3 4; do fill_chat bob cheap "hi tokens:5000" true; done
    for _ in 1 2 3 4 5 6 7 8; do fill_chat carol default "big tokens:200000"; done # over the 5h limit
    for _ in 1 2 3 4 5; do fill_chat dave default "acct tokens:300000"; done       # over the free month
    for _ in 1 2 3 4 5 6; do fill_chat erin default "paid tokens:40000"; done
    fill_chat alice fallback "fallback route tokens:1000"
    fill_chat alice smart "write some code"
  )
  echo "filled: $(echo "$codes" | sort | uniq -c | awk '{printf "%s%s answers of %s", (NR > 1 ? ", " : ""), $1, $2}')"
  echo "$codes" | grep -q '^200$' && echo "$codes" | grep -q '^402$' || { echo "want charges and refusals"; return 1; }
}
