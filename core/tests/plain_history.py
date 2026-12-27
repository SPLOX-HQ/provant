"""History envelopes and the plain thinking fields of SDKs that discard the private block.

Every request is local, through the actual core executable. Synthetic conversations only.
"""
import json
from pathlib import Path
from subprocess import run
from sys import argv

app = argv[1] if len(argv) > 1 else str(Path(__file__).resolve().parents[1] / 'app')
thought = '  α\n\n\tразбор 🙂\u0301\n '
fields = ('reasoning_content', 'reasoning')
first = {'role': 'user', 'content': 'Question'}
last = {'role': 'user', 'content': 'Continue'}
call = {'id': 'lookup_1', 'type': 'function', 'function': {'name': 'lookup', 'arguments': '{"code":"a"}'}}
tool = {'role': 'tool', 'tool_call_id': call['id'], 'content': '42'}


def send(messages, *, target='chat/reasoning_content/always', policy='as_reasoning', reject=None):
    p = dict(module=target, issuer='test', account='local', model='unit', model_family='unit',
             account_bound=True, model_rule='exact', efforts={'none': ''}, foreign_reasoning=policy,
             hide_provider=False, context_limit=1000000, max_output=1000)
    req = {'model': 'route', 'messages': messages}
    r = run([app, 'chat'], input=json.dumps(dict(profile=p, request=req)), text=True,
            capture_output=True, timeout=15, check=True)
    head, body = r.stdout.split('\n', 1)
    obj = json.loads(body)
    if reject is not None:
        assert head == '400' and obj['error']['param'] == reject, (head, obj)
    else:
        assert head.startswith('/'), (head, obj)
    return obj


for field in fields:
    for incoming in ({field: thought}, {'reasoning': thought, 'reasoning_content': thought},
                     {'reasoning': None, 'reasoning_content': thought},
                     {'reasoning': thought, 'reasoning_content': ''}):
        for dest in fields:
            middle = {'role': 'assistant', 'content': None, **incoming}
            history = [first, middle, last, {**middle, 'tool_calls': [call]}, tool,
                       {**middle, 'content': 'Visible'}, last]
            got = send(history, target=f'chat/{dest}/always')['messages']
            assistant = [m for m in got if m['role'] == 'assistant']
            assert [m.get(dest) for m in assistant] == [thought] * 3, got
            assert [m.get('content') or '' for m in assistant] == ['', '', 'Visible']
            assert assistant[1]['tool_calls'][0]['id'] == got[4]['tool_call_id']
            assert not any('provant' in m for m in got)

msg = {'role': 'assistant', 'content': 'Visible', 'reasoning': thought}
for role in ('system', 'developer', 'user', 'assistant', 'tool'):
    changed = {'role': role, 'content': 'A', 'not_a_field': None}
    send([changed, last], reject='messages[0].not_a_field')
    send([first, changed, last], reject='messages[1].not_a_field')
send([first, {**msg, 'reasoning_content': thought + '!'}, last], reject='messages[1].reasoning')
for field in fields:
    for invalid in (False, 1, [], {'payload': 'x'}):
        send([first, {**msg, field: invalid}, last], reject=f'messages[1].{field}')
send([first, {**last, 'reasoning': thought}], reject='messages[1].reasoning')
send([first, {**msg, 'audio': {'data': 'a'}}, last], reject='messages[1].audio')
send([first, {**msg, 'function_call': {}, 'name': 'a'}, last], reject='messages[1].function_call')
for target, policy in [('chat/reasoning_content/always', 'drop'),
                       ('anthropic/anthropic', 'as_reasoning'), ('anthropic/anthropic', 'as_text')]:
    body = send([first, msg, last], target=target, policy=policy)
    assert 'разбор' not in json.dumps(body, ensure_ascii=False), body
print('PASS: plain reasoning aliases, thinking-only turns, tool turns, refusal paths and foreign policy')
