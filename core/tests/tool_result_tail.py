"""A moving instruction after a tool result, beside an instruction that stays in the history.

With `request_tail` on, checks that an OpenAI Responses provider's encrypted reasoning is sent back
when the temporary instruction has moved to the new end and the kept one stayed in place, and that it
is not when either of them, the tool result or the history changed, when it is not clear which
instruction is the temporary one, when the option is off, or for another issuer.

Runs the core binary only: no network, no credentials, synthetic data.
  python3 core/tests/tool_result_tail.py [path to the binary app, default core/app]
"""
from copy import deepcopy
import json
from pathlib import Path
from subprocess import run
from sys import argv

app = argv[1] if len(argv) > 1 else str(Path(__file__).resolve().parents[1] / 'app')
mods = {'a': 'anthropic/anthropic', 'b': 'gemini/ai_studio'}
model = dict(efforts={'high': 'high'}, capabilities=dict(context=32000, max_output=1024,
             tools=True, vision=False, reasoning=True), price={'in': 1, 'out': 1, 'cache_read': 1, 'cache_write': 1})
config = dict(version=1, health=dict(allowed_fails=1, cooldown_seconds=2), keys={}, routes={},
              providers={n: dict(module=m, url='https://invalid.invalid', key='env:UNUSED') for n,m in mods.items()},
              deployments=[dict(provider=n, name='v1', model='family', issuer=n, account_bound=False,
                                model_rule='any', request_tail=True) for n in mods], models={'family': model})
tools = [dict(type='function', function=dict(name='lookup', description='test', parameters={'type':'object'}))]


def call(who, msgs, response=None, cfg=config, bad=False, **extra):
    dep = next(d for d in cfg['deployments'] if d['provider'] == who)
    q = dict(config=cfg, deployment=who+'/'+dep['name'], request=dict(model='route', messages=msgs, tools=tools, **extra))
    if response is not None:
        q['response'] = response
    cmd = 'reply_routed' if response is not None else 'chat_routed'
    p = run([app, cmd], input=json.dumps(q), capture_output=True, text=True, timeout=15)
    if bad:
        assert p.returncode != 0 or not p.stdout.startswith('/'), p.stdout
        return
    assert p.returncode == 0, (cmd, p.stdout, p.stderr)
    head, body = p.stdout.split('\n', 1)
    assert head == '200' if response is not None else head.startswith('/'), (cmd, head, body)
    obj = json.loads(body)
    return obj if response is None else obj['choices'][0]['message']


for n in ('p', 'q'):
    config['providers'][n] = dict(module='responses/openai', url='https://invalid.invalid', key='env:UNUSED')
    config['deployments'].append(dict(provider=n, name='v1', model='family', issuer=n, account_bound=True, request_tail=True))
tail = dict(role='system', content='temporary')
user = dict(role='user', content='first')
fixed = dict(role='system', content='fixed')
result = dict(role='tool', tool_call_id='c1', content='result')
next_user = dict(role='user', content='continue')

def answer(msgs, n):
    item = dict(type='reasoning', id='rs'+str(n), encrypted_content='opaque'+str(n), summary=[])
    visible = (dict(type='function_call', id='fc1', call_id='c1', name='lookup', arguments='{}') if n == 1
               else dict(type='message', id='m2', role='assistant', content=[dict(type='output_text', text='ok')]))
    return call('p', msgs, dict(status='completed', output=[item, visible], usage=dict(input_tokens=2, output_tokens=3)))

def seen(msgs, target='p', cfg=config):
    body = call(target, msgs, cfg=cfg)
    return [v['encrypted_content'] for v in body['input'] if v.get('type')=='reasoning']

first = answer([user, tail], 1)
start = [user, first, result]
second = answer(start+[fixed, tail], 2)
rest = [second, next_user, tail]
assert seen(start+[fixed, tail]) == ['opaque1']
assert seen(start+[fixed]+rest) == ['opaque1', 'opaque2']
assert seen(start+[fixed]+rest, 'q') == []
for changed in [[], [dict(fixed,content='updated')], [fixed,fixed]]:
    assert 'opaque2' not in seen(start+changed+rest)
assert seen([user, first, dict(result,content='edited'), fixed]+rest) == ['opaque1']
assert seen([dict(user,content='edited'),first,result,fixed]+rest) == []
assert seen(start+[tail,tail]) == []
assert seen(start+[fixed,fixed,tail]) == []
assert seen(start+[fixed,second,next_user,dict(tail,content='changed')]) == []
assert seen(start+[fixed,second,next_user]) == []
strict=deepcopy(config)
strict['deployments'][-2]['request_tail']=False
assert seen(start+[fixed]+rest,cfg=strict)==[]
print('PASS: tool boundary, retained instruction, changed prefix and tool result, ambiguity, opt-out, issuer isolation')
