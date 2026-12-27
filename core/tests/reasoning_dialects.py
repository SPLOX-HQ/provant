"""Reasoning of chat.completions providers that return it as text or as structured blocks.

For each field such a provider uses (`reasoning`, `reasoning_details`, `reasoning_content`), checks
that its reasoning goes back to it in the same field, unchanged, and never to an Anthropic or Gemini
target, nor after an edit of the history or of the moving instruction, nor with `request_tail` off.

Runs the core binary only: no network, no credentials, synthetic data.
  python3 core/tests/reasoning_dialects.py [path to the binary app, default core/app]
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


config['providers']['c'] = dict(module='chat/reasoning_details/always', url='https://invalid.invalid', key='env:UNUSED')
config['deployments'].append(dict(provider='c', name='v1', model='family', issuer='c', account_bound=True, request_tail=True))
tail = dict(role='system', content='temporary')
start = dict(role='user', content='first')
next_user = dict(role='user', content='second')
details = [dict(type='reasoning.text', text='private-text', index=0), dict(type='reasoning.encrypted', data='private-data', index=1)]
for carrier, field in [('reasoning_details','reasoning'), ('reasoning_details','reasoning_details'), ('reasoning','reasoning'), ('reasoning_content','reasoning_content')]:
    cfg = deepcopy(config)
    cfg['providers']['c']['module'] = 'chat/' + carrier + '/always'
    data = details if field == 'reasoning_details' else 'private-text'
    msg = dict(role='assistant', content='public', **{field: data})
    answer = dict(choices=[dict(message=msg, finish_reason='stop')], usage=dict(prompt_tokens=5, completion_tokens=2))
    old = call('c', [start, tail], answer, cfg=cfg)
    history = [start, old, next_user, tail]
    own = call('c', history, cfg=cfg)['messages'][1]
    assert own[field] == data and own['content'] == 'public'
    for target in ('a', 'b'):
        text = json.dumps(call(target, history, cfg=cfg))
        assert 'public' in text and 'private-' not in text
    for edited in [[dict(start, content='edited'), *history[1:]], history[:-1], history[:-1]+[dict(tail, content='changed')]]:
        assert 'private-' not in json.dumps(call('c', edited, cfg=cfg))
    cfg['deployments'][-1]['request_tail'] = False
    assert 'private-' not in json.dumps(call('c', history, cfg=cfg))
print('PASS text, ordered blocks, cross-protocol isolation, edits and opt-out')
