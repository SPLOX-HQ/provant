"""Encrypted reasoning of two OpenAI Responses providers in one conversation.

Checks that each provider gets back its own encrypted reasoning and never the other's, that both
answers' visible text goes to both, that an instruction moved to the new end keeps this working
(`request_tail`), that an edit of it or of the history does not, and that Anthropic and Gemini targets
get none of it.

Runs the core binary only: no network, no credentials, synthetic data.
  python3 core/tests/encrypted_reasoning.py [path to the binary app, default core/app]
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
msgs = [dict(role='user', content='first')]
for n in ('p', 'q'):
    private = dict(type='reasoning', id='rs_'+n, encrypted_content='opaque-'+n, summary=[])
    text = dict(type='message', id='msg_'+n, role='assistant', content=[dict(type='output_text',text='visible-'+n)])
    reply = dict(status='completed', output=[private,text], usage=dict(input_tokens=2,output_tokens=3))
    msgs += [call(n, msgs+[tail], reply), dict(role='user', content='continue-'+n)]
for n in ('p', 'q'):
    body = call(n, msgs+[tail]); raw = json.dumps(body)
    assert body['store'] is False and 'reasoning.encrypted_content' in body['include']
    assert all(('visible-'+k) in raw for k in ('p','q'))
    assert [i['encrypted_content'] for i in body['input'] if i.get('type')=='reasoning']==['opaque-'+n]
    for bad in [msgs, msgs+[dict(tail,content='new')], [dict(msgs[0],content='edit')]+msgs[1:]+[tail]]:
        assert 'opaque-' not in json.dumps(call(n,bad))
for n in ('a','b'):
    assert 'opaque-' not in json.dumps(call(n,msgs+[tail]))
print('PASS: encrypted item isolation and moving instruction recovery')
