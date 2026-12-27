"""An instruction a client keeps at the end of a conversation, moving it at every request.

With `request_tail` on a deployment, a provider's reasoning issued while the instruction stood at the
end is still sent back when the client has moved that same instruction to the new end. Checks that
this holds over tool calls and over two providers in turn, and that nothing is sent back when the
instruction or the history before it changed, when the reasoning is another provider's, when the
option is off, or when the deployment has an `account_scope` (such a deployment never uses it).

Runs the core binary only: no network, no credentials, synthetic data.
  python3 core/tests/moving_tail.py [path to the binary app, default core/app]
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


def answer(n, tool):
    if n % 2 == 0:
        block = dict(type='tool_use', id='call_a', name='lookup', input={}) if tool else dict(type='text', text=f'a{n}')
        return dict(type='message', role='assistant', model='v1', id=f'msg-{n}',
                    stop_reason='tool_use' if tool else 'end_turn', usage=dict(input_tokens=4, output_tokens=2),
                    content=[dict(type='thinking', thinking=f'r{n}', signature=f'sig-A-{n}'), block])
    part = dict(functionCall=dict(name='lookup', args={})) if tool else dict(text=f'b{n}')
    part['thoughtSignature'] = f'sig-B-{n}'
    return dict(candidates=[dict(index=0, finishReason='STOP', content=dict(role='model', parts=[part]))],
                usageMetadata=dict(promptTokenCount=4, candidatesTokenCount=2, totalTokenCount=6))


def seen(body):
    if 'contents' in body:
        return [p['thoughtSignature'] for m in body['contents'] for p in m['parts']
                if p.get('thoughtSignature', '').startswith('sig-')]
    return [p['signature'] for m in body['messages'] for p in m['content'] if 'signature' in p]


def msg(role, content, **kw):
    return dict(role=role, content=content, **kw)


tail = msg('system', 'δ-tail')
u, v = msg('user', 'q'), msg('user', 'next')
base = [msg('system', 'standing'), u]
first = call('a', base+[tail], answer(0,False))
moved = base+[first,v,tail]
assert seen(call('a', moved)) == ['sig-A-0']
assert seen(call('a', base+[tail,first,v])) == ['sig-A-0']
assert seen(call('a', moved[:-1])) == []
for replacement in [[msg('system','different')], [tail,tail], [msg('system','conflict'),tail],
                    [msg('system','δ-tail',provant={'clear_at':'next_user_message'})],
                    [msg('system',[dict(type='text',text='δ-tail',cache_control={'type':'ephemeral'})])]]:
    assert not seen(call('a', moved[:-1]+replacement))
for i in [0,1]:
    edit = deepcopy(moved)
    edit[i]['content'] += '!'
    assert not seen(call('a', edit))
assert not seen(call('a', moved, user='different'))
for field in ['account', 'model', 'model_family', 'issuer', 'end_user', 'prefix_hash']:
    edit = deepcopy(moved)
    edit[2]['provant']['parts'][0]['seal'][field] = 'different'
    assert not seen(call('a', edit)), field
# A system at a non-final position cannot be used even if an earlier digest matches.
assert not seen(call('a', moved+[msg('user','later')]))
assert not seen(call('a', moved+[msg('user','later'),msg('system','different')]))
# A seal issued after another assistant cannot use the alternative, even with the right digest.
nonuser = base+[msg('assistant','prior')]
wrong_anchor = call('a', nonuser+[tail], answer(0,False))
assert not seen(call('a', nonuser+[wrong_anchor,v,tail]))
# A request field cannot turn the policy on. Existing unknown-field rejection is fine too.
untouched = deepcopy(config)
untouched['deployments'][0].pop('request_tail')
req = dict(config=untouched, deployment='a/v1', request=dict(model='route',messages=moved,tools=tools,request_tail=True))
probe = run([app,'chat_routed'], input=json.dumps(req), capture_output=True, text=True, timeout=15)
assert probe.returncode == 0 and 'sig-A-0' not in probe.stdout
print('PASS exact and moved; changed/absent/stacked tail, edited prefix, foreign seals, anchors')

for value in [None,False]:
    cfg = deepcopy(config)
    d = cfg['deployments'][0]
    if value is None:
        d.pop('request_tail')
    else:
        d['request_tail'] = value
    assert not seen(call('a', moved, cfg=cfg))
    assert seen(call('a', base+[tail,first,v], cfg=cfg)) == ['sig-A-0']
    assert call('a', base+[tail], answer(0,False), cfg=cfg) == first
for invalid in ['true',1,None]:
    cfg = deepcopy(config)
    cfg['deployments'][0]['request_tail'] = invalid
    call('a', moved, cfg=cfg, bad=True)
cfg = deepcopy(config)
cfg['deployments'][0]['account_scope'] = 'managed'
managed = call('a', base+[tail], answer(0,False), cfg=cfg)
assert not seen(call('a', base+[managed,v,tail], cfg=cfg))
assert seen(call('a', base+[tail,managed,v], cfg=cfg)) == ['sig-A-0']
print('PASS default off, explicit false, typed config, unchanged issuance, managed strict')

history = base[:]
for n, who in enumerate('abab'):
    request = history+[tail]
    view = call(who, request)
    assert seen(view) == [f'sig-{who.upper()}-{i}' for i in range(n%2,n,2)], (n, view)
    assert json.dumps(view,ensure_ascii=False).count('δ-tail') == 1
    signed = call(who, request, answer(n,n<2))
    history.append(signed)
    if n < 2:
        history.append(msg('tool', f'result-{n}', tool_call_id=signed['tool_calls'][0]['id']))
    else:
        history.append(msg('user', f'next-{n}'))
    assert seen(call(who, history+[tail])) == seen(view)+[f'sig-{who.upper()}-{n}']
for who in 'ab':
    assert not seen(call(who, history+[msg('system','other')]))
    edit = deepcopy(history)
    edit[3]['content'] = 'different tool result'
    assert seen(call(who, edit+[tail])) == (['sig-A-0'] if who=='a' else [])
    edit = deepcopy(history)
    edit[-1]['content'] = 'different following user'
    assert seen(call(who, edit+[tail])) == seen(call(who, history+[tail]))
print('PASS A→B→A→B moved final system, tool cycles, own signatures only, edited tool vs suffix')
