"""A conversation that alternates between two providers, replayed as a client replays it.

Checks that each provider gets back its own reasoning blocks, unchanged and in their places, and none
of the other's: with two chat providers, and with an Anthropic and a chat provider under one issuer
name and account. Another account, issuer or model of the deployment, or an edited message, stops
it. With `foreign_reasoning: as_reasoning` the other provider's reasoning goes as plain text only.

Runs the core binary only: no network, no credentials, synthetic data.
  python3 core/tests/turns.py [path to the binary app, default core/app]
"""
import json
import subprocess
import sys
from copy import deepcopy
from pathlib import Path

app = sys.argv[1] if len(sys.argv) > 1 else str(Path(__file__).resolve().parents[1] / 'app')
config = dict(version=1, health=dict(allowed_fails=1, cooldown_seconds=2), keys={}, routes={},
              providers={}, deployments=[], models={'group': dict(efforts={'high': 'high'},
                  capabilities=dict(context=32000, max_output=1024, tools=True, vision=False, reasoning=True),
                  price={'in': 1, 'out': 1, 'cache_read': 1, 'cache_write': 1})})
for src in ['left', 'right']:
    config['providers'][src] = dict(module='chat/reasoning_details/always',
                                    url='https://' + src + '.invalid', key='env:UNUSED')
    config['deployments'].append(dict(provider=src, name='variant', model='group', issuer=src,
                                      account_scope=src+'-1', foreign_reasoning='drop'))


def run(src, msgs, cfg=config, answer=None):
    d = next(x for x in cfg['deployments'] if x['provider'] == src)
    q = dict(config=cfg, deployment=src+'/'+d['name'], request=dict(model='route', messages=msgs))
    if answer is not None:
        q['response'] = dict(choices=[dict(index=0, finish_reason='stop', message=answer)],
                             usage=dict(prompt_tokens=5, completion_tokens=2, total_tokens=7))
    if answer is not None and 'stop_reason' in answer:
        q['response'] = answer
    cmd = 'reply_routed' if answer is not None else 'chat_routed'
    p = subprocess.run([app, cmd], input=json.dumps(q).encode(), capture_output=True, timeout=15)
    assert p.returncode == 0, (cmd, p.returncode)
    head, body = p.stdout.split(b'\n', 1)
    assert head == b'200' if answer is not None else head.startswith(b"/"), (head, json.loads(body).get("error", {}).get("message"))
    return json.loads(body)


def block(n):
    return [dict(type='reasoning.text', text=f'R{n}', index=0, extra={'v': [1, False]}),
            dict(type='reasoning.encrypted', data=f'fake-{n}', index=1)]


def history(src, msgs, cfg=config):
    return [m for m in run(src, msgs, cfg)['messages'] if m['role'] == 'assistant']


msgs = []
for n, src in enumerate(['left', 'right'] * 2):
    msgs.append(dict(role='user', content=f'Q{n}'))
    view = history(src, msgs)
    assert [m['content'] for m in view] == [f'A{i}' for i in range(n)]
    assert [m.get('reasoning_details') for m in view] == [block(i) if i % 2 == n % 2 else None for i in range(n)]
    answer = dict(role='assistant', content=f'A{n}', reasoning=f'R{n}', reasoning_details=block(n))
    msg = run(src, msgs, answer=answer)['choices'][0]['message']
    assert json.loads(msg['provant']['parts'][0]['seal']['payload']) == block(n)
    msgs.append(msg)
    print('PASS', n + 1, src, 'original blocks at', [i for i,m in enumerate(view) if 'reasoning_details' in m])
msgs.append(dict(role='user', content='next'))
frozen = deepcopy(msgs)
for change in [dict(account_scope='left-2'), dict(issuer='relay'), dict(name='variant-2'), dict(account_scope=None)]:
    cfg = deepcopy(config)
    cfg['deployments'][0].update(change)
    assert not any('reasoning_details' in m for m in history('left', msgs, cfg))
    print('PASS isolated', list(change))
changed = deepcopy(msgs)
changed[0]['content'] = 'edited'
assert not any('reasoning_details' in m for m in history('left', changed))
assert history('left', msgs)[2]['reasoning_details'] == block(2)
assert msgs == frozen
print('PASS prefix invalidation and original replay')

# Repeat across different protocols. Use the same issuer label and account to isolate
# protocol binding. The opaque array and the signed block stay in their own positions.
other = deepcopy(config)
other['providers']['left']['module'] = 'anthropic/anthropic'
other['deployments'][1].update(issuer='left', account_scope='left-1')
branch = []
for n, src in enumerate(['left', 'right'] * 2):
    branch.append(dict(role='user', content=f'Q{n}'))
    prior = history(src, branch, other)
    if src == 'left':
        assert 'fake-' not in json.dumps(prior)
        seen = [b['signature'] for m in prior for b in m['content'] if b['type'] == 'thinking']
        assert seen == [f'sig-{i}' for i in range(0,n,2)]
        native = dict(type='message', role='assistant', model='variant', id=f'msg-{n}', stop_reason='end_turn',
                      content=[dict(type='thinking', thinking=f'R{n}', signature=f'sig-{n}'),
                               dict(type='text', text=f'A{n}')], usage=dict(input_tokens=4, output_tokens=2))
    else:
        assert 'sig-' not in json.dumps(prior)
        assert [m.get('reasoning_details') for m in prior] == [block(i) if i % 2 else None for i in range(n)]
        native = dict(role='assistant', content=f'A{n}', reasoning=f'R{n}', reasoning_details=block(n))
    branch.append(run(src, branch, other, native)['choices'][0]['message'])
print('PASS cross-protocol A B A B')

plain = deepcopy(other)
plain['providers']['right']['module'] = 'chat/reasoning_content/always'
plain['deployments'][1]['foreign_reasoning'] = 'as_reasoning'
view = history('right', branch + [dict(role='user', content='next')], plain)
assert [m['reasoning_content'] for m in view] == ['R0', 'R1', 'R2', 'R3']
assert not any(k in json.dumps(view) for k in ('sig-', 'fake-', 'provant'))
print('PASS routed foreign reasoning as plain text only')
