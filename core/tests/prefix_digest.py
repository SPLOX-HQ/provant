"""Synthetic sealed histories. Run with: python3 core/tests/prefix_digest.py core/app

Compare issuance and replay against an independent hashlib encoding. Time only the core
process (child CPU; no fixture generation, provider, or credentials). Check every returned
signature, so dropping or bypassing the seals cannot make the benchmark pass.
"""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from resource import RUSAGE_CHILDREN, getrusage
from statistics import median
from subprocess import run
from sys import argv

app = argv[1] if len(argv) > 1 else str(Path(__file__).resolve().parents[1] / 'app')
model = dict(efforts={'high': 'high'}, price=dict(out=1, cache_read=1, cache_write=1, **{'in': 1}),
             capabilities=dict(context=4000000, max_output=1024, tools=True, vision=False, reasoning=True))
config = dict(version=1, health=dict(allowed_fails=1, cooldown_seconds=2), keys={}, routes={},
              providers={'a': dict(module='anthropic/anthropic', url='https://invalid.invalid', key='env:UNUSED')},
              deployments=[dict(provider='a', name='v1', model='family', issuer='a', account_bound=False,
                                model_rule='any', request_tail=True)], models={'family': model})
tools = [dict(type='function', function=dict(name='lookup', description='test', parameters={'type': 'object'}))]


def cpu():
    r = getrusage(RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def call(msgs, reply=False, enabled=True, functions=tools):
    cfg = deepcopy(config)
    cfg['deployments'][0]['request_tail'] = enabled
    cmd = dict(config=cfg, deployment='a/v1', request=dict(model='route', messages=msgs, tools=functions))
    if reply:
        cmd['response'] = dict(type='message', role='assistant', model='v1', id='local', stop_reason='end_turn',
                               usage=dict(input_tokens=4, output_tokens=2), content=[
                                   dict(type='thinking', thinking='r0', signature='sig-0'),
                                   dict(type='text', text='a0')])
    raw = json.dumps(cmd, ensure_ascii=False).encode()
    start = cpu()
    proc = run([app, 'reply_routed' if reply else 'chat_routed'], input=raw, capture_output=True, timeout=30)
    elapsed = cpu() - start
    head, _, body = proc.stdout.partition(b'\n')
    assert proc.returncode == 0 and (head == b'200' if reply else head.startswith(b'/')), (head, body[:300])
    out = json.loads(body)
    if reply:
        return out['choices'][0]['message']
    return [p['signature'] for m in out['messages'] for p in m['content'] if 'signature' in p], elapsed


def string(s):
    return f'{len(s)};{s}'


def text(role, s):
    return dict(role=role, content=s)


def seal(answer):
    return answer['provant']['parts'][0]['seal']


def history(n, tail='', width=0):
    system = 'rules;世界'
    msgs = [text('system', system)]
    header = '1;T' + string(system) + '-1;6;lookup4;testo,4;types6;object}'
    current = sha256(('V2;' + header).encode())
    suffix = 'S-1;T' + string(tail) + '-' if tail else ''
    frame = 'S' + string(sha256(suffix.encode()).hexdigest()) if tail else ''
    for i in range(n):
        q = f'Q{i}·' + 'x' * width
        msgs.append(text('user', q))
        current.update(('U1;T' + string(q) + '-').encode())
        snapshot = current.copy()
        snapshot.update((frame + '.').encode())
        binding = 'v2:' + snapshot.hexdigest()
        r, sig, a = f'r{i}', f'sig-{i}', f'a{i}'
        tag = dict(module='anthropic/anthropic', issuer='a', account='a', model='v1', model_family='family',
                   end_user=None, prefix_hash=binding, payload=sig)
        parts = [dict(type='reasoning', text=r, seal=tag), dict(type='text', length=len(a))]
        msgs.append(dict(role='assistant', content=a, provant=dict(parts=parts, route='')))
        current.update(('M2;H' + string(r) + '+' + string(sig) + 'T' + string(a) + '-').encode())
    msgs.append(text('user', 'next'))
    if tail:
        msgs.append(text('system', tail))
    return msgs


def checks():
    for tail in ('', 'tail;é'):
        msgs = history(4, tail)
        expected = [f'sig-{i}' for i in range(4)]
        assert call(msgs)[0] == expected
        assert call(msgs, enabled=False)[0] == ([] if tail else expected)
        # A single turn can carry several seals. A failure of one is not cached for the other.
        both = history(1, tail)
        both[2]['provant']['parts'].insert(0, deepcopy(both[2]['provant']['parts'][0]))
        seal(both[2])['payload'] = 'first'
        assert call(both)[0] == ['first', 'sig-0']
        seal(both[2])['prefix_hash'] = 'v2:' + '0' * 64
        assert call(both)[0] == ['sig-0']
        # A new answer's seal is bound to the turns before it.
        prefix = msgs[:8] + (msgs[-1:] if tail else [])
        assert seal(call(prefix, reply=True))['prefix_hash'] == seal(msgs[8])['prefix_hash']
        edited = deepcopy(msgs)
        edited[3]['content'] += '!'
        assert call(edited)[0] == expected[:1]
        edited = deepcopy(msgs)
        edited[0]['content'] += '!'
        assert not call(edited)[0]
        changed = deepcopy(tools)
        changed[0]['function']['description'] += '!'
        assert not call(msgs, functions=changed)[0]
        edited = deepcopy(msgs)
        seal(edited[2])['payload'] = 'edited'
        assert call(edited)[0] == ['edited']  # payload, not the tag, binds all later turns
        for alter in (lambda h: h[3:], lambda h: 'v2:' + h, lambda h: 'v3:' + h[3:], lambda h: h.upper()):
            edited = deepcopy(msgs)
            s = seal(edited[4])
            s['prefix_hash'] = alter(s['prefix_hash'])
            assert call(edited)[0] == expected[:1] + expected[2:]
        if tail:
            edited = deepcopy(msgs)
            edited[-1]['content'] += '!'
            assert not call(edited)[0]
            for field in ('issuer', 'model', 'model_family', 'account', 'end_user'):
                edited = deepcopy(msgs)
                seal(edited[2])[field] = 'other'
                assert call(edited)[0] == expected[1:]
    print('PASS issuance, replay, exact and moving-tail integrity')


def benchmark():
    # Four times as many sealed turns: tolerate machine noise, not a ~16x rehash.
    for name in ('exact', 'request_tail'):
        times = []
        for n in (120, 240, 480):
            # Grow the instruction too, to catch a full rehash of the moving tail per seal.
            tail = 'instruction ' * (8 * n) if name == 'request_tail' else ''
            msgs = history(n, tail, width=256)
            samples = []
            for _ in range(3):
                signatures, elapsed = call(msgs)
                assert signatures == [f'sig-{i}' for i in range(n)], (name, n, len(signatures))
                samples.append(elapsed)
            times.append(median(samples))
            # Keep the size, indices and last instruction; edit just the middle user turn.
            middle = msgs[1 + 2 * (n // 2)]
            middle['content'] = middle['content'].replace('Q', 'X')
            assert call(msgs)[0] == [f'sig-{i}' for i in range(n // 2)]
        print(f'{name} CPU ms at 120/240/480 assistant turns:', *(round(t * 1000, 1) for t in times))
        assert times[-1] < 9 * times[0], (name, times)


if __name__ == '__main__':
    checks()
    benchmark()
