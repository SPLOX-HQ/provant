"""Where the core puts an instruction that stands inside a conversation, and its cache marks.

Checks the request bodies for Anthropic, Gemini, OpenAI Responses and chat targets:
- system and developer messages between turns and around tool calls, their order for every short
  pattern, and `clear_at`;
- the automatic cache mark of a direct Anthropic request, and the client's own marks (at most 4);
- a sealed reasoning block, sent back only after the history it was issued for;
- the cost of cache reads and writes, and the size limit to the byte.

Runs the core binary only: no network, no credentials, synthetic data.
  python3 core/tests/placement.py [path to the binary app, default core/app]
"""
import json
from itertools import product
from pathlib import Path
from subprocess import run
from sys import argv

app = argv[1] if len(argv) > 1 else str(Path(__file__).resolve().parents[1] / 'app')
A = 'anthropic/anthropic'
R = 'responses/openai'
C = 'chat/none/never'
G = 'gemini/ai_studio'
E = {'type': 'ephemeral'}


def invoke(cmd, **kw):
    p = run([app, cmd], input=json.dumps(kw), text=True, capture_output=True, timeout=15)
    assert p.returncode == 0, (cmd, p.stderr, kw)
    return p.stdout


def target(mod=A, model="test", limit=32000):
    return dict(module=mod, issuer='test', account='local', model=model, model_family='test',
                   account_bound=True, model_rule='exact', efforts={'none': ''}, foreign_reasoning='drop',
                   hide_provider=False, context_limit=limit, max_output=256)


def project(messages, mod=A, error=None, model='test', limit=32000, **kw):
    profile = target(mod, model, limit)
    req = dict(model='client', messages=messages, **kw)
    h, b = invoke('chat', profile=profile, request=req).split('\n', 1)
    if error:
        assert not h.startswith('/') and error in b, (h, b)
    else:
        assert h.startswith('/'), (h, b)
    return json.loads(b)


def msg(role, content, **kw):
    return dict(role=role, content=content, **kw)


def roles(body):
    return [m.get('role', m.get('type')) for m in body.get('messages', body.get('input'))]


u, a, s, v = msg('user', 'q'), msg('assistant', 'a'), msg('system', 'rules'), msg('user', 'next')
w = msg('developer', 'more')
clear = msg('system', 'temp', provant={'clear_at': 'next_user_message'})
raw = [u, a, s, v]
via = json.loads(invoke('responses_read', request=dict(model='client', input=raw)))['chat']['messages']
for src in [raw, via]:
    assert roles(project(src)) == ['user', 'assistant', 'user', 'system']
    assert roles(project(src, R)) == ['user', 'assistant', 'developer', 'user']
    assert roles(project(src, C)) == ['user', 'assistant', 'system', 'user']
    assert project(src, G) == {
        'contents': [{'role': 'user', 'parts': [{'text': 'q'}]},
                     {'role': 'model', 'parts': [{'text': 'a'}]},
                     {'role': 'user', 'parts': [{'text': '<system>rules</system>'}, {'text': 'next'}]}],
        'generationConfig': {}}
b = project([u, a, s, v, w, u, a, w, v, s, v])['messages']
assert [[p['text'] for p in m['content']] for m in b] == [
    ['q'], ['a'], ['next'], ['q'], ['rules', 'more'], ['a'], ['next'], ['next'], ['more', 'rules']]
for tail in [[s], [s, a, v], [clear, v]]:
    project([u, a] + tail, error='unsupported_feature')
for mod in [C, R]:
    project([u, clear, v], mod, 'unsupported_feature')
b = project([u, s, v, clear, v, a, w, u])['messages']
assert b[3]['clear_at'] == 'next_user_message' and b[4]['role'] == 'user'
assert b[-1]['role'] == 'system'
print('PASS placement, stable order, clear_at, Responses input, chat and fallback')
call = msg('assistant', None, tool_calls=[dict(id='tc', type='function', function=dict(name='f', arguments='{}'))])
result = msg('tool', 'ok', tool_call_id='tc')
for mod, expected in [(A, ['user', 'assistant', 'user', 'system']),
                      (C, ['user', 'assistant', 'tool', 'system']),
                      (R, ['user', 'function_call', 'function_call_output', 'developer'])]:
    assert roles(project([u, call, s, result], mod)) == expected
project([u, call, clear, result], error='unsupported_feature')
print('PASS tool pairs')


# Read by the Responses reader, sent to both generateContent hosts, streamed and not.
def guser(*parts):
    return dict(role='user', parts=[dict(text=p) if isinstance(p, str) else p for p in parts])


def wrap(s):
    return '<system>' + s + '</system>'


gq, ga = guser('q'), dict(role='model', parts=[dict(text='a')])
rules, more = wrap('rules'), wrap('more')
assert project([u, s, w], G)['contents'] == [guser('q', rules, more)]
assert project([u, s, w, v], G)['contents'] == [guser('q', rules, more), guser('next')]
seq = [u, a, s, w, v, s, u, a, w, v, s]
read = json.loads(invoke('responses_read', request=dict(model='client', instructions='top', input=seq)))['chat']
assert read['messages'] == [msg('system', 'top')] + seq
for mod in [G, 'gemini/vertex']:
    for stream in [False, True]:
        path, body = invoke('chat', profile=target(mod), request=dict(read, stream=stream)).split('\n', 1)
        assert path == '/models/test:' + ('streamGenerateContent?alt=sse' if stream else 'generateContent')
        assert json.loads(body) == dict(systemInstruction=guser('top'),
            contents=[gq, ga, guser(rules, more, 'next', rules), gq, ga, guser(more, 'next', rules)],
            generationConfig={})
multi = msg('system', [dict(type='text', text=t) for t in ['A\n', 'Б']])
assert project([u, a, multi, v, multi, w], G)['contents'] == [
    gq, ga, guser(wrap('A\n'), wrap('Б'), 'next', wrap('A\n'), wrap('Б'), more)]
dropped = msg('assistant', None, reasoning_content='drop')
assert project([u, dropped, s, v], G)['contents'] == [gq, guser(rules, 'next')]
for tail in [[a, s], [a, s, a, v], [dropped, s], [a, s, dropped, v], [a, clear, v],
             [s, clear, v], [dropped, clear], [call, clear, result]]:
    assert project([u] + tail, G, 'unsupported_feature')['error']['type'] == 'unsupported_feature'
assert project([u, clear, a], G)['contents'] == [guser('q', wrap('temp')), ga]
assert project([u, clear, a, v], G)['contents'] == [gq, ga, guser('next')]
print('PASS generateContent: Responses, top system, consecutive parts, assistant gaps and clear_at')

fc = dict(type='function_call', name='f', arguments='{}', call_id='tc')
fr = dict(type='function_call_output', output='ok', call_id='tc')
converted = json.loads(invoke('responses_read', request=dict(model='client', input=[u, fc, s, fr])))['chat']
output = dict(functionResponse=dict(name='f', response=dict(return_value='ok')))
for src in [[u, call, s, result], converted['messages']]:
    assert project(src, G)['contents'] == [gq, dict(role='model', parts=[dict(
        functionCall=dict(name='f', args={}), thoughtSignature='skip_thought_signature_validator')]),
        guser(output, rules)]
parallel = dict(call, tool_calls=call['tool_calls'] + [dict(id='tc2', type='function',
                                                          function=dict(name='g', arguments='{}'))])
second = msg('tool', 'two', tool_call_id='tc2')
assert project([u, parallel, s, result, w, second], G)['contents'][2:] == [
    guser(output, dict(functionResponse=dict(name='g', response=dict(return_value='two'))), rules, more)]
# A signed call is bound to the canonical prefix, not to the wire placement.
signed = dict(role='model', parts=[dict(functionCall=dict(name='f', args={}, id='tc'),
                                       thoughtSignature='YWJjZA==')])
greply = dict(candidates=[dict(content=signed, finishReason='STOP')],
              usageMetadata=dict(promptTokenCount=5, candidatesTokenCount=2, totalTokenCount=7))
status, reply = invoke('reply', profile=target(G), request=dict(model='client', messages=raw),
                       response=greply).split('\n', 1)
assert status == '200', reply
gsealed = json.loads(reply)['choices'][0]['message']
assert project(raw + [gsealed, w, result], G)['contents'] == [gq, ga, guser(rules, 'next'), signed,
    guser(dict(functionResponse=dict(output['functionResponse'], id='tc')), more)]
assert 'YWJjZA==' not in json.dumps(project([u, a, v, s, gsealed, w, result], G))
print('PASS generateContent: tool adjacency, native id, canonical signature replay and mutation')

for stream in [False, True]:
    for model in ['test', 'arbitrary-2']:
        b = project(raw, stream=stream, model=model)
        assert b['cache_control'] == E and json.dumps(b).count('cache_control') == 1
        assert b['stream'] == stream and b['max_tokens'] == 256
for host in ['vertex', 'bedrock_invoke', 'bedrock_mantle', 'foundry', 'deepseek', 'kimi',
             'doubao', 'zai', 'minimax', 'perplexity']:
    b = project(raw, 'anthropic/' + host)
    assert 'cache_control' not in b, host
marked = dict(type='text', text='break', cache_control=E)
for n in range(1, 5):
    b = project([msg('user', [marked] * n)])
    assert 'cache_control' not in b and json.dumps(b).count('cache_control') == n
project([msg('user', [marked] * 5)], error='invalid_request')
for seq in [[msg('system', [marked]), u], [u, a, msg('system', [marked]), v]]:
    b = project(seq)
    assert 'cache_control' not in b and json.dumps(b).count('cache_control') == 1
print('PASS cache eligibility, host isolation, explicit marks, 4/5 boundary')

# Sign a turn against the actual unprojected history. The same bytes must survive
# projection, but a client rewriting its stored prefix to wire order cannot replay them.
thinking = dict(type='thinking', thinking='private', signature='local-fixture')
response = dict(type='message', role='assistant', model='test', id='answer', stop_reason='end_turn',
                content=[thinking, dict(type='text', text='visible')],
                usage=dict(input_tokens=5, output_tokens=2, cache_creation_input_tokens=20,
                           cache_read_input_tokens=10))
status, reply = invoke('reply', profile=target(), request=dict(model='client', messages=raw),
                       response=response).split('\n', 1)
assert status == '200', reply
sealed = json.loads(reply)['choices'][0]['message']
assert project(raw + [sealed, u])['messages'][-2]['content'][0] == thinking
assert 'local-fixture' not in json.dumps(project([u, a, v, s, sealed, u]))
assert 'local-fixture' not in json.dumps(project(raw + [sealed, u], C))
config = dict(version=1, health=dict(allowed_fails=1, cooldown_seconds=2), keys={}, routes={},
              providers={'test': dict(module=A, url='https://test.invalid', key='env:UNUSED')},
              deployments=[dict(provider='test', name='variant', model='group', issuer='test')],
              models={'group': dict(efforts={'high': 'high'},
                  capabilities=dict(context=32000, max_output=1024, tools=True, vision=False, reasoning=True),
                  price={'in': 1, 'out': 2, 'cache_read': 3, 'cache_write': 4})})
usage = invoke('usage', config=config, deployment='test/variant', response=response)
assert 'input := 5, cacheRead := 10, cacheWrite := 20, output := 2' in usage, usage
assert 'cost { num := 119, den := 1000000 }' in usage, usage
print('PASS sealed prefix replay, foreign isolation and cache read/write pricing')

# Count schema collisions conservatively; the size cap must include the final marker.
schema = dict(type='object', properties={'cache_control': {'type': 'string'}})
tool = dict(type='function', function=dict(name='f', parameters=schema))
assert 'cache_control' not in project([u], tools=[tool])
size = len(json.dumps(project([u]), separators=(',', ':')).encode())
project([u], limit=size - 1, error='context_length_exceeded')
assert project([u], limit=size)['cache_control'] == E
print('PASS conservative nested count and exact wire-byte budget')

# Exhaust every short ordinary segment, with and without a closing assistant.
for length in range(1, 7):
    for pattern in product('us', repeat=length):
        mid = [msg('user' if tag == 'u' else 'system', str(i)) for i, tag in enumerate(pattern)]
        if 'u' not in pattern:
            project([u, a] + mid, error='unsupported_feature')
            continue
        for suffix in [[], [a, v]]:
            messages = project([u, a] + mid + suffix)['messages'][2:]
            group = messages[:-2] if suffix else messages
            assert [x['role'] for x in group] == ['user'] * pattern.count('u') + ['system'] * ('s' in pattern)
            expected = [str(i) for tag in 'us' for i, t in enumerate(pattern) if t == tag]
            assert [block['text'] for x in group for block in x['content']] == expected
print('PASS 240 stable groups and 6 unanchored refusals')
