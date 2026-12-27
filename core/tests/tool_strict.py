"""Function strictness from each client to each wire, and its effect on replay.

Uses only the local core binary, with synthetic JSON.
  python3 core/tests/tool_strict.py [path to the binary app, default core/app]
"""
import json
from pathlib import Path
from subprocess import run
from sys import argv

app = argv[1] if len(argv) > 1 else str(Path(__file__).resolve().parents[1] / 'app')
chat = 'chat/none/never'
absent = object()
schema = dict(type='object', properties={'strict': {'type': 'string'}},
              required=['strict'], additionalProperties=False)


def command(cmd, **args):
    p = run([app, cmd], input=json.dumps(args), capture_output=True, text=True, timeout=15)
    assert p.returncode == 0, (cmd, p.stdout, p.stderr)
    return p.stdout


def functions(flags):
    return [dict(name=f'f{i}', description='lookup', parameters=schema,
                 **({} if flag is absent else {'strict': flag})) for i, flag in enumerate(flags)]


def request(*flags):
    return dict(model='route', max_tokens=100, messages=[dict(role='user', content='hi')],
                tools=[dict(type='function', function=f) for f in functions(flags)])


def responses_read(*flags):
    body = dict(model='route', max_output_tokens=100, input='hi',
                tools=[dict(type='function', **f) for f in functions(flags)])
    return json.loads(command('responses_read', request=body))


def send(module, req, *, error=None, response=None):
    profile = dict(module=module, issuer='test', account='a', model='native', model_family='m',
                   account_bound=True, model_rule='exact', efforts={}, foreign_reasoning='drop',
                   hide_provider=False, context_limit=100000)
    args = dict(profile=profile, request=req)
    if response is not None:
        args['response'] = response
    out = command('reply' if response is not None else 'chat', **args)
    head, body = out.split('\n', 1)
    result = json.loads(body)
    if error is not None:
        assert head == '400' and result['error']['type'] == error, (module, out)
        return result['error']
    assert (head == '200' if response is not None else head.startswith('/')), (module, out)
    return result


# Flat Responses tools must survive both reads, not just responses_read.
flags = (True, False, absent)
via = responses_read(*flags)['chat']
assert via == request(*flags), via
for req in [request(*flags), via]:
    for mod in (chat, 'chat/reasoning_content/always', 'mistral'):
        payload = send(mod, req)
        assert payload['tools'] == req['tools'], (mod, payload)
    for mod in ('responses/openai', 'responses/azure', 'responses/xai'):
        payload = send(mod, req)
        assert payload['tools'] == [dict(type='function', **f) for f in functions((True, False, False))]
    for mod in ('anthropic/anthropic', 'bedrock_converse'):
        payload = send(mod, req)
        defs = (payload['tools'] if mod.startswith('anthropic/') else
                [t['toolSpec'] for t in payload['toolConfig']['tools']])
        assert [d.get('strict', absent) for d in defs] == list(flags), (mod, payload)
        for d in defs:
            assert (d['input_schema'] if 'input_schema' in d else d['inputSchema']['json']) == schema
assert send(chat, dict(via, stream=True))['tools'] == via['tools']
print('PASS Chat and Responses, mixed true/false/absent tools and unchanged schemas')

for bad in [None, 0, 1, 'true', [], {}]:
    err = send(chat, request(False, bad), error='invalid_request')
    assert err['param'] == 'tools[1].function.strict', err
    refusal = responses_read(False, bad)['error']
    err = refusal['body']['error']
    assert refusal['status'] == 400 and err['type'] == 'invalid_request', refusal
    assert err['param'] == 'tools[1].strict', err
print('PASS non-boolean flags refused at the client field')

for flag in flags:
    req = request(flag, flag)
    assert send('cohere', req).get('strict_tools', absent) is flag
    expected = 'VALIDATED' if flag is True else 'AUTO'
    for mod in ('gemini/ai_studio', 'gemini/vertex'):
        config = send(mod, req)['toolConfig']['functionCallingConfig']
        assert config['mode'] == expected, config
    config = send('gemini_interactions', req)['generation_config']
    assert config['tool_choice'] == expected.lower(), config
for mod in ('gemini/ai_studio', 'gemini_interactions', 'cohere', 'ollama'):
    send(mod, request(False, absent))
    for first in (False, absent):
        err = send(mod, request(first, True), error='unsupported_feature')
        assert err['param'] == 'tools[1].function.strict' and err['provant']['rule'] == 'unsupported_for_target'
assert send('ollama', request(True), error='unsupported_feature')['param'] == 'tools[0].function.strict'
assert send('ollama', request(False)) == send('ollama', request(absent))
forced = send('gemini/ai_studio', dict(request(True), tool_choice='required'))
assert forced['toolConfig']['functionCallingConfig']['mode'] == 'ANY'
print('PASS request-wide modes, no partial enforcement, unsupported targets')

# Changing only strictness changes the seal, even between absent and explicit false.
mod = 'chat/reasoning_details/always'
details = [dict(type='reasoning.text', text='private')]
msg = dict(role='assistant', content='public', reasoning_details=details)
response = dict(choices=[dict(message=msg, finish_reason='stop')],
                usage=dict(prompt_tokens=5, completion_tokens=2))
hashes = set()
for original in flags:
    answer = send(mod, request(original), response=response)['choices'][0]['message']
    hashes.add(answer['provant']['parts'][0]['seal']['prefix_hash'])
    for now in flags:
        req = request(now)
        req['messages'].extend([answer, dict(role='user', content='next')])
        history = send(mod, req)['messages']
        assert history[1]['content'] == 'public'
        assert history[1].get('reasoning_details') == (details if now is original else None), history
assert len(hashes) == 3
print('PASS a change in function strictness invalidates old reasoning seals')
