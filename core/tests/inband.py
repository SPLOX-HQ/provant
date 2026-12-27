"""Provider errors in an open stream, before and after the first content.
Run with python3 core/tests/inband.py [path to app]. No network or credentials.
"""
import base64
import json
from pathlib import Path
from subprocess import run
from sys import argv

app = argv[1] if len(argv) > 1 else str(Path(__file__).resolve().parents[1] / 'app')
profile = dict(module='chat/none/never', issuer='test', account='local', model='test',
               model_family='test', account_bound=True, model_rule='exact', efforts={'none': ''},
               foreign_reasoning='drop', hide_provider=False, context_limit=32000, max_output=256)
request = dict(model='client', stream=True, messages=[dict(role='user', content='hello')])
start = dict(profile=profile, request=request)


def invoke(cmd, *lines):
    p = run([app, cmd], input=''.join(json.dumps(line) + '\n' for line in lines), text=True,
            capture_output=True, timeout=15)
    assert p.returncode == 0, (cmd, p.stderr)
    return p.stdout


def feed(text):
    return dict(bytes=base64.b64encode(text.encode()).decode())


def session(*steps, first=start):
    out = invoke('stream', first, *steps, dict(report=True))
    return [json.loads(line) for line in out.splitlines() if line != '.']


def early(*steps, first=start):
    event, done, fb, report = session(*steps, first=first)
    assert report['stream_report']['phase'] == 'failed' and report['stream_report']['forwarded'] == 0
    assert done == 'data: [DONE]\n\n'
    assert json.loads(event.removeprefix('data: ')) == fb['fallback']
    return fb['fallback']['error']


def sse(code, extra=''):
    # OpenRouter's processing comment and error chunk. Split the number across two reads.
    raw = (': OPENROUTER PROCESSING\r\n\r\ndata: {"id":"gen-test","object":"chat.completion.chunk",'
           '"error":{"message":"Provider returned error","code":' + code + extra + ','
           '"metadata":{"provider_name":"test","raw":"upstream detail"}},'
           '"choices":[{"index":0,"delta":{},"finish_reason":"error"}]}\r\n\r\ndata: [DONE]\r\n\r\n')
    i = raw.index('"code":') + len('"code":') + 1
    return feed(raw[:i]), feed(raw[i:])


for status, cls, retry in [(429, 'rate_limited', True), (504, 'timeout', True),
                           (400, 'invalid_request', False), (402, 'quota_exceeded', False),
                           (408, 'timeout', True), (413, 'request_too_large', False),
                           (503, 'overloaded', True), (529, 'overloaded', True)]:
    error = early(*sse(str(status)))
    body = dict(error=dict(message='Provider returned error', code=status))
    assert error == early(dict(error=dict(status=status, body=body))), error
    assert error['type'] == cls and error['code'] is None, error
    assert error['provant'] == dict(origin='provider', status=status, type=None, retryable=retry), error
    # The same embedded error in a whole response has the normal HTTP status, not a raw code.
    line, reply = invoke('reply', dict(start, response=body)).split('\n', 1)
    assert int(line) == (429 if status == 402 else status) and json.loads(reply)['error'] == error

for code in ['429.0', '4.29e2', '42900e-2']:
    assert early(*sse(code))['type'] == 'rate_limited'
for code in ['-429', '429.0000000000000001', '429e-1', '0', '200', '302', '499', '600',
             '18446744073709552045', '1e100000000', '1e-100000000', 'null', 'true', '[]', '{}', '"429"']:
    error = early(*sse(code))
    assert error['type'] == 'server_error' and error['provant']['status'] == 0, (code, error)

# Malformed number tokens must not turn into a rate limit through the lenient event reader.
for code in ['0429', '429.', '429e+', '+429', '429junk']:
    error = early(*sse(code))
    assert error['type'] == 'server_error' and error['provant']['origin'] == 'gateway', (code, error)

# The delimiter may close a multi-line event, not just a single data line.
multiline = early(feed('data: {"error":\ndata: {"code":429,"message":"Slow down"}}\n\n'))
assert multiline['type'] == 'rate_limited'

# An actual HTTP status is never overridden. Named types and string codes still win.
assert early(dict(error=dict(status=403, body=dict(error=dict(code=429)))))['type'] == 'permission'
assert early(*sse('429', ',"type":"invalid_request_error"'))['type'] == 'invalid_request'
assert early(*sse('"insufficient_quota"', ',"type":"server_error"'))['type'] == 'quota_exceeded'
assert early(*sse('504', ',"type":"unfamiliar"'))['type'] == 'timeout'
assert early(*sse('429', ',"type":"server_error"'))['type'] == 'server_error'
assert early(feed('data: {"code":429,"error":{"message":"No status here"}}\n\n'))['type'] == 'server_error'
hidden = early(*sse('429'), first=dict(start, profile=dict(profile, hide_provider=True)))
assert hidden['type'] == 'rate_limited' and hidden['message'] == 'Rate limit reached.'

# A partially sent turn must not be replayed, even for an otherwise retryable status.
text = feed('data: {"choices":[{"index":0,"delta":{"content":"Hello"}}]}\n\n')
piece, event, done, report = session(text, *sse('429'))
assert 'Hello' in piece and report['stream_report']['phase'] == 'interrupted'
assert json.loads(event.removeprefix('data: '))['error']['type'] == 'stream_interrupted'
print('In-band errors: HTTP parity, numeric validation, typed errors, fallback and interruption passed.')
