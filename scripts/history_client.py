"""Short, offline conversation replay through the built gateway and a real SDK.

The provider always replies from the same three synthetic frames. Only public
SDK fields travel back. Compare each next upstream request, not the SDK's
local copy of its last answer. A downstream integration can supply its own
client by calling exercise(binary, callback).
"""

import contextlib
import http.server
import json
import os
import pathlib
import secrets
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parents[1]
THOUGHTS = ['check α\nsecond line 🔎', 'only thought\n\nnext', 'final step']
SCHEMA = {'type': 'object', 'properties': {'code': {'type': 'string'}},
          'required': ['code'], 'additionalProperties': False}
TOOL = {'type': 'function', 'function': {'name': 'lookup', 'description': 'Look up a code',
                                         'strict': True, 'parameters': SCHEMA}}
CALL = {'id': 'lookup_1', 'type': 'function', 'function': {'name': 'lookup', 'arguments': '{"code":"a"}'}}
RESULT = '42'


class Recorded(http.server.BaseHTTPRequestHandler):
    def log_message(self, *_):
        pass

    def do_POST(self):
        req = json.loads(self.rfile.read(int(self.headers['content-length'])))
        seq = len(self.server.requests)
        self.server.requests.append(req)
        if seq >= len(THOUGHTS) or not self.path.endswith('/chat/completions'):
            self.send_error(400)
            return
        events = []

        def delta(part, end=None):
            events.append({'choices': [{'index': 0, 'delta': part, 'finish_reason': end}]})

        delta({'role': 'assistant'})
        for chunk in [THOUGHTS[seq][:3], THOUGHTS[seq][3:]]:
            delta({'reasoning_content': chunk})
        if seq == 0:
            delta({'tool_calls': [{**CALL, 'index': 0, 'function': {'name': 'lookup', 'arguments': '{"code":'}}]})
            delta({'tool_calls': [{'index': 0, 'function': {'arguments': '"a"}'}}]})
        elif seq == 2:
            delta({'content': RESULT})
        delta({}, 'tool_calls' if seq == 0 else 'stop')
        events.append({'choices': [], 'usage': {'prompt_tokens': 100 + seq, 'completion_tokens': 5,
                                                'total_tokens': 105 + seq,
                                                'prompt_tokens_details': {'cached_tokens': 10}}})
        meta = {'id': f'chunk-{seq}', 'object': 'chat.completion.chunk', 'created': 1, 'model': 'local'}
        data = ''.join('data: ' + json.dumps({**meta, **e}, ensure_ascii=False) + '\n\n' for e in events)
        raw = (data + 'data: [DONE]\n\n').encode()
        self.send_response(200)
        self.send_header('Content-Type', 'text/event-stream')
        self.send_header('Content-Length', str(len(raw)))
        self.end_headers()
        self.wfile.write(raw)


@contextlib.contextmanager
def gateway(binary, root, upstream, requests, configure=None):
    cfg = json.loads((ROOT / 'provant.mock.json').read_text())
    cfg.pop('webhooks', None)
    c = cfg['config']
    c['providers']['fixture'] = {'module': 'chat/reasoning_content/always', 'url': upstream, 'key': 'mock'}
    c['deployments'].append({'provider': 'fixture', 'name': 'local', 'model': 'big', 'issuer': 'fixture',
                             'foreign_reasoning': 'as_reasoning'})
    c['routes']['turns'] = {'strategy': {'deployment': 'fixture/local'}}
    for key in c['keys'].values():
        key['routes'].append('turns')
    for plan in cfg['billing']['plans'].values():
        for limit in plan.get('limits') or []:
            limit['amount'] = 10 ** 9
    if configure:
        configure(cfg, root, upstream)
    path = root / 'config.json'
    path.write_text(json.dumps(cfg))
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        addr = f'127.0.0.1:{sock.getsockname()[1]}'
    app = 'sk-app-' + secrets.token_hex(24)
    env = dict(PATH=os.defpath, HOME=str(root), PROVANT_LISTEN=addr, PROVANT_DB='sqlite:' + str(root / 'accounts.db'),
               PROVANT_CORE=os.environ.get('PROVANT_CORE', 'lib'), PROVANT_CORE_BIN=str(ROOT / 'core/app'),
               PROVANT_APP_KEY=app, PROVANT_STATE_SECRET=secrets.token_hex(32),
               PROVANT_WEBHOOK_SECRET=secrets.token_hex(32), PROVANT_ADMIN_TOKEN=secrets.token_hex(24))
    base = 'http://' + addr
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    with subprocess.Popen([str(binary), str(path)], cwd=root, env=env, stdout=subprocess.DEVNULL) as p:
        try:
            for _ in range(150):
                if p.poll() is not None:
                    raise RuntimeError('gateway exited before readiness')
                try:
                    with opener.open(base + '/readyz', timeout=.25):
                        break
                except OSError:
                    time.sleep(.05)
            else:
                raise RuntimeError('gateway startup timeout')
            yield base, app
        finally:
            p.terminate()
            try:
                p.wait(timeout=10)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()


def sdk(base, app):
    import openai
    messages = [{'role': 'system', 'content': 'One.'}, {'role': 'system', 'content': 'Two.'},
                {'role': 'user', 'content': 'Look up a'}]
    with openai.OpenAI(api_key=app, base_url=base + '/v1', max_retries=0, timeout=15) as client:
        for i, expected in enumerate(THOUGHTS):
            text, thought, args = '', '', ''
            call_id = name = None
            with client.chat.completions.create(model='turns', messages=messages, tools=[TOOL], stream=True,
                                                stream_options={'include_usage': True}) as chunks:
                for chunk in chunks:
                    if not chunk.choices:
                        continue
                    delta = chunk.choices[0].delta
                    text += delta.content or ''
                    # Intentionally keep only the alias used by clients that omit the original block.
                    thought += getattr(delta, 'reasoning', None) or ''
                    for part in delta.tool_calls or []:
                        call_id = part.id or call_id
                        if part.function:
                            args += part.function.arguments or ''
                            name = part.function.name or name
            assert thought == expected and text == (RESULT if i == 2 else '')
            m = {'role': 'assistant', 'content': text or None, 'reasoning': thought}
            messages.append(m)
            if i == 0:
                assert call_id == CALL['id'] and name == 'lookup' and json.loads(args) == {'code': 'a'}
                m['tool_calls'] = [{'id': call_id, 'type': 'function', 'function': {'name': name, 'arguments': args}}]
                messages.append({'role': 'tool', 'tool_call_id': call_id, 'content': RESULT})
            elif i == 1:
                messages.append({'role': 'user', 'content': 'Continue'})


def exercise(binary, callback=sdk, *, configure=None):
    with tempfile.TemporaryDirectory() as tmp, http.server.ThreadingHTTPServer(('127.0.0.1', 0), Recorded) as server:
        server.requests = []
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        root = pathlib.Path(tmp)
        try:
            with gateway(binary.resolve(), root, f'http://127.0.0.1:{server.server_port}/v1', server.requests, configure) as args:
                callback(*args)
        finally:
            server.shutdown()
            thread.join(5)
        assert len(server.requests) == 3
        for i, req in enumerate(server.requests):
            messages = req['messages']
            assert req['tools'][0]['function']['strict'] is True
            assert req['tools'][0]['function']['parameters'] == SCHEMA
            assistants = [m for m in messages if m['role'] == 'assistant']
            assert [m.get('reasoning_content') for m in assistants] == THOUGHTS[:i], f'reasoning not returned on turn {i + 1}'
            assert all(not m.get('content') for m in assistants)
            if i:
                result, = [m for m in messages if m['role'] == 'tool']
                call, = assistants[0]['tool_calls']
                assert call['id'] == result['tool_call_id'] == CALL['id']
                assert json.loads(call['function']['arguments']) == {'code': 'a'} and result['content'] == RESULT
        with contextlib.closing(sqlite3.connect(root / 'accounts.db')) as db:
            rows = db.execute('select input_tokens+cache_read+cache_write, cache_read, output_tokens from ledger order by seq').fetchall()
        assert rows == [(100 + i, 10, 5) for i in range(3)], rows
        print('PASS: three turns, thinking-only reply, tool call and result, strict schema, usage')


if __name__ == '__main__':
    exercise(pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / 'dist/provant')
