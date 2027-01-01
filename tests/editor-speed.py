#!/usr/bin/env python3
"""Compare two Naktam language servers on full-text edits to one open document."""
import argparse
import asyncio
import hashlib
import json
from pathlib import Path
import statistics
import time


def peak_kib(pid):
    # Sample the server, not the driver or the preceding trial. Linux only.
    status = Path(f'/proc/{pid}/status')
    if status.exists():
        for line in status.read_text().splitlines():
            if line.startswith('VmHWM:'):
                return int(line.split()[1])
    return None


async def trial(exe, uri, texts, libraries):
    proc = await asyncio.create_subprocess_exec(
        exe, stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE)

    async def send(method, params, **extra):
        data = json.dumps(dict(jsonrpc='2.0', method=method, params=params, **extra)).encode()
        proc.stdin.write(f'Content-Length: {len(data)}\r\n\r\n'.encode() + data)
        await proc.stdin.drain()

    async def read():
        header = await proc.stdout.readuntil(b'\r\n\r\n')
        fields = dict(line.split(b':', 1) for line in header.strip().split(b'\r\n'))
        return json.loads(await proc.stdout.readexactly(int(fields[b'Content-Length'])))

    elapsed, diagnostics = [], []
    try:
        options = {'libraries': libraries}
        await send('initialize', {'capabilities': {}, 'initializationOptions': options}, id=1)
        response = await read()
        if response.get('id') != 1 or 'result' not in response:
            raise RuntimeError('Initialization failed')
        await send('initialized', {})
        for version, text in enumerate(texts, 1):
            doc = dict(uri=uri, version=version)
            start = time.monotonic_ns()
            if version == 1:
                opened = dict(doc, languageId='naktam', text=text)
                await send('textDocument/didOpen', {'textDocument': opened})
            else:
                change = {'textDocument': doc, 'contentChanges': [{'text': text}]}
                await send('textDocument/didChange', change)
            message = await read()
            elapsed.append((time.monotonic_ns() - start) // 1000)
            params = message.get('params', {})
            if (message.get('method') != 'textDocument/publishDiagnostics'
                    or params.get('uri') != uri or params.get('version') != version):
                raise RuntimeError(f'Unexpected response for version {version}: {message}')
            diagnostics.append(params['diagnostics'])
        peak = peak_kib(proc.pid)
        await send('shutdown', None, id=2)
        response = await read()
        if response.get('id') != 2 or 'error' in response:
            raise RuntimeError('Shutdown failed')
        await send('exit', None)
        proc.stdin.close()
        if await proc.wait():
            raise RuntimeError(f'Language server exited with {proc.returncode}')
        return dict(elapsed_us=elapsed, peak_kib=peak), diagnostics
    finally:
        if proc.returncode is None:
            proc.kill()
            await proc.communicate()


async def compare(args):
    exes = {'before': args.before.resolve(strict=True), 'after': args.after.resolve(strict=True)}
    libs = dict(spec.split('=', 1) for spec in args.library)
    texts = [p.read_bytes().decode('utf-8') for p in [args.source, *args.edit]]
    report = dict(source=args.source.name,
                  sha256=[hashlib.sha256(t.encode()).hexdigest() for t in texts],
                  executables={k: hashlib.sha256(p.read_bytes()).hexdigest() for k, p in exes.items()},
                  trials={k: [] for k in exes})
    expected = None
    for i in range(args.runs):
        for label in (exes if i % 2 == 0 else reversed(exes)):
            sample, diagnostics = await asyncio.wait_for(
                trial(exes[label], args.source.resolve().as_uri(), texts, libs), timeout=180)
            if expected is None:
                expected = diagnostics
                report['diagnostics'] = [len(ds) for ds in diagnostics]
                if {v for v, ds in enumerate(diagnostics, 1) if ds} != set(args.invalid):
                    raise RuntimeError(f'Unexpected diagnostics by version: {report["diagnostics"]}')
            elif diagnostics != expected:
                raise RuntimeError(f'Diagnostics changed in {label} trial {i + 1}')
            report['trials'][label].append(sample)
    for label, samples in report['trials'].items():
        columns = zip(*(s['elapsed_us'] for s in samples), strict=True)
        medians = [statistics.median(col) / 1000 for col in columns]
        print(label, 'median ms:', ', '.join(f'{v:.1f}' for v in medians))
    args.output.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--before', required=True, type=Path)
    parser.add_argument('--after', required=True, type=Path)
    parser.add_argument('--source', required=True, type=Path, help='document opened as version 1')
    parser.add_argument('--edit', action='append', type=Path, default=[],
                        help='replacement text file, repeatable')
    parser.add_argument('--invalid', action='append', type=int, default=[],
                        help='version expecting diagnostics, repeatable')
    parser.add_argument('--library', action='append', default=[], help='NAME=DIR, repeatable')
    parser.add_argument('--runs', type=int, default=4)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('--runs must be positive')
    asyncio.run(compare(args))
