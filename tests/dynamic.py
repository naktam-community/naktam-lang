"""Native dynamic-derivation backend tests. --rpc requires Nix >= 2.36."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


parser = argparse.ArgumentParser(description=__doc__)
mode = parser.add_mutually_exclusive_group()
mode.add_argument('--rpc', action='store_true')
mode.add_argument('--single', action='store_true', help='only one generated level')
parser.add_argument('--system', action='store_true', help='use configured daemon and features, not a private store')
options = parser.parse_args()


def nix(*args, spec=None, store=None):
    command = ['nix']
    if not options.system:
        command.extend(['--extra-experimental-features', 'nix-command ca-derivations dynamic-derivations'])
        if options.rpc:
            command.extend(['--extra-system-features', 'builder-rpc-v0'])
    command.extend(args)
    if store:
        command.extend(['--store', store])
    return subprocess.check_output(command, input=json.dumps(spec) if spec else None, text=True).strip()


def test(tmp, store):
    binary = tmp / 'generator'
    subprocess.run(['rustc', '--edition=2024', '-O', Path(__file__).with_suffix('.rs'), '-o', binary], check=True)
    libs = subprocess.check_output(['ldd', binary], text=True)
    inputs = set(re.findall('/nix/store/[^/ ]+', libs))
    if options.rpc:
        client = Path(os.getenv('NAKTAM_RPC_CLIENT') or Path(shutil.which('nix')).resolve())
        inputs.add(str(client.parent.parent))
    if store:
        nix('copy', '--to', store, *sorted(inputs))
    builder = nix('store', 'add', str(binary), store=store)
    inputs.add(builder)
    for modules in (['A\nB\nC', 'A\nC'] if options.rpc else [None]):
        name = 'aggregate.drv' if modules else ('leaf.drv' if options.single else 'nested.drv.drv')
        action = 'rpc' if modules else ('nested' if options.single else 'generate')
        sources = sorted(inputs)
        env = dict(name=name, system='x86_64-linux', builder=builder,
                   sources=','.join(map(json.dumps, sources)))
        if modules:
            config = tmp / 'modules'
            config.write_text(modules)
            path = nix('store', 'add', str(config), store=store)
            sources.append(path)
            env.update(requiredSystemFeatures='builder-rpc-v0', client=str(client), modules=path)
        else:
            env['out'] = '/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9'
        spec = dict(version=4, name=name, system=env['system'], builder=builder,
                    args=[action], env=env,
                    outputs={'out': {'method': 'text', 'hashAlgo': 'sha256'}},
                    inputs={'drvs': {}, 'srcs': [Path(p).name for p in sources]})
        parent = nix('derivation', 'add', spec=spec, store=store)
        target = parent + ('^out^out' if modules else ('^out^dev,out' if options.single else '^out^out^dev,out'))
        paths = nix('build', '-L', '--no-link', '--print-out-paths', target, store=store)
        actual = {Path(store + p).read_text() for p in paths.splitlines()}
        expected = {''.join(modules.splitlines())} if modules else {'header', 'object'}
        assert actual == expected, (actual, expected)
        print(target, actual, flush=True)


version = nix('--version')
print(version, flush=True)
if options.rpc:
    match = re.search(r'(\d+)\.(\d+)', version)
    if not match or tuple(map(int, match.groups())) < (2, 36):
        parser.error('builder-rpc-v0 requires a Nix 2.36+ client and compatible store')
with TemporaryDirectory() as tmp:
    test(Path(tmp), '' if options.system else tmp + '/store')
