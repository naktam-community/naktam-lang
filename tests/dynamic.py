"""Opt-in compatibility probe, NOT part of Naktam evaluation or the public ABI.

Ask the installed Nix client/store to build a text-addressed derivation file
and follow its output. Some daemons lack the required experimental features.
"""
import json
from pathlib import Path
import subprocess
import shlex
from tempfile import TemporaryDirectory


def nix(*args, spec=None, store=None):
    command = ['nix', '--extra-experimental-features', 'ca-derivations dynamic-derivations', *args]
    if store:
        command.extend(['--store', store])
    return subprocess.check_output(command, input=json.dumps(spec) if spec else None, text=True).strip()


def add(name, script, output, store=None):
    builder = str(shell / 'bin/bash')
    # Same placeholder for out as Std.Build.destination. A floating
    # output has no static path for `derivation add` to fill in.
    placeholder = '/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9'
    env = dict(name=name, system='x86_64-linux', builder=builder, out=placeholder if output else '')
    return nix('derivation', 'add', store=store, spec=dict(
        version=4, name=name, system=env['system'], builder=builder,
        args=['-ec', script], env=env, outputs={'out': output},
        inputs={'drvs': {}, 'srcs': [shell.name]}))


pins = (Path(__file__).resolve().parents[1] / 'examples/naktam.lock').read_text().splitlines()
drv = next(line.split('=drv:')[1] for line in pins if line.startswith('bash='))
shell = Path(nix('build', '--no-link', '--print-out-paths', drv + '^out'))
# Use a private store: enabling features in the client does not enable
# them in a system daemon. Copy only bash, NOT the child derivation.
child = add('probe', 'echo realized > "$out"', {})
with TemporaryDirectory() as store:
    nix('copy', '--to', store, str(shell))
    script = f'printf %s {shlex.quote(Path(child).read_text())} > "$out"'
    parent = add('probe.drv', script, {'method': 'text', 'hashAlgo': 'sha256'}, store)
    print(nix('--version'), parent, flush=True)
    result = nix('build', '--no-link', '--print-out-paths', parent + '^out^out', store=store)
    assert Path(store + result).read_text() == 'realized\n'
    print('dynamic output realized:', result)
