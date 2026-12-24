"""Opt-in x86_64-linux test: exchange frozen projects, then run the C client."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / 'target/debug/naktam'
PROJECTS = ROOT / 'examples/projects'
PACKAGES = ROOT / 'pkgs'
PINS = PACKAGES / 'naktam.lock'
# The external provider and its dev/out layout are explicit inputs, not discovered.
EXTERNAL = '/nix/store/4hdxddf52ip3mzb49bn8isqysda26vy3-zlib-1.4.drv'


def run(*args):
    return subprocess.check_output(args, cwd=work, text=True).strip()


def add(entry, inputs, manifest, *libraries):
    args = [PROJECTS / entry, '--inputs', inputs, '--library', f'Packages={PACKAGES}']
    for name, folder in libraries:
        args.extend(['--library', f'{name}={PROJECTS / folder}'])
    snapshot = manifest + '.sources'
    run(CLI, 'freeze', *args, '--output', snapshot)
    return json.loads(run(CLI, 'add', *args, f'--frozen={snapshot}', '--manifest', manifest))


def downstream(entry, inputs):
    graphics = add('graphics/' + entry, inputs, 'graphics.lock')
    app = add('application/main.nk', 'graphics.lock', 'app.lock')
    assert graphics.keys() == {'compiler', 'png', 'zHeaders', 'zShared'}
    assert app.keys() == {'default', 'png', 'zHeaders', 'zShared'}
    for field in ('png', 'zHeaders', 'zShared'):
        assert app[field] == graphics[field]
    return app


def realize(drv, output='out'):
    return run('nix', 'build', '--no-link', '--print-out-paths', f'{drv}^{output}')


def verify(app, producer, dev, lib, outputs):
    # Check both consumers: the executable links zlib itself, not just via PNG.
    records = json.loads(run('nix', 'derivation', 'show', app['png'], app['default']))['derivations']
    for key in ('png', 'default'):
        inputs = records[Path(app[key]).name]['inputs']
        if outputs:
            assert inputs['drvs'][Path(producer).name]['outputs'] == outputs
            assert {Path(dev).name, Path(lib).name}.isdisjoint(inputs['srcs'])
        else:
            assert Path(producer).name not in inputs['drvs']
            assert {Path(dev).name, Path(lib).name} <= set(inputs['srcs'])
    png = realize(app['png'])
    exe = realize(app['default'])
    assert run(exe) == 'png and zlib match'
    info = json.loads(run('nix', 'path-info', '--json', '--json-format', '1', exe))
    refs = set(info[exe]['references'])
    assert {png, lib} <= refs
    if dev != lib:
        assert dev not in refs


def external_inputs(**entries):
    path = Path(work, 'external.lock')
    path.write_text(PINS.read_text() + ''.join(f'{k}={v}\n' for k, v in entries.items()))
    return path


with TemporaryDirectory() as work:
    source = add('application/source.nk', PINS, 'source.lock',
                 ('Compression', 'compression'), ('Graphics', 'graphics'))
    native = add('compression/main.nk', PINS, 'producer.lock')['zlib']
    assert source['zHeaders'] == source['zShared'] == f'drv:{native}^out'
    assert downstream('main.nk', 'producer.lock') == source
    add('compression/select.nk', 'producer.lock', 'selected.lock')
    assert downstream('stores.nk', 'selected.lock') == source
    root = realize(native)
    verify(source, native, root, root, ['out'])

    split = downstream('split.nk', external_inputs(zlib=f'drv:{EXTERNAL}'))
    selected = dict(zHeaders=f'drv:{EXTERNAL}^dev', zShared=f'drv:{EXTERNAL}^out')
    assert all(split[key] == value for key, value in selected.items())
    assert downstream('stores.nk', external_inputs(**selected)) == split
    dev, lib = realize(EXTERNAL, 'dev'), realize(EXTERNAL)
    verify(split, EXTERNAL, dev, lib, ['dev', 'out'])

    direct = downstream('stores.nk', external_inputs(zHeaders=f'store:{dev}', zShared=f'store:{lib}'))
    assert direct['zHeaders'] == f'store:{dev}' and direct['zShared'] == f'store:{lib}'
    assert direct['png'] != split['png'] and direct['default'] != split['default']
    verify(direct, EXTERNAL, dev, lib, [])
    print('projects: source, producer, selected, split and direct clients passed')
