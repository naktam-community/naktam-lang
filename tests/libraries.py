"""Opt-in store test: substitute split, direct and native zlib into the same libpng plan."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
cli = root / 'target/debug/naktam'
catalog = root / 'pkgs'
# External provider assertion for the pinned example, not inferred from the filename.
zlib = '/nix/store/4hdxddf52ip3mzb49bn8isqysda26vy3-zlib-1.4.drv'


def run(*args):
    return subprocess.check_output(args, cwd=work, text=True).strip()


def realize(drv):
    path = Path(run('nix', 'build', '--no-link', '--print-out-paths', drv + '^out'))
    assert (path / 'lib/libpng.so').is_file()
    assert (path / 'include/png.h').is_file()


with TemporaryDirectory() as work:
    pins = (catalog / 'naktam.lock').read_text().splitlines()[1:]
    split = json.loads(run(cli, 'add', catalog / 'png-split.nk', *pins, f'zlib={zlib}'))['default']
    record = json.loads(run('nix', 'derivation', 'show', split))['derivations'][Path(split).name]
    assert record['inputs']['drvs'][Path(zlib).name]['outputs'] == ['dev', 'out']
    realize(split)

    dev, lib = [Path(run('nix', 'build', '--no-link', '--print-out-paths', f'{zlib}^{name}'))
                for name in ('dev', 'out')]
    assert all((dev / 'include' / name).is_file() for name in ('zlib.h', 'zconf.h'))
    assert (lib / 'lib/libz.so').is_file()
    stores = json.loads(run(cli, 'add', catalog / 'png-stores.nk', *pins,
                            f'headers=store:{dev}', f'library=store:{lib}'))['default']
    record = json.loads(run('nix', 'derivation', 'show', stores))['derivations'][Path(stores).name]
    assert set(record['inputs']['srcs']) == {dev.name, lib.name, Path(record['builder']).name}
    assert Path(zlib).name not in record['inputs']['drvs']
    realize(stores)

    # Interchange the native library through a manifest, not the original recipe.
    run(cli, 'add', catalog / 'zlib.nk', '--manifest', 'native.lock')
    Path(work, 'forward.nk').write_text('!{ Object = "Std/Object.nk", z : Object.ProducerRef = "default" } main = pure { headers = output z "out", library = output z "out" }')
    run(cli, 'add', 'forward.nk', '--inputs', 'native.lock', '--manifest', 'roots.lock')
    roots = Path(work, 'roots.lock').read_text().splitlines()[1:]
    native = json.loads(run(cli, 'add', catalog / 'png-stores.nk', *pins, *roots))['default']
    assert native == json.loads(run(cli, 'add', catalog / 'main.nk'))['libpng']
    realize(native)
    print('libpng: split, direct and native zlib passed')
