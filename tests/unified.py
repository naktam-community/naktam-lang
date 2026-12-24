"""Opt-in realization and interchange gate for the checked Build catalog."""
import json
import os
import sys
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / 'target/debug/naktam'
PROJECT = ROOT / 'pkgs/main.nk'
sys.path.insert(0, str(PROJECT.parent))
sys.dont_write_bytecode = True
import bench


def check_substitutions(call, standard, forward):
    def register(entry):
        return json.loads(call(CLI, 'add', PROJECT.with_name(entry + '.nk'),
                               '--manifest', entry + '.lock'))

    local, shared, variants = map(register, ('local', 'shared', 'variants'))
    changed = {'zlib', 'libpng', 'libdeflate'}
    assert shared.keys() == standard.keys()
    assert {k for k in shared if shared[k] != standard[k]} == changed
    assert local == {**standard, 'libpng': shared['libpng'], 'zlib-custom': shared['zlib']}
    assert variants == {'zlib': standard['zlib'], 'libpng': standard['libpng'],
                        'zlib-custom': shared['zlib'], 'libpng-custom': shared['libpng']}
    assert json.loads(call(CLI, 'add', forward, '--inputs', 'variants.lock')) == variants

    # Follow both pairs by identity: names and version strings are identical.
    drvs = [catalog[k] for catalog in (standard, shared) for k in sorted(changed)]
    records = json.loads(call('nix', 'derivation', 'show', *drvs))['derivations']
    built = json.loads(call(*bench.BUILD, '--json', *(d + '^out' for d in drvs)))
    outputs = {item['drvPath']: item['outputs']['out'] for item in built}
    info = json.loads(call('nix', 'path-info', '--json', '--json-format', '1', *outputs.values()))
    providers = {Path(c['zlib']).name for c in (standard, shared)}
    roots = {outputs[c['zlib']] for c in (standard, shared)}
    for catalog in (standard, shared):
        z = catalog['zlib']
        for name in ('libpng', 'libdeflate'):
            drv = catalog[name]
            deps = records[Path(drv).name]['inputs']['drvs']
            assert providers.intersection(deps) == {Path(z).name}
            assert deps[Path(z).name]['outputs'] == ['out']
            # libdeflate tests against the archive but doesn't ship a reference.
            refs = roots.intersection(info[outputs[drv]]['references'])
            assert refs == ({outputs[z]} if name == 'libpng' else set())
    print('catalog substitutions: local, shared and simultaneous variants passed')


def verify(work):
    def call(*args):
        return subprocess.check_output(args, cwd=work, text=True).strip()

    # No unrelated branch should reach code generation or the store. The
    # provider environment, both seed tools and tree each need one image.
    cache = work / 'selected-cache'
    selected = json.loads(subprocess.check_output([CLI, 'add', PROJECT, '--output', 'tree'],
        env=dict(os.environ, XDG_CACHE_HOME=str(cache), NAKTAM_IMAGE_CACHE='1'), cwd=work))
    assert len(list((cache / 'naktam/images').iterdir())) == 4
    exports = json.loads(call(CLI, 'add', PROJECT, '--manifest', 'software.lock'))
    assert exports['default'] == exports['hello']
    assert selected == {'tree': exports['tree']}
    # Selecting a named job before collection must preserve the same producer.
    standalone = json.loads(call(CLI, 'add', PROJECT.with_name('tree.nk')))
    assert standalone == {'default': exports['tree']}
    direct = {k: v for k, v in exports.items() if k != 'default'}
    assert len(direct) == 15
    pins = dict(line.split('=drv:') for line in (PROJECT.parent / 'naktam.lock').read_text().splitlines()[1:])
    bench.compare_sources(direct, None, pins)
    forward = work / 'forward.nk'
    forward.write_text('main : Objects -> Build Objects\nmain = pure\n')
    assert json.loads(call(CLI, 'add', forward, '--inputs', 'software.lock')) == exports

    def realize(name):
        return Path(call(CLI, 'build', forward, '--inputs', 'software.lock', '--output', name))

    tree = realize('tree')
    assert 'tree' in call(tree / 'bin/tree', '--version').lower()
    assert (tree / 'share/man/man1/tree.1.gz').is_file()
    products = json.loads(call(*bench.BUILD, '--json', *(drv + '^out' for drv in direct.values())))
    z, png, deflate = map(realize, ('zlib', 'libpng', 'libdeflate'))
    ogg, vorbis = map(realize, ('libogg', 'libvorbis'))
    for path, files in [
        (z, ['include/zlib.h', 'include/zconf.h', 'lib/libz.a', 'lib/libz.so']),
        (png, ['include/png.h', 'include/pnglibconf.h', 'lib/libpng.so', 'bin/pngfix']),
        (deflate, ['lib/libdeflate.a', 'lib/libdeflate.so', 'bin/libdeflate-gunzip']),
        (ogg, ['include/ogg/ogg.h', 'lib/libogg.so']),
        (vorbis, ['include/vorbis/codec.h', 'lib/libvorbis.so', 'lib/libvorbisenc.so', 'lib/libvorbisfile.so']),
    ]:
        for file in files:
            assert (path / file).is_file(), path / file
    for path, dep in [(png, z), (vorbis, ogg)]:
        assert (path / 'nix-support/propagated-build-inputs').read_text().split() == [str(dep)]
    check_substitutions(call, exports, forward)
    bench.smoke(CLI, direct, products, None)
    xx = realize('xxhash')
    for file in ['include/xxh3.h', 'include/xxhash.h', 'lib/libxxhash.so', 'share/man/man1/xxhsum.1.gz']:
        assert (xx / file).is_file(), file
    print('unified catalog: 15 installed products, bootstrap, interfaces and manifest passed')


with TemporaryDirectory() as tmp:
    verify(Path(tmp))
