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
    # A build dependency in the graph is not necessarily a runtime dependency.
    info = json.loads(call('nix', 'path-info', '--json', '--json-format', '1', deflate))[str(deflate)]
    assert str(z) not in info['references']
    bench.smoke(CLI, direct, products, None)
    xx = realize('xxhash')
    for file in ['include/xxh3.h', 'include/xxhash.h', 'lib/libxxhash.so', 'share/man/man1/xxhsum.1.gz']:
        assert (xx / file).is_file(), file
    print('unified catalog: 15 installed products, bootstrap, interfaces and manifest passed')


with TemporaryDirectory() as tmp:
    verify(Path(tmp))
