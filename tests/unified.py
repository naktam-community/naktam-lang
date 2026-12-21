"""Opt-in realization and interchange gate for the checked Build catalog."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / 'target/debug/naktam'
PROJECT = ROOT / 'pkgs/unified.nk'


def verify(work):
    def call(*args):
        return subprocess.check_output(args, cwd=work, text=True).strip()

    exports = json.loads(call(CLI, 'add', PROJECT, '--manifest', 'software.lock'))
    assert exports['default'] == exports['tree']
    forward = work / 'forward.nk'
    forward.write_text('main : Objects -> Build Objects\nmain = pure\n')
    assert json.loads(call(CLI, 'add', forward, '--inputs', 'software.lock')) == exports

    def realize(name):
        return Path(call(CLI, 'build', forward, '--inputs', 'software.lock', '--output', name))

    tree = realize('tree')
    assert 'tree' in call(tree / 'bin/tree', '--version').lower()
    assert (tree / 'share/man/man1/tree.1.gz').is_file()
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
    print('unified catalog: six installed products and dependency interfaces passed')


with TemporaryDirectory() as tmp:
    verify(Path(tmp))
