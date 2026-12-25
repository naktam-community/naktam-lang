"""Register with only Nix on PATH. Inspect and run the resulting PIE in isolation."""
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

CLI = Path(__file__).resolve().parents[1] / 'target/debug/naktam'
NIX = Path(shutil.which('nix')).resolve()


def validate(image):
    assert image.startswith(b'\x7fELF\x02\x01')
    assert struct.unpack_from('<HH', image, 16) == (3, 62)
    table, = struct.unpack_from('<Q', image, 32)
    size, count = struct.unpack_from('<HH', image, 54)
    flags = set()
    for index in range(count):
        kind, perms, off, _, _, length, memory, _ = struct.unpack_from('<II6Q', image, table + index * size)
        assert kind != 3, 'PT_INTERP'
        if kind == 1:
            assert off + length <= len(image) and length <= memory
            assert perms & 3 != 3, 'writable executable load'
            flags.add(perms)
        if kind == 2:
            for pos in range(off, off + length, 16):
                tag, = struct.unpack_from('<Q', image, pos)
                assert tag != 1, 'DT_NEEDED'
    assert {4, 5, 6} <= flags


def test(tmp):
    tools = tmp / 'bin'
    tools.mkdir()
    (tools / 'nix').symlink_to(NIX)
    config = 'allow-import-from-derivation = false\nextra-experimental-features = nix-command'
    artifacts = []
    for project in ['a', 'different project']:
        root = tmp / project
        root.mkdir()
        src = root / 'main.nk'
        src.write_text('''!{ Object = "Std/Object.nk", source : Object.StoreRef = "source", X = "Std/Bytes.nk", B = "Std/Build.nk", L = "Std/List.nk",
    P = "Std/Path.nk", F = "Std/File.nk", T = "Std/Platform.nk", Perm = "Std/Permission.nk" }
main = {
  repeat = n => x => foldNat X.empty (i => acc => X.append x acc) n;
  twice = repeat 2;
  job = X.persist (B.map twice (X.read source));
  env = B.environment Perm.build (T.Linux T.X86_64) "";
  direct = B.workspace env "minimal" P.File (w => F.outputText w P.outputFile "hello");
  bind job (r => bind direct (file => pure (Exports [B.exportRef "default" r, B.exportRef "file" file])))
}
''')
        data = root / 'input'
        data.write_bytes(project.encode())
        source = subprocess.check_output([NIX, 'store', 'add', data], text=True).strip()
        env = dict(os.environ, PATH=str(tools), NIX_CONFIG=config, NAKTAM_IMAGE_CACHE='0',
                   XDG_CACHE_HOME=str(root / 'cache'), TMPDIR=str(root))
        result = json.loads(subprocess.check_output([CLI, 'add', src, f'source=store:{source}'], env=env, cwd=root))
        paths = [result[k].removeprefix('drv:').split('^')[0] for k in ('default', 'file')]
        specs = json.loads(subprocess.check_output([NIX, 'derivation', 'show', *paths]))['derivations']
        images = []
        for path in paths:
            d = specs[Path(path).name]
            builder = Path(d['builder'])
            assert not d['inputs']['drvs'] and 'naktamClient' not in d['env']
            assert set(d['inputs']['srcs']) == {builder.name, *(Path(x).name for x in d['args'] if x == source)}
            image = builder.read_bytes()
            validate(image)
            assert str(root).encode() not in image
            assert b'naktam_eval::' not in image and b'naktam_syntax::' not in image
            images.append(image)
        artifacts.append(images)
        shutil.rmtree(root)
    assert artifacts[0] == artifacts[1]
    for index, (image, expected) in enumerate(zip(artifacts[0], [b'\0\xff' * 2, b'hello'], strict=True)):
        exe = tmp / f'run-{index}'
        exe.write_bytes(image)
        exe.chmod(0o755)
        out = tmp / f'out-{index}'
        data = tmp / 'bytes'
        data.write_bytes(b'\0\xff')
        spec = specs[Path(paths[index]).name]
        args = [str(data) if arg == source else arg.replace('/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9', str(out)) for arg in spec['args']]
        env = {'PATH': '', 'out': str(out)}
        if index:
            env['naktamProduct'] = 'file'
        subprocess.run([exe, *args], cwd=tmp, env=env, check=True)
        assert out.read_bytes() == expected
    print('static PIE: deterministic, compiler-free registration and standalone execution passed')


with TemporaryDirectory() as directory:
    test(Path(directory))
