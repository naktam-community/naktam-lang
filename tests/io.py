"""Compile and run a Naktam IO program without provisioning a Nix toolchain."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time


def worker(name, *args):
    if name == 'link':
        assert os.environ['WORKER'] == 'parent'
        assert all(Path(f'{x}.done').exists() for x in ('first', 'second', 'third'))
        return
    assert args == ('join', '', 'arg spawn', '$(literal)')
    assert os.environ['WORKER'] == name
    if os.environ['NIX_BUILD_CORES'] == '1':
        with open('order', 'a') as log:
            print(name, file=log)
    elif name == 'third':
        assert Path('first.done').exists() or Path('second.done').exists()
    else:
        # Require real overlap. The outer timeout catches a missing worker.
        Path(f'{name}.ready').touch()
        while not (Path('first.ready').exists() and Path('second.ready').exists()):
            time.sleep(0.01)
        if os.environ['FAIL'] == 'yes':
            if name == 'first':
                sys.exit(17)
            time.sleep(0.1)  # This child must be reaped even on failure.
    Path(f'{name}.done').touch()


def test(cli, root):
    builder = root / 'builder'
    args = json.loads(subprocess.check_output([cli, 'native', 'tests/machine/actions.nk', '--output', builder]))
    image = builder.read_bytes()
    assert image.startswith(b'\x7fELF') and b'$(literal)' not in image and b'@key@' not in image
    for cores, fail in [(2, 'no'), (1, 'no'), (2, 'yes')]:
        work = root / f'{cores}-{fail}'
        work.mkdir()
        out = work / 'output'
        (work / 'worker.py').symlink_to(Path(__file__).resolve())
        (work / 'source').write_text('@key@:@key@')
        env = dict(os.environ, WORKER='parent', NIX_BUILD_CORES=str(cores), FAIL=fail, out=str(out))
        result = subprocess.run([builder, *args], cwd=work, env=env, timeout=10)
        assert result.returncode == (17 if fail == 'yes' else 0)
        assert (work / 'second.done').exists()
        assert (out / 'done').exists() == (fail == 'no')
        assert (out / 'empty').read_bytes() == b''
        assert (out / 'link').readlink() == Path('a b/result')
        assert (out / 'link').read_text() == 'line\nvalue:line\nvalue'
        assert (work / 'source').read_text() == '@key@:@key@'
        if cores == 1:
            assert (work / 'order').read_text().splitlines() == ['first', 'second', 'third']

    # Arity is checked before any work. A failed rewrite must not truncate
    # the source, and neither traversal nor a symlink may escape the root.
    work = root / 'reject'
    work.mkdir()
    (work / 'escape').symlink_to(root)
    (work / 'source').write_text('@key@')
    for bad in [args[:-1], args + ['extra'],
                [*args[:5], '../escaped', *args[6:]],
                [*args[:5], 'escape/escaped', *args[6:]],
                [args[0], 'absent', *args[2:5], args[0], *args[6:]],
                [args[0], '', *args[2:5], args[0], *args[6:]]]:
        result = subprocess.run([builder, *bad], cwd=work, env=dict(os.environ, out=str(work)),
                                stderr=subprocess.PIPE, timeout=5)
        assert result.returncode != 0 and b'naktam-io:' in result.stderr, bad
        assert not (root / 'escaped').exists() and not (work / 'generated').exists()
        assert (work / 'source').read_text() == '@key@'


def check_files(cli, root):
    work = root / 'files'
    docs = work / 'docs'
    docs.mkdir(parents=True)
    payload = bytes(range(256)) * 257 + b'\0xxxxzxx'
    (work / 'input').write_bytes(payload)
    (docs / 'keep me').write_bytes(payload)
    (docs / 'empty').touch()
    (docs / 'discard9a.tmp').touch()
    (docs / 'nested').mkdir()
    (docs / 'escape').symlink_to(work / 'input')
    builder = root / 'copy'
    command = [cli, 'native', 'tests/machine/native-files.nk', '--output', builder]
    args = json.loads(subprocess.check_output(command, env={'PATH': ''}))
    image = builder.read_bytes()
    assert args == json.loads(subprocess.check_output(command, env={'PATH': ''}))
    assert image == builder.read_bytes()
    for cores in ['2', '0', 'invalid']:
        out = work / cores
        if cores == '0':
            # Exercise the same EEXIST path as two simultaneous writers.
            (out / 'docs').mkdir(parents=True)
        subprocess.run([builder, *args], cwd=work, env={'out': str(out), 'NIX_BUILD_CORES': cores},
                       check=True, timeout=10)
        for path in ['first', 'second', 'original', 'bin/tool', 'docs/keep me', 'links/relative']:
            assert (out / path).read_bytes() == payload
        assert (out / 'shorter').read_bytes() == payload.replace(b'xx', b'')
        assert (out / 'third').read_bytes() == b''
        assert (out / 'links/relative').readlink() == Path('../original')
        assert (out / 'bin/tool').samefile(out / 'bin/alias')
        assert (out / 'bin/tool').stat().st_mode & 0o777 == 0o755
        assert not (out / 'original').stat().st_mode & 0o111
        assert sorted(f.name for f in (out / 'docs').iterdir()) == ['empty', 'keep me']

    # An existing non-directory cannot be accepted as a shared destination.
    out = work / 'collision'
    out.mkdir()
    (out / 'docs').write_bytes(b'keep')
    result = subprocess.run([builder, *args], cwd=work, env={'out': str(out)},
                            stderr=subprocess.PIPE, timeout=10)
    assert result.returncode != 0 and b'not a directory' in result.stderr
    assert (out / 'docs').read_bytes() == b'keep'


def check_machine(cli, root):
    program = root / 'machine'
    command = [cli, 'native', 'tests/native-machine.nk', '--output', program]
    args = json.loads(subprocess.check_output(command, env={'PATH': ''}))
    assert args == ['skip', 'use']
    # Eight right rotations move the fourth argument to the last slot.
    assert subprocess.run([program, *args], env={'KEY': 'value'}, timeout=5).returncode == 44


def check_machine_products(cli, root):
    # Literal and library-built rows must reach the very same backend,
    # including through a re-exported, partially applied compiler.
    (root / 'Backend.nk').write_text('{ lower = linuxX86_64 }')
    literal = '''main : { image : NativeImage, args : List Text }
main = { args = [], image = linuxX86_64 0 [
  { name = "main", params = [], body = [
    { name = "", value = 42, op = "const" },
    { op = "return", name = "", value = 0 }
  ] }
] }'''
    product = '''!{ M = "Backend.nk", R = "Std/Record.nk" }
lower = M.lower 0
empty : List Text
empty = []
token = (op : Text) => (n : Nat) =>
  R.insert "name" "" (R.insert "op" op (R.insert "value" n R.empty))
entry = R.insert "body" [token "const" 42, token "return" 0]
  (R.insert "name" "main" (R.insert "params" empty R.empty))
main = { image = lower [entry], args = empty }'''

    def compile_image(name, source):
        path = root / f'{name}.nk'
        path.write_text(source)
        program = root / name
        command = [cli, 'native', path, '--output', program]
        assert json.loads(subprocess.check_output(command, env={'PATH': '', 'NAKTAM_IMAGE_CACHE': '0'})) == []
        assert subprocess.run([program], env={}, timeout=5).returncode == 42
        return program.read_bytes()

    assert compile_image('literal', literal) == compile_image('product', product)


def check_standalone(cli, root):
    program = root / 'standalone'
    command = [cli, 'native', 'examples/native.nk', '--output', program]
    assert json.loads(subprocess.check_output(command, env={'PATH': ''})) == []
    assert subprocess.check_output([program], env={}) == b'Hello, Naktam!\n'
    # Only the selected product can be extracted, never a builder image.
    graph = json.loads(subprocess.check_output([cli, 'graph', 'examples/native.nk'], env={'PATH': ''}))
    assert graph['outputs'] == {'default': {'Node': 0}}
    assert graph['nodes'][0]['published'] == {'args': []}
    selected = root / 'selected.nk'
    args_bin = root / 'args'
    for entry in ['ExportStore "default" (refStore exe)', 'ExportRef "default" exe']:
        selected.write_text('''!{ M = "Std/Machine.nk" }
main = bind (M.publish "args" (M.compile [] ["two words"] [M.ret (M.byte M.arg)])) (exe =>
  pure (Exports [ENTRY]))
'''.replace('ENTRY', entry))
        args = json.loads(subprocess.check_output([cli, 'native', selected, '--output', args_bin], env={'PATH': ''}))
        assert args == ['two words']
        assert subprocess.run([args_bin, *args], env={}).returncode == ord('t')
    # Failed compilation must not overwrite an existing program.
    bad = root / 'bad.nk'
    for source, error in [
        ('main = True', b'expected'),
        ('main = pure (Exports [])', b'`default`'),
        ('main = bind (store (pure "text")) (r => pure (Exports [ExportStore "default" (refStore r)]))', b'M.publish'),
        ('!{ Object = "Std/Object.nk", other : Object.ProducerRef = "other" } main = pure (Exports [ExportDrv "default" other])', b'use build'),
    ]:
        bad.write_text(source)
        result = subprocess.run([cli, 'native', bad, 'other', '--output', program],
                                capture_output=True, env={'PATH': ''})
        assert result.returncode != 0 and error in result.stderr, result.stderr
    assert subprocess.check_output([program], env={}) == b'Hello, Naktam!\n'


if __name__ == '__main__':
    if Path(sys.argv[0]).name == 'worker.py':
        worker(*sys.argv[1:])
    else:
        with TemporaryDirectory() as tmp:
            test(sys.argv[1], Path(tmp))
            check_standalone(sys.argv[1], Path(tmp))
            check_machine(sys.argv[1], Path(tmp))
            check_machine_products(sys.argv[1], Path(tmp))
            check_files(sys.argv[1], Path(tmp))
