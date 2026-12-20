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
    source, *args = json.loads(subprocess.check_output([cli, 'eval', 'tests/actions.nk']))
    assert '$(literal)' not in source and '@key@' not in source
    cpp = root / 'build.cc'
    cpp.write_text(source)
    subprocess.run(['g++', '-std=c++17', '-Wall', '-Wextra', '-Werror', '-IStd',
                    'Std/posix.cc', cpp, '-o', builder], check=True)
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


if __name__ == '__main__':
    if Path(sys.argv[0]).name == 'worker.py':
        worker(*sys.argv[1:])
    else:
        with TemporaryDirectory() as tmp:
            test(sys.argv[1], Path(tmp))
