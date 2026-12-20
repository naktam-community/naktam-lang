"""Run an actual Naktam action plan without provisioning a Nix toolchain."""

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
    runner = root / 'runner'
    subprocess.run(['g++', '-std=c++17', '-Wall', '-Wextra', '-Werror', 'Std/runner.cc', '-o', runner], check=True)
    (root / 'environment').write_text(f"PATH={os.environ['PATH']}\n")
    args = json.loads(subprocess.check_output([cli, 'eval', 'tests/actions.nk']))
    for cores, fail in [(2, 'no'), (1, 'no'), (2, 'yes')]:
        work = root / f'{cores}-{fail}'
        work.mkdir()
        out = work / 'output'
        (work / 'worker.py').symlink_to(Path(__file__).resolve())
        (work / 'source').write_text('@key@:@key@')
        env = dict(os.environ, PATH='', WORKER='parent', NIX_BUILD_CORES=str(cores), FAIL=fail, out=str(out))
        result = subprocess.run([runner, *args], cwd=work, env=env, timeout=10)
        assert result.returncode == (17 if fail == 'yes' else 0)
        assert (work / 'second.done').exists()
        assert (out / 'done').exists() == (fail == 'no')
        assert (out / 'empty').read_bytes() == b''
        assert (out / 'link').readlink() == Path('a b/result')
        assert (out / 'link').read_text() == 'line\nvalue:line\nvalue'
        assert (work / 'source').read_text() == '@key@:@key@'
        if cores == 1:
            assert (work / 'order').read_text().splitlines() == ['first', 'second', 'third']

    # Invalid framing must be rejected before the first write. Invalid work
    # paths and failed substitutions must leave the original file untouched.
    work = root / 'reject'
    work.mkdir()
    (work / 'escape').symlink_to(root)
    (work / 'file').write_text('original')
    for bad in [
        ['arg', 'early', 'arg', 'data', 'write', 'batch', 'join'],
        ['batch', 'arg', 'true', 'exec'], ['join'], ['arg'], ['set', 'FLAG'],
        ['arg', '../escaped', 'arg', 'text', 'write'],
        ['arg', 'escape/escaped', 'arg', 'text', 'write'],
        ['arg', 'file', 'arg', 'file', 'arg', 'absent', 'arg', 'replacement', 'rewrite'],
    ]:
        result = subprocess.run([runner, args[0], *bad], cwd=work, env=dict(os.environ, out=str(work)),
                                stderr=subprocess.PIPE, timeout=5)
        assert result.returncode != 0 and b'naktam-run:' in result.stderr, bad
    assert not (root / 'escaped').exists() and not (work / 'early').exists()
    assert (work / 'file').read_text() == 'original'


if __name__ == '__main__':
    if Path(sys.argv[0]).name == 'worker.py':
        worker(*sys.argv[1:])
    else:
        with TemporaryDirectory() as tmp:
            test(sys.argv[1], Path(tmp))
