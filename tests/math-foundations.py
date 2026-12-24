"""Check embedded mathematical foundations without an external source library."""
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = Path(os.environ.get('NAKTAM', ROOT / 'target/debug/naktam')).resolve()
MODULES = ('Setoid', 'Respectful', 'SetoidMap', 'NatLaws', 'Integer',
           'IntegerScale', 'Rational', 'RationalLaws')


def check(path, expected=()):
    for mode in ((), ('--reduced',)):
        result = subprocess.run([CLI, 'check', *mode, path.name], cwd=path.parent,
                                capture_output=True, text=True)
        if result.returncode != int(bool(expected)) or not all(
                text in result.stderr for text in expected):
            raise SystemExit(f'{path.name} {mode} expected {expected or "success"}\n{result.stderr}')
    print(path.name, 'rejected' if expected else 'accepted')


with TemporaryDirectory() as directory:
    tmp = Path(directory)
    # A lookalike on disk cannot replace an embedded standard module.
    (tmp / 'Std').mkdir()
    (tmp / 'Std/Integer.nk').write_text('this must never be loaded\n')
    for module in MODULES:
        path = tmp / f'{module}.nk'
        path.write_text(f'!{{ M = "Std/{module}.nk" }}\n')
        check(path)
    for source in (ROOT / 'tests/foundations').glob('*.nk'):
        shutil.copyfile(source, tmp / source.name)
    negative = json.loads((ROOT / 'tests/foundations/negative.json').read_text())
    for source in sorted((ROOT / 'tests/foundations').glob('*.nk')):
        check(tmp / source.name, negative.get(source.name, ()))
    path = tmp / 'Arithmetic.nk'
    shutil.copyfile(ROOT / 'tests/math-foundations.nk', path)
    check(path)
    actual = subprocess.check_output([CLI, 'eval', path.name], cwd=tmp, text=True)
    expected = '[True, False, True, False, True, True, False]\n'
    if actual != expected:
        raise SystemExit(f'Expected {expected!r}, got {actual!r}')
    print('Embedded arithmetic evaluates to', actual.strip())
