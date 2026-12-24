"""Check total rational computation while preserving indexed witnesses."""
from pathlib import Path
import subprocess

from mathlib import replay, CLI

HERE = Path(__file__).resolve().with_name('m17')
LIBRARIES = ('--library', f'M13={HERE.parent / "m13"}',
             '--library', f'M16={HERE.parent / "m16"}',
             '--library', f'M17={HERE}',
             '--library', f'Setoids={HERE.parent / "setoids"}',
             '--library', f'Numbers={HERE.parent / "m10"}',
             '--library', f'Algebra={HERE.parent / "m11"}',
             '--library', f'Mathlib={HERE.parent.parent.parent / "naktam-mathlib"}')


def run():
    replay(HERE / 'RationalField.nk', libraries=LIBRARIES)
    replay(HERE / 'Client.nk', libraries=LIBRARIES)
    replay(HERE / 'Bad.nk', ('cannot establish evidence',), libraries=LIBRARIES)
    result = subprocess.run([CLI, 'eval', 'Client.nk', *LIBRARIES], cwd=HERE,
                            check=True, capture_output=True, text=True)
    expected = '[True, True, True, True]\n'
    if result.stdout != expected:
        raise SystemExit(f'M17 client results: expected {expected!r}, got {result.stdout!r}')
    print('Client eval', result.stdout.strip())


if __name__ == '__main__':
    run()
