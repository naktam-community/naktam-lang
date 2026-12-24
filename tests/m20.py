"""Compare external raw-equality field laws with the checked rational setoid."""
from pathlib import Path
import subprocess

from m17 import LIBRARIES
from mathlib import CLI, replay

HERE = Path(__file__).resolve().with_name('m20')
LIBRARIES = (*LIBRARIES, '--library', f'M18={HERE.parent / "m18"}',
             '--library', f'M19={HERE.parent / "m19"}')


def run():
    replay(HERE / 'SetoidFieldInv.nk', libraries=LIBRARIES)
    replay(HERE / 'Boundary.nk', libraries=LIBRARIES)
    replay(HERE / 'RawFieldInv.nk', (
        'Type mismatch',
        'expected equality over (Numbers.Rational.Rat)',
        'found equality over (Nat)',
        'invMul = x => hx => L.inverseLaw x hx',
    ), libraries=LIBRARIES)
    result = subprocess.run([CLI, 'eval', 'Boundary.nk', *LIBRARIES], cwd=HERE,
                            check=True, capture_output=True, text=True)
    expected = '[True, False]\n'
    if result.stdout != expected:
        raise SystemExit(f'M20 boundary results: expected {expected!r}, got {result.stdout!r}')
    print('Boundary eval', result.stdout.strip())


if __name__ == '__main__':
    run()
