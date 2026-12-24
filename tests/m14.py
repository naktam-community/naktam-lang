"""Check field cancellation and division across equivalent representations."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from mathlib import benchmark, replay, CLI

HERE = Path(__file__).resolve().with_name('m14')
LIBRARIES = ('--library', f'Setoids={HERE.parent / "setoids"}',
             '--library', f'Numbers={HERE.parent / "m10"}',
             '--library', f'Algebra={HERE.parent / "m11"}',
             '--library', f'M13={HERE.parent / "m13"}')
MODULES = ('Client',)


def run():
    for name in MODULES:
        replay(HERE / f'{name}.nk', libraries=LIBRARIES)

    result = subprocess.run([CLI, 'eval', 'Client.nk', *LIBRARIES], cwd=HERE,
                            check=True, capture_output=True, text=True)
    expected = '[True, True, True, True]\n'
    if result.stdout != expected:
        raise SystemExit(f'M14 client results: expected {expected!r}, got {result.stdout!r}')
    print('Client eval', result.stdout.strip())

    # Evidence for an equivalent rational is still indexed by that rational;
    # it cannot be silently reused at another index.
    bad = '''!{ Q = "Numbers/Rational.nk", Z = "Numbers/Integer.nk",
   F = "M13/Inverse.nk" }
half : Q.Rat
half = Q.Frac (Z.Diff 1 0) 2 Refl
other : Q.Rat
other = Q.Frac (Z.Diff 2 0) 4 Refl
wrong : Q.Rat
wrong = F.division half other (F.Positive @{half} 1 Refl Refl)
'''
    with TemporaryDirectory() as directory:
        path = Path(directory) / 'MismatchedNonzeroIndex.nk'
        path.write_text(bad)
        replay(path, ('Type mismatch',), libraries=LIBRARIES)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--runs', type=int, default=0, help='also measure N reduced checks per module')
    args = parser.parse_args()
    if args.runs < 0:
        parser.error('--runs cannot be negative')
    run()
    if args.runs:
        benchmark(HERE, MODULES, args.runs, libraries=LIBRARIES)
