"""Check the constructive rational field and its invalid-evidence control."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from mathlib import benchmark, replay, CLI

HERE = Path(__file__).resolve().with_name('m13')
MODULES = ('Magnitude', 'Products', 'Field', 'Inverse', 'RationalField', 'Client')
LIBRARIES = ('--library', f'Setoids={HERE.parent / "setoids"}',
             '--library', f'Numbers={HERE.parent / "m10"}',
             '--library', f'Algebra={HERE.parent / "m11"}')


def run():
    for name in MODULES:
        replay(HERE / f'{name}.nk', libraries=LIBRARIES)

    evaluation = subprocess.run(
        [CLI, 'eval', 'Client.nk', *LIBRARIES], cwd=HERE,
        check=True, capture_output=True, text=True)
    expected = '[True, True, True, True]\n'
    if evaluation.stdout != expected:
        raise SystemExit(f'M13 client results: expected {expected!r}, got {evaluation.stdout!r}')
    print('Client eval', evaluation.stdout.strip())

    # A zero rational cannot be given positive numerator evidence. This makes
    # reciprocal construction require data, rather than eliminating a Prop
    # refutation into a rational value.
    bad = '''!{ Q = "Numbers/Rational.nk", Z = "Numbers/Integer.nk", F = "M13/Inverse.nk" }
zero : Q.Rat
zero = Q.whole (Z.Diff 0 0)
bad : F.Nonzero zero
bad = F.Positive @{zero} 1 Refl Refl
'''
    with TemporaryDirectory() as directory:
        path = Path(directory) / 'ZeroHasNoInverse.nk'
        path.write_text(bad)
        replay(path, ('cannot establish evidence',), libraries=(*LIBRARIES,
               '--library', f'M13={HERE}'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--runs', type=int, default=0, help='also measure N reduced checks per module')
    args = parser.parse_args()
    if args.runs < 0:
        parser.error('--runs cannot be negative')
    run()
    if args.runs:
        benchmark(HERE, MODULES, args.runs, libraries=LIBRARIES)
