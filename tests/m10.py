"""Check constructive integer and rational setoids in both replay modes."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from mathlib import CLI, benchmark, replay

HERE = Path(__file__).resolve().with_name('m10')
MODULES = ('Natural', 'Integer', 'Scale', 'Rational', 'Congruence', 'Client')
SETOIDS = ('--library', f'Setoids={HERE.parent / "setoids"}')


def negative_cases():
    impossible = ('cannot establish evidence', '(p : Prop) -> p')
    yield 'CancelZero', '''!{ A = "Numbers/Natural.nk" }
bad : 1 === 2
bad = A.cancelMul 0 Refl 1 2 Refl''', impossible
    yield 'ZeroDenominator', '''!{ Q = "Numbers/Rational.nk", Z = "Numbers/Integer.nk" }
bad : Q.Rat
bad = Q.Frac (Z.Diff 1 0) 0 Refl''', impossible
    yield 'DistinctIntegers', '''!{ Z = "Numbers/Integer.nk" }
bad : Z.Same (Z.Diff 0 1) (Z.Diff 0 0)
bad = Refl''', ('cannot establish evidence', '0 = 1')
    yield 'DistinctFractions', '''!{ Q = "Numbers/Rational.nk", Z = "Numbers/Integer.nk" }
bad : Q.Same (Q.Frac (Z.Diff 1 0) 2 Refl) (Q.Frac (Z.Diff 1 0) 3 Refl)
bad = Refl''', ('cannot establish evidence', '3 = 2')
    yield 'RawEquality', '''!{ Z = "Numbers/Integer.nk" }
bad : Z.Diff 2 3 === Z.Diff 0 1
bad = Z.shift 0 1 2''', ('Type mismatch', 'Numbers.Integer.Int', 'found equality over (Nat)')
    yield 'RawDenominator', '''!{ Q = "Numbers/Rational.nk", M = "Setoids/Respectful.nk" }
bad : M.Respectful Q.Same (x => y => x === y) Q.den
bad = x => y => h => h''', ('Type mismatch', 'left endpoint', 'bad = x => y => h => h')


def run():
    for name in MODULES:
        replay(HERE / f'{name}.nk', libraries=SETOIDS)
    with TemporaryDirectory() as directory:
        for name, source, expected in negative_cases():
            path = Path(directory) / f'{name}.nk'
            path.write_text(source + '\n')
            replay(path, expected, libraries=(*SETOIDS, '--library', f'Numbers={HERE}'))
    output = subprocess.check_output([CLI, 'eval', *SETOIDS, HERE / 'Client.nk'], text=True).strip()
    if output != '[True, False, True, False, True, True, False]':
        raise SystemExit(f'Unexpected integer/rational decisions: {output}')
    print('Decisions:', output)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--runs', type=int, default=0, help='also measure N reduced checks per module')
    args = parser.parse_args()
    if args.runs < 0:
        parser.error('--runs cannot be negative')
    run()
    if args.runs:
        benchmark(HERE, MODULES, args.runs, libraries=SETOIDS)
