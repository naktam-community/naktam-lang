"""Check the M11 setoid algebra packages and their clients in both replay modes."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from mathlib import benchmark, replay

HERE = Path(__file__).resolve().with_name('m11')
MODULES = ('Laws', 'Consequences', 'Addition', 'IntegerRing', 'Fractions',
           'RationalSum', 'RationalMul', 'RationalRing', 'Clients')
LIBRARIES = ('--library', f'Setoids={HERE.parent / "setoids"}',
             '--library', f'Numbers={HERE.parent / "m10"}')


def negative_cases():
    addition = '''!{ Z = "Numbers/Integer.nk", L = "Algebra/Laws.nk", B = "Algebra/Addition.nk" }
'''
    yield 'WrongUnit', addition + '''bad : L.CommMonoid Z.Same Z.add (Z.Diff 1 0)
bad = B.sum''', ('Type mismatch', 'Diff 1 0', 'Addition.zero')
    yield 'WrongOperation', addition + '''bad : L.Abelian Z.Same Z.mul B.zero Z.negate
bad = B.group''', ('Type mismatch', 'Integer.mul', 'Integer.add')
    yield 'WrongRelation', addition + '''bad : L.Abelian (x => y => x === y) Z.add B.zero Z.negate
bad = B.group''', ('Type mismatch', 'x = y', 'Integer.Same')
    yield 'WrongProjectedUnit', '''!{ Z = "Numbers/Integer.nk", S = "Setoids/Setoid.nk",
   L = "Algebra/Laws.nk", I = "Algebra/IntegerRing.nk" }
bad : L.Abelian (S.relation Z.integers) Z.add I.one Z.negate
bad = I.ring.group''', ('Type mismatch', 'IntegerRing.one', '.inverse', 'I.ring.group')
    yield 'WrongRespect', '''!{ Z = "Numbers/Integer.nk", M = "Setoids/Respectful.nk" }
bad : M.Respectful2 Z.Same Z.Same Z.Same Z.mul
bad = Z.addRespect''', ('Type mismatch', 'Integer.mul', 'Integer.add', 'Z.addRespect')
    yield 'RawInverse', '''!{ Z = "Numbers/Integer.nk" }
bad : Z.add (Z.Diff 1 0) (Z.negate (Z.Diff 1 0)) === Z.Diff 0 0
bad = Refl''', ('cannot establish evidence', 'Diff 1 1', 'Diff 0 0')
    yield 'RawDistribute', '''!{ Z = "Numbers/Integer.nk", Q = "Numbers/Rational.nk" }
half : Q.Rat
half = Q.Frac (Z.Diff 1 0) 2 Refl
bad : Q.den (Q.mul half (Q.add half half)) === Q.den (Q.add (Q.mul half half) (Q.mul half half))
bad = Refl''', ('cannot establish evidence', '8 = 16')


def run():
    for name in MODULES:
        replay(HERE / f'{name}.nk', libraries=LIBRARIES)
    with TemporaryDirectory() as directory:
        for name, source, expected in negative_cases():
            path = Path(directory) / f'{name}.nk'
            path.write_text(source + '\n')
            replay(path, expected, libraries=(*LIBRARIES, '--library', f'Algebra={HERE}'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--runs', type=int, default=0, help='also measure N reduced checks per module')
    args = parser.parse_args()
    if args.runs < 0:
        parser.error('--runs cannot be negative')
    run()
    if args.runs:
        benchmark(HERE, MODULES, args.runs, libraries=LIBRARIES)
