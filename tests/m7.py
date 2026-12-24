"""Check the M7 topology and category fixtures in both replay modes."""
import argparse
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

from mathlib import benchmark, replay

HERE = Path(__file__).resolve().with_name('m7')
MODULES = ('Topology', 'TopologyClient', 'Category', 'CategoryClient', 'Functions')


def negative_cases():
    yield 'NoOpenEta', '''!{ T = "Topology.nk" }
bad : (X : Type) -> (t : T.Topology X) -> T.Continuous X X t t (x => x)
bad = X => t => u => hu => hu''', ('Type mismatch', 'found u')
    yield 'WrongSpace', '''!{ T = "Topology.nk", S = "TopologyClient.nk", B = "Std/Bool.nk" }
bad : T.Continuous Bool Bool S.space S.space B.not
bad = S.negationFromDiscrete''', ('Type mismatch', 'TopologyClient.space', 'TopologyClient.discrete')
    yield 'NoArrowEta', '''!{ F = "Functions.nk" }
bad : (I : Type) -> (X : I -> Type) -> (i : I) -> (j : I) -> (f : F.Hom I X i j)
   -> (F.ops I X).comp i j j ((F.ops I X).id j) f === f
bad = I => X => i => j => f => Refl''', ('cannot establish evidence', '= f')
    yield 'Pointwise', '''!{ F = "Functions.nk" }
bad : (I : Type) -> (X : I -> Type) -> F.ArrowEta I X
bad = I => X => F.left I X''', ('Type mismatch', 'Functions.ArrowEta', 'F.left')
    yield 'Backwards', '''!{ C = "Category.nk" }
bad : (I : Type) -> (H : I -> I -> Type) -> C.CatOps I H
   -> (i : I) -> (j : I) -> (k : I) -> H i j -> H j k -> H i k
bad = I => H => o => i => j => k => f => g => o.comp i j k f g''', (
        'Type mismatch', 'expected H j k, found H i j')
    yield 'WrongLaws', '''!{ C = "Category.nk" }
bad : (I : Type) -> (H : I -> I -> Type) -> (o : C.CatOps I H)
   -> (p : C.CatOps I H) -> C.CatLaws I H p -> C.Category I H
bad = I => H => o => p => laws => C.make I H o laws''', (
        'Type mismatch', 'CatLaws I H o', 'CatLaws I H p')


def run(tmp):
    for name in MODULES:
        copyfile(HERE / f'{name}.nk', tmp / f'{name}.nk')
    for name in MODULES:
        replay(tmp / f'{name}.nk')
    for name, source, expected in negative_cases():
        path = tmp / f'{name}.nk'
        path.write_text(source + '\n')
        replay(path, expected)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--runs', type=int, default=0, help='also measure N reduced checks per module')
    args = parser.parse_args()
    if args.runs < 0:
        parser.error('--runs cannot be negative')
    with TemporaryDirectory() as directory:
        run(Path(directory))
    if args.runs:
        benchmark(HERE, MODULES, args.runs)
