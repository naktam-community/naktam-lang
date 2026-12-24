"""Check the M7 topology and category fixtures in both replay modes."""
import argparse
from pathlib import Path
import re
from shutil import copyfile
from statistics import median
from tempfile import TemporaryDirectory

from algebra import measure
from mathlib import check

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


def replay(path, expected=()):
    for flags in ((), ('--reduced',)):
        result = check(path, *flags)
        if result.returncode != int(bool(expected)) or not all(
                text.encode() in result.stderr for text in expected):
            raise SystemExit(f'{path.name} {flags}: expected {expected or "success"}\n'
                             + result.stderr.decode(errors='replace'))
    print(path.stem, f'rejected ({len(result.stderr)} bytes)' if expected else 'accepted')


def run(tmp):
    for name in MODULES:
        copyfile(HERE / f'{name}.nk', tmp / f'{name}.nk')
    for name in MODULES:
        replay(tmp / f'{name}.nk')
    for name, source, expected in negative_cases():
        path = tmp / f'{name}.nk'
        path.write_text(source + '\n')
        replay(path, expected)


def benchmark(runs):
    print('module hidden-apps fst snd proof-fields proof-projections median-ms peak-KiB')
    for name in MODULES:
        path = HERE / f'{name}.nk'
        source = re.sub(r'--.*', '', path.read_text())
        counts = [len(re.findall(pattern, source)) for pattern in (
            r'@\{[^{}:]*\}(?!\s*=>)', r'\bfst\b', r'\bsnd\b', r'\{\s*proof\s*=', r'\.proof\b')]
        times, peaks = zip(*(measure(path) for _ in range(runs)))
        print(name, *counts, f'{median(times):.1f}', max(peaks))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--runs', type=int, default=0, help='also measure N reduced checks per module')
    args = parser.parse_args()
    if args.runs < 0:
        parser.error('--runs cannot be negative')
    with TemporaryDirectory() as directory:
        run(Path(directory))
    if args.runs:
        benchmark(args.runs)
