"""Check the M4 algebra clients and compare the five proof modules on Linux."""
import argparse
import os
from pathlib import Path
import re
from shutil import copyfile
from statistics import median
from tempfile import TemporaryDirectory
import time

from mathlib import CLI, check

HERE = Path(__file__).resolve().with_name('algebra')
STYLES = ('Bundled', 'Explicit', 'Scoped', 'Automatic', 'Properties')


def clients():
    both = '''!{ { Ops } = "Group.nk", { xor, xnor, xorLaws, xnorLaws } = "Boolean.nk",
    A = "Automatic.nk", S = "Scoped.nk" }
'''
    yield 'Clients', None, ()
    yield 'Ambiguous', both + 'example = A.involutive True', (
        'ambiguous implementation', 'Boolean.xor', 'Boolean.xnor')
    yield 'Selected', both + '''chosen : Ops Bool
chosen = xor
example = A.involutive True
use : True === True
use = example''', ()
    yield 'WrongLaws', both + 'bad = S.involutive xor ?{xnorLaws} True', (
        'Type mismatch', 'Boolean.xor', 'Boolean.xnor')
    yield 'WrongPair', '''!{ B = "Bundled.nk", { xor, xnorLaws } = "Boolean.nk" }
bad : B.Group Bool
bad = Pair xor xnorLaws''', ('Type mismatch', 'Boolean.xor', 'Boolean.xnor')
    yield 'Missing', '''!{ { Ops, Laws } = "Group.nk", S = "Scoped.nk" }
wrong : @{a : Type} -> (o : Ops a) -> (p : Ops a) -> ?{Laws p}
      -> (x : a) -> o.inv (o.inv x) === x
wrong = o => p => x => S.involutive o x''', ('no implementation', 'argument 2 does not match')
    yield 'LawClients', '''!{ M = "LawsClients.nk" }
example = M.sumRightAgain''', ()
    yield 'WrongProperty', '''!{ A = "Std/Algebra.nk", N = "Std/NatLaws.nk", C = "Composition.nk" }
bad : C.Laws A.sum
bad = C.commutative A.sum { left = N.productLeft, assoc = N.sumAssociative } N.sumCommutative''', ('expected', 'productLeft')
    yield 'WrongOperation', '''!{ A = "Std/Algebra.nk", N = "Std/NatLaws.nk", R = "Reuse.nk" }
bad : A.RightIdentity A.sum.combine A.sum.empty
bad = R.right A.sum N.productCommutative N.sumLeft''', ('expected', 'product')


def check_clients(tmp):
    for path in HERE.glob('*.nk'):
        copyfile(path, tmp / path.name)
    for name, source, expected in clients():
        path = tmp / (name + '.nk')
        if source is not None:
            path.write_text(source + '\n')
        for flags in ((), ('--reduced',)):
            result = check(path, *flags)
            if result.returncode != int(bool(expected)) or not all(
                    text.encode() in result.stderr for text in expected):
                raise SystemExit(f'{name} {flags}: expected {expected or "success"}\n'
                                 + result.stderr.decode(errors='replace'))
        print(name, f'rejected ({len(result.stderr)} bytes)' if expected else 'accepted')


def measure(path):
    # wait4 reports just this child, not the largest compiler run so far.
    start = time.perf_counter()
    pid = os.posix_spawn(CLI, [CLI, 'check', '--reduced', path], os.environ)
    _, status, usage = os.wait4(pid, 0)
    if os.waitstatus_to_exitcode(status):
        raise SystemExit(f'{path.name} failed reduced replay')
    return (time.perf_counter() - start) * 1000, usage.ru_maxrss


def compare(runs):
    samples = {name: [] for name in STYLES}
    for i in range(runs):
        offset = i % len(STYLES)
        for name in STYLES[offset:] + STYLES[:offset]:
            samples[name].append(measure(HERE / (name + '.nk')))
    print('style lines chars helpers fst/snd median-ms peak-KiB')
    for name, results in samples.items():
        source = re.sub(r'--.*', '', (HERE / (name + '.nk')).read_text())
        lines = [line.rstrip() for line in source.splitlines() if line.strip()]
        # Each module declares the same four theorems, plus any helpers.
        helpers = len(re.findall(r'^\w+ :', source, re.M)) - 4
        projections = len(re.findall(r'\b(?:fst|snd)\b', source))
        times, peaks = zip(*results)
        print(name, len(lines), sum(map(len, lines)), helpers, projections,
              f'{median(times):.1f}', max(peaks))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--runs', type=int, default=0, help='also measure N runs per style')
    args = parser.parse_args()
    if args.runs < 0:
        parser.error('--runs cannot be negative')
    with TemporaryDirectory() as directory:
        check_clients(Path(directory))
    if args.runs:
        compare(args.runs)
