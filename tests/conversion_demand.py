"""Bounded CPU/RSS experiment for checking, not evaluating, a higher-order fold."""
import argparse
import os
from pathlib import Path
import resource
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PRELUDE = '''once : (Nat -> Nat) -> Nat -> Nat
once = f => x => f x
twice : (Nat -> Nat) -> Nat -> Nat
twice = f => x => f (f x)
skip : Nat -> Nat
skip = x => 4
take : Nat -> Nat
take = x => x
'''


def program(case, depth):
    step = 'once' if case == 'linear' else 'twice'
    operand = f'(foldNat ((x : Nat) => x) (i => {step}) {depth}) 4'
    if case == 'type':
        return PRELUDE + f'main = {operand}\n'
    function = 'skip' if case == 'discard' else 'take'
    return PRELUDE + f'p : {function} ({operand}) === 4\np = Refl\nmain = 4\n'


def measure(args, source):
    times = []
    decisions = set()
    for _ in range(args.runs):
        start = resource.getrusage(resource.RUSAGE_CHILDREN)
        result = subprocess.run([args.cli.resolve(), 'check', '--reduced', source], cwd=source.parent,
                                env={**os.environ, 'PATH': ''}, capture_output=True, timeout=8)
        end = resource.getrusage(resource.RUSAGE_CHILDREN)
        times.append(end.ru_utime + end.ru_stime - start.ru_utime - start.ru_stime)
        if result.returncode == 1 and b'cannot establish evidence' in result.stderr:
            decisions.add('unproved')
        else:
            result.check_returncode()
            decisions.add('checked')
    decision, = decisions
    # One case per invocation: ru_maxrss is the peak across all child runs.
    print(f'{args.case:8} {args.depth:2} {decision:8} {median(times):.3f} CPU s  {end.ru_maxrss} KiB peak (Linux)')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=['type', 'linear', 'discard', 'demand'])
    parser.add_argument('--cli', type=Path, default=ROOT / 'target/release/naktam')
    parser.add_argument('--depth', type=int, default=12)
    parser.add_argument('--runs', type=int, default=3)
    args = parser.parse_args()
    if not 0 <= args.depth <= 14 or args.runs < 1:
        parser.error('depth must be 0..14, runs must be positive')
    # The duplicated body can grow exponentially, even with bounded fuel.
    soft, _ = resource.getrlimit(resource.RLIMIT_AS)
    limit = 256 << 20
    if soft != resource.RLIM_INFINITY:
        limit = min(limit, soft)
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / 'main.nk'
        source.write_text(program(args.case, args.depth))
        measure(args, source)
