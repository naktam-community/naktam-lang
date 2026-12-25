"""Offline end-to-end review measurements. Assert report shape, not wall time."""
import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]
JOB = '''job = (name : Text) => (args : List Text) => B.allocate evidence { name, system = "x", builder = "cmd", args }
base = job "base" ["before"]
'''
# Each layer doubles the number of paths but adds only three producers.
DIAMONDS = '!{ Object = "Std/Object.nk", B = "Std/Build.nk" }\n' + JOB + '''step = (i : Nat) => (previous : Object.ProducerRef) => {
  a = job "a" [previous.out];
  b = job "b" [previous.out];
  job "join" [a.out, b.out]
}
main = {
  root = foldNat base step SIZE;
  pure { base, default = root, alias = root }
}
'''
# Generate the names in the program rather than timing a large parser input.
WIDE = '!{ L = "Std/List.nk", B = "Std/Build.nk" }\n' + JOB + '''step = (i : Nat) => (xs : List Text) =>
  L.append (L.map (s => "a${s}") xs) (L.map (s => "b${s}") xs)
main = {
  consumer = name => ExportDrv name (job name [base.out, base.out]);
  names = foldNat ["x"] step SIZE;
  pure (Exports (listCons (ExportDrv "base" base) (L.map consumer names)))
}
'''


def measure(args, cwd, label, *command):
    times = []
    previous = None
    for _ in range(args.runs):
        start = perf_counter()
        data = subprocess.check_output([args.cli, *command, '--json'], cwd=cwd,
                                       env=dict(os.environ, PATH='', NAKTAM_IMAGE_CACHE='0'))
        times.append(perf_counter() - start)
        assert previous is None or previous == data, 'non-deterministic report'
        previous = data
    print(f'{label:25} {median(times):7.3f} s  {len(data):9} bytes', flush=True)
    return json.loads(data)


def check(args, cwd, shape, template, size):
    source = template.replace('SIZE', str(size))
    (cwd / 'before.nk').write_text(source)
    (cwd / 'after.nk').write_text(source.replace('"before"', '"after"'))
    label = f'{shape} {args.size}'
    report = measure(args, cwd, label + ' diff --all', 'diff', 'before.nk', 'after.nk', '--all')
    producers = report['details']['producers']
    assert not report['sharing'] and not report['inputs']
    assert report['exports']['base']['status'] == 'directly_changed'
    assert len(producers) == (3 * args.size if shape == 'diamonds' else args.size) + 1
    causes = [e['cause'] for p in producers for e in p['changes'] if 'cause' in e]
    if shape == 'diamonds':
        assert len(causes) == 4 * args.size
        assert report['details']['exports']['alias'] == report['details']['exports']['default']
        why = measure(args, cwd, label + ' why', 'why', 'after.nk', 'default', 'base')
        assert why['status'] == 'transitive' and len(why['paths']) == 1
        assert len(why['paths'][0]) == 2 * args.size
    else:
        assert len(causes) == 2 * args.size and len(set(causes)) == 1
        why = measure(args, cwd, label + ' reverse', 'why', 'after.nk', '--dependents', 'base')
        assert not why['unresolved'] and len(why['exports']) == args.size
        assert set(why['exports'].values()) == {'direct'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cli', type=Path, default=ROOT / 'target/debug/naktam')
    parser.add_argument('--size', type=int, default=512, help='diamond layers or consumers (power of two)')
    parser.add_argument('--runs', type=int, default=3)
    args = parser.parse_args()
    args.cli = args.cli.resolve()
    if args.runs < 1 or args.size < 1 or args.size & (args.size - 1):
        parser.error('use a positive run count and a power of two for size')
    with TemporaryDirectory() as tmp:
        check(args, Path(tmp), 'diamonds', DIAMONDS, args.size)
        check(args, Path(tmp), 'wide', WIDE, args.size.bit_length() - 1)
