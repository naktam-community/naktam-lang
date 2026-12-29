"""Linux, release builds. Limit affinity to exercise the automatic serial path.

Runs without Nix unless --rebuild is given. No timing is a pass threshold.
"""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time


def measure(argv, cpus, cwd, sample):
    # wait4 accounts for each process independently. Nix daemon work is
    # outside the CLI process tree, so only report wall time for rebuilds.
    with tempfile.TemporaryFile() as output:
        start = time.perf_counter()
        with subprocess.Popen(argv, cwd=cwd, stdout=output,
                              preexec_fn=lambda: os.sched_setaffinity(0, cpus)) as proc:
            tasks = Path(f'/proc/{proc.pid}/task')
            peak = 1
            while True:
                pid, status, usage = os.wait4(proc.pid, os.WNOHANG if sample else 0)
                if pid:
                    break
                peak = max(peak, len(os.listdir(tasks)))
                time.sleep(0.003)
            proc.returncode = os.waitstatus_to_exitcode(status)
            if proc.returncode:
                raise subprocess.CalledProcessError(proc.returncode, argv)
        elapsed = time.perf_counter() - start
        output.seek(0)
        return output.read(), (elapsed, (usage.ru_utime + usage.ru_stime) / elapsed, usage.ru_maxrss / 1024, peak)


def available_cpus():
    # Prefer separate physical cores before comparing SMT siblings.
    allowed = sorted(os.sched_getaffinity(0))
    first = {}
    for cpu in allowed:
        path = Path(f'/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list')
        try:
            first.setdefault(path.read_text().strip(), cpu)
        except OSError:
            return allowed
    return [*first.values(), *(cpu for cpu in allowed if cpu not in first.values())]


def bench(name, argv, cwd, runs, *, nix=False):
    cpus = available_cpus()
    width = min(4, len(cpus))
    if width < 2:
        raise RuntimeError('at least two available CPUs required for comparison')
    # Existing registration subprocesses and the Nix client are outside
    # the compiler worker budget. Only check the compiler itself.
    sample = not nix and name != 'add'
    samples = {1: [], width: []}
    expected = None
    for i in range(runs):
        for n in ([1, width] if i % 2 == 0 else [width, 1]):
            cmd = argv + ['--cores', str(n)] if nix else argv
            out, metrics = measure(cmd, cpus[:n], cwd, sample)
            if sample and metrics[-1] > n:
                raise AssertionError(f'{name} exceeded {n} threads: {metrics[-1]}')
            if expected is None:
                expected = out
            if expected != out:
                raise AssertionError(f'{name} output changed at {n} CPUs')
            samples[n].append(metrics)
    for n, values in samples.items():
        wall, cores, rss, _ = map(statistics.median, zip(*values))
        extra = '' if nix else f'  {cores:.2f} CPU  {rss:.0f} MiB peak RSS'
        if sample:
            extra += f'  {max(v[-1] for v in values)} peak threads sampled'
        print(f'{name:16} {n} CPU(s): {wall:.3f}s{extra}', flush=True)
    return expected


def fixtures(root):
    fields = ', '.join(f'v{i} = x + {i}' for i in range(28))
    for name in 'ABCD':
        body = ''.join(f'f{n} = (x : Nat) => {{ {fields} }}\n' for n in range(90))
        (root / f'{name}.nk').write_text(body + '{ f0 }\n')
    imports = ', '.join(f'{name} = "{name}.nk"' for name in 'ABCD')
    result = ' + '.join(f'({name}.f0 {i}).v0' for i, name in enumerate('ABCD'))
    (root / 'main.nk').write_text(f'!{{ {imports} }}\nmain = {result}\n')
    for name, jobs in [('independent', 'independent (job 1) (job 2)'),
                       ('both', 'B.both (job 1) (job 2)'),
                       ('collect', 'B.collect { a = job 1, b = job 2, c = job 3, d = job 4 }')]:
        (root / f'{name}.nk').write_text('!{ B = "Std/Build.nk" }\n'
            'job = (n : Nat) => B.pure (foldNat n (i => x => x + 1) 600000)\n'
            f'main = {jobs}\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cli', type=Path, default=Path('target/release/naktam'))
    parser.add_argument('--collection', type=Path, help='also measure a local naktam-pkgs checkout')
    parser.add_argument('--runs', type=int, default=3)
    parser.add_argument('--rebuild', action='store_true', help='register and compare provisioned GNU M4 with nix build --rebuild')
    args = parser.parse_args()
    if args.runs < 1 or (args.rebuild and not args.collection):
        parser.error('need positive --runs and --collection for --rebuild')
    cli = args.cli.resolve(strict=True)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        fixtures(root)
        bench('modules', [cli, 'types', 'main.nk'], root, args.runs)
        for name in ['independent', 'both', 'collect']:
            bench(name, [cli, 'eval', f'{name}.nk'], root, args.runs)
    if not args.collection:
        return
    collection = args.collection.resolve(strict=True)
    bench('package check', [cli, 'package', 'check'], collection, args.runs)
    bench('diff', [cli, 'diff', 'main.nk', 'examples/client/tuned.nk', '--inputs', 'naktam.lock', '--json'],
          collection, args.runs)
    bench('check', [cli, 'check', 'main.nk'], collection, args.runs)
    bench('graph', [cli, 'graph', 'main.nk'], collection, args.runs)
    if args.rebuild:
        subprocess.check_output([cli, 'add', 'main.nk'], cwd=collection)  # warm registration hints
        ids = json.loads(bench('add', [cli, 'add', 'main.nk'], collection, args.runs))
        bench('gnum4 rebuild', ['nix', 'build', '--offline', '--no-link', '--rebuild', '--max-jobs', '1',
                                ids['gnum4'] + '^out'], collection, args.runs, nix=True)


if __name__ == '__main__':
    main()
