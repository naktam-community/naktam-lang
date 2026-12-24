#!/usr/bin/env python3
"""Compare successful checks with two Naktam executables in fresh processes."""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import statistics
import subprocess
import time


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def executable(value):
    path = Path(value).resolve(strict=True)
    if not path.is_file():
        raise ValueError(f'Expected an executable file at {path}')
    return path


def sample(exe, source, args):
    command = [str(exe), 'check']
    if args.reduced:
        command.append('--reduced')
    for library in args.library:
        command.extend(['--library', library])
    command.append(str(source))
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    started = time.perf_counter()
    result = subprocess.run(command, capture_output=True)
    elapsed = time.perf_counter() - started
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if result.returncode:
        raise RuntimeError(f'Check failed with exit {result.returncode}\n'
                           + result.stdout.decode(errors='replace')
                           + result.stderr.decode(errors='replace'))
    return {
        'command': command,
        'wall_seconds': elapsed,
        'cpu_seconds': after.ru_utime + after.ru_stime - usage.ru_utime - usage.ru_stime,
        'stdout_sha256': hashlib.sha256(result.stdout).hexdigest(),
        'stderr_sha256': hashlib.sha256(result.stderr).hexdigest(),
    }


def run(args):
    if args.runs < 1:
        raise ValueError('--runs must be positive')
    programs = {label: executable(value) for label, value in
                [('before', args.before), ('after', args.after)]}
    sources = [Path(source).resolve(strict=True) for source in args.source]
    report = {
        'executables': {label: {'path': str(exe), 'sha256': digest(exe)}
                        for label, exe in programs.items()},
        'mode': 'reduced' if args.reduced else 'default',
        'libraries': args.library,
        'runs': args.runs,
        'sources': [],
    }

    def save():
        if args.output:
            Path(args.output).write_text(json.dumps(report, indent=2) + '\n')

    for source in sources:
        entry = {'path': str(source), 'sha256': digest(source),
                 'samples': {'before': [], 'after': []}}
        report['sources'].append(entry)
        expected = None
        for trial in range(args.runs):
            # Alternate the first executable to reduce a fixed order bias.
            labels = ('before', 'after') if trial % 2 == 0 else ('after', 'before')
            for label in labels:
                measured = sample(programs[label], source, args)
                output = (measured['stdout_sha256'], measured['stderr_sha256'])
                if expected is None:
                    expected = output
                elif output != expected:
                    raise RuntimeError(f'Check output changed for {source}')
                entry['samples'][label].append(measured)
                save()
                print(f'{source.name} {label} trial {trial + 1} '
                      f'{measured["wall_seconds"]:.3f}s wall '
                      f'{measured["cpu_seconds"]:.3f}s CPU', flush=True)
        medians = {label: statistics.median(s['wall_seconds'] for s in samples)
                   for label, samples in entry['samples'].items()}
        entry['median_wall_seconds'] = medians
        entry['speedup'] = medians['before'] / medians['after']
        save()
        print(f'{source.name} median {medians["before"]:.3f}s -> '
              f'{medians["after"]:.3f}s, {entry["speedup"]:.2f}x speedup', flush=True)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--before', required=True, help='baseline executable path')
    parser.add_argument('--after', required=True, help='candidate executable path')
    parser.add_argument('--source', action='append', required=True,
                        help='positive source file, repeatable')
    parser.add_argument('--library', action='append', default=[], help='NAME=DIR mapping')
    parser.add_argument('--runs', type=int, default=3, help='trials for each executable')
    parser.add_argument('--reduced', action='store_true', help='benchmark reduced replay')
    parser.add_argument('--output', help='write provenance and samples as JSON')
    options = parser.parse_args()
    try:
        run(options)
    except (OSError, ValueError, RuntimeError) as error:
        parser.exit(1, f'{error}\n')
