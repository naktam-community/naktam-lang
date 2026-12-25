"""Offline baseline; run from the repository root after cargo build."""
import json
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

cli = 'target/debug/naktam'


def median_check(entry, pins):
    samples = []
    for _ in range(3):
        start = time.perf_counter()
        subprocess.check_output([cli, 'check', '--reduced', entry, *pins])
        samples.append(time.perf_counter() - start)
    return round(statistics.median(samples), 3)


for entry, pins, expected in [
    ('examples/main.nk', [], (2, 2)),
    ('tests/build/recipe-dependencies.nk', [
        'shell=drv:/nix/store/shell.drv',
        'source=store:/nix/store/source',
        'lib=drv:/nix/store/library.drv',
    ], (7, 9)),
]:
    elapsed = median_check(entry, pins)
    graph = json.loads(subprocess.check_output([cli, 'graph', entry, *pins]))
    counts = len(graph['nodes']), len(graph['outputs'])
    print(entry, 'median check including replay (s)', elapsed,
          'nodes', counts[0], 'exports', counts[1])
    assert counts == expected, (entry, counts, expected)

with tempfile.TemporaryDirectory() as tmp:
    # Hold the entry and pin shape constant to isolate the cost of linking
    # and checking Std.Build from that of allocating the seven producers.
    control = Path(tmp) / 'control.nk'
    for extra in ['', ', B = "Std/Build.nk"']:
        control.write_text('!{ O = "Std/Object.nk", source : O.StoreRef = "source"'
                           + extra + ' }\nmain = pure (Exports [])\n')
        label = 'with' if extra else 'without'
        print('empty export', label, 'Std.Build median check including replay (s)',
              median_check(control, ['source=store:/nix/store/source']))
    image = Path(tmp) / 'native'
    subprocess.check_output([cli, 'native', 'examples/native.nk', '--output', image])
    print('examples/native.nk image bytes', image.stat().st_size)
