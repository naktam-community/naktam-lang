"""Measure a wide checked consumer, not just a large dynamic publication."""
import argparse
import json
import os
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]


def measure(cli, root, size, runs, shared):
    # Keep the manifest and number of exports fixed. In the control, one
    # import supplies every export; the other manifest keys remain unused.
    width = 1 if shared else size
    imports = ['O = "Std/Object.nk"'] + [f'x{i} : O.StoreRef = "copy-{i}"' for i in range(width)]
    exports = [f'ExportRef "item-{i}" x{i % width}' for i in range(size)]
    (root / 'main.nk').write_text('!{ ' + ', '.join(imports) + ' }\nmain = pure (Exports ['
                                 + ', '.join(exports) + '])\n')
    times = []
    for _ in range(runs):
        start = perf_counter()
        raw = subprocess.check_output([cli, 'graph', 'main.nk'], cwd=root, env=dict(os.environ, PATH=''))
        times.append(perf_counter() - start)
        graph = json.loads(raw)
        assert not graph['nodes'] and len(graph['inputs']) == width and len(graph['outputs']) == size
        for i in range(size):
            slot = i % width
            value = graph['outputs'][f'item-{i}']
            assert value == graph['inputs'][f'x{slot}']
            assert value['Selected']['name'] == f'part{slot}'
    print(f'{size:7} {width:7} {median(times):8.3f}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cli', type=Path, default=ROOT / 'target/release/naktam')
    parser.add_argument('--sizes', type=int, nargs='+', default=[512, 1024, 2048])
    parser.add_argument('--runs', type=int, default=3)
    args = parser.parse_args()
    if min(args.sizes) < 1 or args.runs < 1:
        parser.error('sizes and runs must be positive')
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        print('exports imports  seconds')
        for size in args.sizes:
            pins = ''.join(f'copy-{i}=drv:/nix/store/tool.drv^part{i}\n' for i in range(size))
            (root / 'naktam.lock').write_text('# naktam.lock v2\n' + pins)
            for shared in (True, False):
                measure(args.cli.resolve(), root, size, args.runs, shared)
