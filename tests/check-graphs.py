#!/usr/bin/env python3
"""Compare fresh checks to overlapping batches, including failed edits and repairs."""
import argparse
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile


def generate(folder, index, rng):
    # Copies keep the linked module names while changing paths, definition
    # bodies, locations, order, direct visibility and the fresh-ID supply.
    project = folder / str(index)
    project.mkdir()

    def write(name, body):
        (project / f'{name}.nk').write_text(body + '\n')

    value = (index // 3) % 3
    bump = index % 5 == 0
    expr = 'n + 1' if bump else 'n'
    write('A', f'x : Nat\nx = {value}\n{{ x }}')
    write('B', '!{ A = "A.nk" }\ny : Nat\ny = A.x + A.x\n{ y }')
    write('C', f'id = (n : Nat) => {expr}\n{{ id }}')
    write('D', 'w = 1\n{ w }')
    write('E', 'Box ::= { Pack : Nat -> Box; }\nwrap : Nat -> Box\nwrap = n => Pack n\n{ Box, Pack, wrap }')
    write('F', '!{ E = "E.nk" }\nread : E.Box -> Nat\nread = \\{ E.Pack n => n; }\n{ read }')
    deps = list('BCEF' + ('A' if index % 2 else '') + ('D' if index % 3 else ''))
    rng.shuffle(deps)
    imports = ', '.join(f'{name} = "{name}.nk"' for name in deps)
    invalid = index % 4 == 1
    claim = 2 * value + int(bump) + int(invalid)
    write('Main', f'!{{ {imports} }}\nr = F.read (E.wrap (C.id B.y))\n'
                  f'valid : r === {claim}\nvalid = Refl\nmain = r')
    return f'{index}/Main.nk', invalid


def run(exe, folder):
    env = dict(os.environ, XDG_CACHE_HOME=str(folder / 'cache'), XDG_STATE_HOME=str(folder / 'state'))

    def check(*args):
        return subprocess.run([exe, 'check', *args], cwd=folder, env=env, capture_output=True, text=True)

    rng = random.Random(787411)
    expected = {}
    for i in range(36):
        path, invalid = generate(folder, i, rng)
        cold = check(path)
        if cold.returncode != int(invalid) or bool(cold.stderr) != invalid:
            raise SystemExit(f'Unexpected fresh result for {path}: {cold}')
        expected[path] = cold.stderr or None

    paths = [*expected, *reversed(expected)]
    for flags in [[], ['--reduced', '--cache']]:
        batch = check('--batch', *flags, *paths)
        rows = [json.loads(line) for line in batch.stdout.splitlines()]
        if batch.returncode != 1 or len(rows) != len(paths):
            raise SystemExit(f'Incomplete batch: {batch.stderr}')
        for row, path in zip(rows, paths, strict=True):
            if row['file'] != path or row['error'] != expected[path]:
                raise SystemExit(f'Different result for {path}: {row}; expected {expected[path]}')
        hits = [sum(row[key] or 0 for row in rows) for key in ('reused', 'kernel_reused')]
        if not all(hits):
            raise SystemExit('Did not exercise both reuse paths')
        print(f'{flags or "default"}: {len(rows)} results matched, {hits[0]} proposal and {hits[1]} kernel hits')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--naktam', type=Path, required=True)
    with tempfile.TemporaryDirectory() as tmp:
        run(parser.parse_args().naktam.resolve(strict=True), Path(tmp))
