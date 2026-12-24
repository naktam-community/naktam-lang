"""Replay the apartness laws for the M17 total rational operations."""
from pathlib import Path
import subprocess

from m17 import LIBRARIES
from mathlib import CLI, replay

HERE = Path(__file__).resolve().with_name('m18')


def run():
    replay(HERE / 'ApartLaws.nk', libraries=LIBRARIES)
    replay(HERE / 'Client.nk', libraries=LIBRARIES)
    result = subprocess.run([CLI, 'eval', 'Client.nk', *LIBRARIES], cwd=HERE,
                            check=True, capture_output=True, text=True)
    expected = '[True, True, True, False]\n'
    if result.stdout != expected:
        raise SystemExit(f'M18 client results: expected {expected!r}, got {result.stdout!r}')
    print('Client eval', result.stdout.strip())


if __name__ == '__main__':
    run()
