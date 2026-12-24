"""Check constructive multiplicative apartness laws for rationals."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from m17 import LIBRARIES
from mathlib import CLI, replay

HERE = Path(__file__).resolve().with_name('m19')
LIBRARIES = (*LIBRARIES, '--library', f'M18={HERE.parent / "m18"}')


def run():
    replay(HERE / 'Multiplicative.nk', libraries=LIBRARIES)
    replay(HERE / 'Rational.nk', libraries=LIBRARIES)
    replay(HERE / 'Client.nk', libraries=LIBRARIES)
    replay(HERE / 'RawRoundTrip.nk', ('cannot establish evidence',), libraries=LIBRARIES)
    replay(HERE / 'ZeroFactor.nk', ('Type mismatch',), libraries=LIBRARIES)
    result = subprocess.run([CLI, 'eval', 'Client.nk', *LIBRARIES], cwd=HERE,
                            check=True, capture_output=True, text=True)
    expected = '[True, True, False, False, True, True]\n'
    if result.stdout != expected:
        raise SystemExit(f'M19 client results: expected {expected!r}, got {result.stdout!r}')
    print('Client eval', result.stdout.strip())


if __name__ == '__main__':
    run()
