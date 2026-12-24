"""Check the relation-indexed total field package and rational clients."""
from pathlib import Path
import subprocess

from m20 import LIBRARIES
from mathlib import CLI, replay

HERE = Path(__file__).resolve().with_name('m21')
LIBRARIES = (*LIBRARIES, '--library', f'M21={HERE}')


def run():
    replay(HERE / 'Reciprocal.nk', libraries=LIBRARIES)
    replay(HERE / 'Field.nk', libraries=LIBRARIES)
    replay(HERE / 'Rational.nk', libraries=LIBRARIES)
    replay(HERE / 'Client.nk', libraries=LIBRARIES)
    replay(HERE / 'RawReciprocal.nk', ('cannot establish evidence',), libraries=LIBRARIES)
    replay(HERE / 'WrongOperation.nk', ('Type mismatch',), libraries=LIBRARIES)
    replay(HERE / 'ZeroRecovery.nk', ('Type mismatch',), libraries=LIBRARIES)
    replay(HERE / 'ProjectionReplay.nk', (
        'core check failed', 'in `direct`', 'direct = R.field.inverseRespect',
    ), libraries=LIBRARIES)
    replay(HERE / 'EndpointReplay.nk', (
        'Type mismatch', 'Reduction limit', 'specialized = broad',
    ), libraries=LIBRARIES)
    result = subprocess.run([CLI, 'eval', 'Client.nk', *LIBRARIES], cwd=HERE,
                            check=True, capture_output=True, text=True)
    expected = '[True, True, True, True, True, True, True, True, False]\n'
    if result.stdout != expected:
        raise SystemExit(f'M21 client results: expected {expected!r}, got {result.stdout!r}')
    print('Client eval', result.stdout.strip())


if __name__ == '__main__':
    run()
