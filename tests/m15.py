"""Check the raw equality boundary of noncanonical rational representatives."""
from pathlib import Path
from tempfile import TemporaryDirectory

from mathlib import replay, CLI
import subprocess

HERE = Path(__file__).resolve().with_name('m15')
LIBRARIES = ('--library', f'Setoids={HERE.parent / "setoids"}',
             '--library', f'Numbers={HERE.parent / "m10"}')


def run():
    replay(HERE / 'Boundary.nk', libraries=LIBRARIES)
    result = subprocess.run([CLI, 'eval', 'Boundary.nk', *LIBRARIES], cwd=HERE,
                            check=True, capture_output=True, text=True)
    if result.stdout != 'True\n':
        raise SystemExit(f'M15 setoid decision: expected True, got {result.stdout!r}')
    print('Boundary eval', result.stdout.strip())

    bad = '''!{ Q = "Numbers/Rational.nk", Z = "Numbers/Integer.nk" }
half : Q.Rat
half = Q.Frac (Z.Diff 1 0) 2 Refl
twoFourths : Q.Rat
twoFourths = Q.Frac (Z.Diff 2 0) 4 Refl
rawEquality : half === twoFourths
rawEquality = Refl
'''
    with TemporaryDirectory() as directory:
        path = Path(directory) / 'RawFractionEquality.nk'
        path.write_text(bad)
        replay(path, ('cannot establish evidence',), libraries=LIBRARIES)


if __name__ == '__main__':
    run()
