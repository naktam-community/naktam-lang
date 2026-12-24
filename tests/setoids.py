"""Check the M6 setoid and respectful-map library experiment."""
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

from mathlib import check

HERE = Path(__file__).resolve().with_name('setoids')
POSITIVE = ('Setoid.nk', 'Respectful.nk', 'Map.nk', 'Concrete.nk', 'Client.nk')


def run(tmp, name, source, expected=()):
    path = tmp / name
    if source is not None:
        path.write_text(source + '\n')
    for flags in ((), ('--reduced',)):
        result = check(path, *flags)
        ok = result.returncode == int(bool(expected)) and all(
            text.encode() in result.stderr for text in expected)
        if not ok:
            raise SystemExit(f'{name} {flags}: expected {expected or "success"}\n'
                             + result.stderr.decode(errors='replace'))
    status = f'rejected ({len(result.stderr)} bytes)' if expected else 'accepted'
    print(name, status)


with TemporaryDirectory() as directory:
    tmp = Path(directory)
    for name in POSITIVE:
        copyfile(HERE / name, tmp / name)
    for name in POSITIVE:
        run(tmp, name, None)

    run(tmp, 'BadMap.nk', '''!{ M = "Map.nk", C = "Concrete.nk", N = "Std/Nat.nk" }
bad : M.Map C.ParitySetoid C.BoolSetoid
bad = M.make C.ParitySetoid C.BoolSetoid N.isZero C.parityObservation''',
        ('Type mismatch', 'isZero'))
    run(tmp, 'WrongEvidence.nk', '''!{ M = "Map.nk", C = "Concrete.nk", N = "Std/Nat.nk" }
bad : M.Map C.ParitySetoid C.BoolSetoid
bad = M.make C.ParitySetoid C.BoolSetoid N.even C.notRespectful''',
        ('Type mismatch', 'notRespectful'))
