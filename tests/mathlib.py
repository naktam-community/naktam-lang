"""Reproduce the research probes, optionally measuring an external Mathlib checkout."""
import argparse
import os
from pathlib import Path
import re
import resource
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parents[1]
CLI = Path(os.environ.get('NAKTAM', ROOT / 'target/debug/naktam')).resolve()
DEC = r'''Void : Prop
Void = (p : Prop) -> p
Dec : Prop -> Type
Dec ::= p => { Yes : p -> Dec p; No : (p -> Void) -> Dec p; }
stable : (p : Prop) -> Dec p -> ((p -> Void) -> Void) -> p
'''
OPS = '''Ops : Type -> Type
Ops = a => { inv : a -> a }
inverse : @{a : Type} -> Ops a -> a -> a
inverse = g => x => g.inv x
'''
EXISTS = '''Exists : @{a : Type} -> (a -> Prop) -> Prop
Exists = p => (r : Prop) -> ((x : a) -> p x -> r) -> r
exists : @{a : Type} -> @{p : a -> Prop} -> (x : a) -> p x -> Exists p
exists = x => h => r => k => k x h
existsElim : @{a : Type} -> @{p : a -> Prop} -> @{q : Prop}
          -> Exists p -> ((x : a) -> p x -> q) -> q
existsElim = e => k => e q k
{ Exists, exists, existsElim }
'''


def probes():
    # None requires success. For rejections check the reason, not just the exit code.
    yield 'R01', DEC + r'stable = p => \{ Yes h => nn => h; No nh => nn => nn nh p; }', None
    yield 'R02', DEC + r'stable = p => d => nn => (\{ Yes h => h; No nh => nn nh p; }) d', None
    yield 'R03', DEC + r'''stable = p => d => nn => {
  f : Dec p -> p = \{ Yes h => h; No nh => nn nh p; };
  f d
}''', None
    yield 'R04', '''Both : Type -> Type
Both = a => Sigma a (x => a)
unwrap : @{a : Type} -> Both a -> Sigma a (x => a)
unwrap = pair => pair''', None
    yield 'R05', OPS + '''law : @{a : Type} -> (g : Ops a) -> (x : a) -> inverse g x === g.inv x
law = g => x => Refl''', None
    yield 'R06', '''!{ G = "Ops.nk" }
law : @{a : Type} -> (g : G.Ops a) -> (x : a) -> G.inverse g x === g.inv x
law = g => x => Refl''', None
    yield 'R07', '''empty : @{a : Type} -> List a
empty = []
values : List Nat
values = empty''', None
    intro = '''!{ L = "Logic.nk" }
example : L.Exists @{Nat} (n => n === 3)
example = L.exists '''
    elim = '''!{ L = "Logic.nk" }
example : @{a : Type} -> @{p : a -> Prop} -> @{q : Prop}
       -> L.Exists p -> ((x : a) -> p x -> q) -> q
example = e => k => L.existsElim '''
    # Paired M2 reproducers: require the explicit controls to keep checking.
    yield 'R07-intro-explicit', intro + '@{Nat} @{n => n === 3} 3 Refl', None
    yield 'R07-intro-inferred', intro + '3 Refl', None
    yield 'R07-elim-explicit', elim + '@{a} @{p} @{q} e k', None
    yield 'R07-elim-inferred', elim + 'e k', None
    yield 'R08', '''eta : (a : Type) -> (u : a -> Prop) -> (o : (a -> Prop) -> Prop)
    -> o u -> o (x => u x)
eta = a => u => o => h => h''', 'Type mismatch'
    yield 'R09', '''Group : Type -> Type
Group = a => { one : a, law : one === one }''', 'Unknown identifier `one`'
    yield 'R10', 'Cat : Type\nCat = { obj : Type }', 'record fields must have small types'
    yield 'R11', '''irrelevant : (p : Prop) -> (x : p) -> (y : p) -> x === y
irrelevant = p => x => y => Refl''', 'cannot establish evidence'
    yield 'R12', OPS + '''first : Ops Nat
first = { inv = x => x }
second : Ops Nat
second = { inv = x => 0 }
choose : ?{o : Ops Nat} -> Nat
choose = o.inv 1
main = choose''', 'ambiguous implementation'
    for name, width in [('R13', 256), ('R13-wide', 1024)]:
        fields = ', '.join(f'f{i} : Nat' for i in range(width))
        yield name, f'bad : (r : {{ {fields} }}) -> Nat\nbad = r => r', 'Type mismatch'


def check(path, *flags):
    return subprocess.run([CLI, 'check', *flags, path.name], cwd=path.parent, capture_output=True)


def replay(path, expected=(), *, libraries=()):
    for flags in ((), ('--reduced',)):
        result = check(path, *flags, *libraries)
        if result.returncode != int(bool(expected)) or not all(
                text.encode() in result.stderr for text in expected):
            raise SystemExit(f'{path.name} {flags}: expected {expected or "success"}\n'
                             + result.stderr.decode(errors='replace'))
    print(path.stem, f'rejected ({len(result.stderr)} bytes)' if expected else 'accepted')


def measure_reduced(path, *flags):
    # wait4 reports just this child, not the largest compiler run so far.
    start = time.perf_counter()
    pid = os.posix_spawn(CLI, [CLI, 'check', '--reduced', *flags, path], os.environ)
    _, status, usage = os.wait4(pid, 0)
    if os.waitstatus_to_exitcode(status):
        raise SystemExit(f'{path.name} failed reduced replay')
    return (time.perf_counter() - start) * 1000, usage.ru_maxrss


def benchmark(directory, modules, runs, *, libraries=()):
    print('module hidden-apps fst snd proof-fields proof-projections median-ms peak-KiB')
    for name in modules:
        path = directory / f'{name}.nk'
        source = re.sub(r'--.*', '', path.read_text())
        counts = [len(re.findall(pattern, source)) for pattern in (
            r'@\{[^{}:]*\}(?!\s*=>)', r'\bfst\b', r'\bsnd\b', r'\{\s*proof\s*=', r'\.proof\b')]
        times, peaks = zip(*(measure_reduced(path, *libraries) for _ in range(runs)))
        print(name, *counts, f'{median(times):.1f}', max(peaks))


def run_probes(directory, baseline):
    (directory / 'Ops.nk').write_text(OPS + '{ Ops, inverse }\n')
    (directory / 'Logic.nk').write_text(EXISTS)
    failures = []
    for name, source, expected in probes():
        if baseline and name in ('R02', 'R03'):
            expected = 'residual pattern in reduced replay'
        if baseline and name in ('R07-intro-inferred', 'R07-elim-inferred'):
            expected = 'Type mismatch'
        path = directory / (name + '.nk')
        path.write_text(source + '\n')
        result = check(path)
        ok = result.returncode == 0 if expected is None else (
            result.returncode == 1 and expected.encode() in result.stderr)
        if not baseline and name == 'R13-wide':
            verbose = check(path, '--verbose')
            ok = (ok and len(result.stderr) <= 8192 and b'1024 fields' in result.stderr
                  and b'bad = r => r' in result.stderr and verbose.returncode == 1
                  and b'f1023 : Nat' in verbose.stderr and b'f999 : Nat' in verbose.stderr)
        status = 'accepted' if not result.returncode else f'rejected ({len(result.stderr)} bytes)'
        print(name, status)
        if not ok:
            failures.append(name)
            print('expected:', expected or 'success', result.stderr[:500].decode(errors='replace'))
        if name.startswith(('R01', 'R02', 'R03', 'R07-')) and expected is None:
            reduced = check(path, '--reduced')
            if reduced.returncode:
                failures.append(name + ' --reduced')
                print(reduced.stderr[:500].decode(errors='replace'))
    return failures


def measure(library):
    # Mirror the module list and order used by the external project's check.sh.
    modules = ('Logic NatTheory GroupTheory GroupHom RingTheory Apartness FieldTheory '
               'OrderTheory LatticeTheory SetTheory CategoryTheory Topology Examples').split()
    sources = []
    failures = []
    total = 0
    for name in modules:
        path = library / (name + '.nk')
        sources.append(re.sub(r'--.*', '', path.read_text()))
        start = time.perf_counter()
        result = check(path)
        elapsed = time.perf_counter() - start
        total += elapsed
        print(name, 'failed' if result.returncode else 'ok', f'{elapsed:.3f}s')
        if result.returncode:
            failures.append(name)
            print(result.stderr[:500].decode(errors='replace'))
    print(f'total {total:.3f}s, peak child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB (Linux)')
    source = '\n'.join(sources)
    # This corpus uses flat hidden arguments. Exclude annotated binders and lambdas.
    print('hidden applications', len(re.findall(r'@\{[^{}:]*\}(?!\s*=>)', source)))
    for pattern in (r'@\{', r'\bfst\b', r'\bsnd\b', r'\.proof\b', r'\{\s*proof\s*='):
        print(pattern, len(re.findall(pattern, source)))
    return failures


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline', action='store_true', help='expect the 08b3471 failures')
    parser.add_argument('--library', type=Path, help='optional naktam-mathlib directory')
    args = parser.parse_args()
    failed = measure(args.library) if args.library else []
    with TemporaryDirectory() as tmp:
        failed.extend(run_probes(Path(tmp), args.baseline))
    if failed:
        raise SystemExit('unexpected results: ' + ', '.join(failed))
