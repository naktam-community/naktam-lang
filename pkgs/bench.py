#!/usr/bin/env python3
"""Exercise the port against the nixpkgs revision in the repository's flake.lock."""

import argparse
import bz2
import gettext
import gzip
import json
from pathlib import Path
from statistics import median
import subprocess
import tarfile
from tempfile import TemporaryDirectory
from time import perf_counter


HERE = Path(__file__).resolve().parent
EVAL = ['nix', 'eval', '--offline', '--impure', '--json', '--expr']
BUILD = ['nix', 'build', '--no-link', '--max-jobs', '4', '--cores', '3']


def run(command, cwd=HERE, *, stdin=None):
    return subprocess.check_output(command, cwd=cwd, text=True, input=stdin)


def measure(label, command, runs, cwd=HERE, *, stdin=None):
    samples = []
    for _ in range(runs):
        start = perf_counter()
        run(command, cwd, stdin=stdin)
        samples.append(perf_counter() - start)
    print(f'{label:34} {median(samples):8.3f} s  (n={runs})', flush=True)


def compare_sources(direct, upstream, pins):
    # Nix gives equal store paths to equal flat pins with the same file name.
    # GitHub/GitLab recipes instead pin the unpacked tree. Check those after
    # realization, outside the timers, without building the upstream fetcher.
    data = json.loads(run(['nix', 'derivation', 'show', *direct.values()]))['derivations']
    deps = {'/nix/store/' + dep for d in data.values() for dep in d['inputs']['drvs']}
    inputs = json.loads(run(['nix', 'derivation', 'show', *sorted(deps)]))['derivations']
    trees = {}
    fetches = set()
    for name, drv in direct.items():
        recipe = data[Path(drv).name]
        src = recipe['env']['src']
        fetch, = (dep for dep in recipe['inputs']['drvs'] if inputs[dep]['env']['out'] == src)
        fetches.add(fetch)
        if inputs[fetch]['builder'] != 'builtin:fetchurl':
            raise SystemExit(f'{name}: expected a native source fetcher')
        pin = upstream[name]
        if pin['outputHashMode'] == 'recursive':
            trees[name] = ('/nix/store/' + fetch, src, pin['outputHash'])
        elif src != pin['path']:
            raise SystemExit(f'{name}: archive differs from the upstream fixed output')
    # Audit the runtime and each compiled builder, not just the final edges.
    bootstrap = {Path(drv).name for drv in pins.values()}
    runtime, = (key for key in inputs if key.endswith('-naktam-runtime.drv'))
    rt = inputs[runtime]
    if set(rt['inputs']['drvs']) != bootstrap or 'stdenv' in rt['env']:
        raise SystemExit('unexpected runtime bootstrap inputs')
    providers = json.loads(run(['nix', 'derivation', 'show', *pins.values()]))['derivations']
    roots = {k: providers[Path(d).name]['env']['out'] for k, d in pins.items()}
    if (rt['builder'] != roots['bash'] + '/bin/bash' or rt['env']['PATH'] != roots['filesystem'] + '/bin'
            or any(rt['env'][k] != roots[k] for k in ('compiler', 'linker', 'libc'))):
        raise SystemExit('unexpected runtime toolchain')
    tools = rt['args'][4:]
    split = tools.index('--checks')
    tools, helpers = tools[:split], tools[split + 1:]

    def manifest(groups):
        return sorted(f'{roots[key]}/bin/{name}' for key, names in groups.items() for name in names.split())

    if sorted(helpers) != manifest({
        'bash': 'bash', 'filesystem': 'cat cp date dd mkdir mv rm sort touch tr wc',
        'diffutils': 'cmp diff', 'checkGrep': 'grep',
    }):
        raise SystemExit(f'unexpected upstream check helpers: {helpers}')
    if sorted(tools) != manifest({
        'compiler': 'cc gcc c++', 'linker': 'ar strip ld', 'filesystem': 'mkdir',
        'diffutils': 'cmp', 'archive': 'tar', 'gzip': 'gzip', 'xz': 'xz', 'gawk': 'gawk',
    }):
        raise SystemExit(f'unexpected native tool manifest: {tools}')
    # Early tools must never see themselves or a later stage on PATH.
    seeds = ['bzip2', 'patchelf']
    programs = set()
    for name in direct:
        drv = data[Path(direct[name]).name]
        root = inputs[runtime]['env']['out']
        program, = (key for key in inputs if key.endswith(f'-{name}-builder.drv'))
        programs.add(program)
        if inputs[program]['builder'] != root + '/bin/materialize' or set(inputs[program]['inputs']['drvs']) != {runtime}:
            raise SystemExit(f'{name}: unexpected builder image inputs')
        expected = inputs[program]['env']['out']
        available = seeds[:seeds.index(name)] if name in seeds else seeds
        tool_bins = [data[Path(direct[k]).name]['env']['out'] + '/bin' for k in reversed(available)]
        expected_path = ':'.join([*tool_bins, root + '/tools'])
        edges = set(drv['inputs']['drvs']) & {Path(direct[k]).name for k in seeds}
        if edges != {Path(direct[k]).name for k in available}:
            raise SystemExit(f'{name}: incorrect bootstrap stage')
        if drv['env']['PATH'] != expected_path or drv['env']['SOURCE_DATE_EPOCH'] != '315532800':
            raise SystemExit(f'{name}: unexpected native build environment')
        for wrapper in ('CC', 'BINTOOLS'):
            if drv['env'][f'NIX_{wrapper}_WRAPPER_TARGET_HOST_x86_64_unknown_linux_gnu'] != '1':
                raise SystemExit(f'{name}: missing host marker for {wrapper}')
        # m4 embeds its syscmd shell in the generated header, not its build PATH.
        allowed = {Path(pins['bash']).name} if name == 'gnum4' else set()
        if drv['builder'] != expected or set(drv['inputs']['drvs']) & bootstrap != allowed:
            raise SystemExit(f'{name}: unexpected native builder or direct pins')
    ed = data[Path(direct['ed']).name]
    lzip = data[Path(direct['lzip']).name]
    if (Path(direct['lzip']).name not in ed['inputs']['drvs'] or
            '--use-compress-program=' + lzip['env']['out'] + '/bin/lzip' not in ed['args']):
        raise SystemExit('ed: missing native lzip extractor')
    for name, dep in [('ed', 'gnused'), ('libpng', 'zlib'), ('libvorbis', 'libogg')]:
        if Path(direct[dep]).name not in data[Path(direct[name]).name]['inputs']['drvs']:
            raise SystemExit(f'{name}: missing native {dep} dependency')
    external = {Path(dep).name for dep in deps} - set(data) - fetches - {runtime} - programs
    if external != {Path(pins['bash']).name}:
        raise SystemExit(f'unexpected external catalog dependencies: {sorted(external)}')
    return trees


def check_trees(trees):
    # A cached binary can outlive its source archive after garbage collection.
    if trees:
        run(BUILD + [drv + '^out' for drv, _, _ in trees.values()])
    for name, (_, path, expected) in trees.items():
        with TemporaryDirectory() as tmp, tarfile.open(path) as archive:
            archive.extractall(tmp, filter='data')
            root, = Path(tmp).iterdir()
            if run(['nix', 'hash', 'path', root]).strip() != expected:
                raise SystemExit(f'{name}: unpacked source differs from the upstream tree')


def check_consumers(packages, cmake_drv):
    # CMake is a consumer here, never a build input to the catalog.
    ogg = packages['libogg']
    cmake = Path(run(BUILD + ['--print-out-paths', cmake_drv + '^out']).strip()) / 'bin/cmake'
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'CMakeLists.txt').write_text('''cmake_minimum_required(VERSION 3.19)
project(consumer C)
find_package(Ogg 2 QUIET CONFIG PATHS "${PREFIX}" NO_DEFAULT_PATH)
if(Ogg_FOUND)
  message(FATAL_ERROR "incompatible Ogg version accepted")
endif()
find_package(Ogg 1.3...<2 REQUIRED CONFIG PATHS "${PREFIX}" NO_DEFAULT_PATH)
find_package(Ogg ${EXPECTED} EXACT REQUIRED CONFIG PATHS "${PREFIX}" NO_DEFAULT_PATH)
get_target_property(location Ogg::ogg IMPORTED_LOCATION_RELEASE)
if(NOT location STREQUAL "${PREFIX}/lib/libogg.so.0.8.6")
  message(FATAL_ERROR "unexpected Ogg library: ${location}")
endif()
find_package(xxHash 0.8 CONFIG REQUIRED PATHS "${XXHASH}" NO_DEFAULT_PATH)
find_package(libdeflate 1.0 CONFIG REQUIRED PATHS "${DEFLATE}" NO_DEFAULT_PATH)
add_custom_target(check_tool ALL COMMAND xxHash::xxhsum --version)
foreach(kind IN ITEMS static shared)
  add_executable(consumer_${kind} main.c)
  target_link_libraries(consumer_${kind} PRIVATE Ogg::ogg xxHash::xxhash libdeflate::libdeflate_${kind})
endforeach()
''')
        (root / 'main.c').write_text('''#include <ogg/ogg.h>
#include <xxhash.h>
#include <libdeflate.h>
#ifndef XXH_EXPORT
#error Missing xxHash interface definitions
#endif
int main(void) {
    ogg_sync_state state;
    struct libdeflate_compressor *c = libdeflate_alloc_compressor(6);
    if (!c) return 1;
    libdeflate_free_compressor(c);
    return XXH_versionNumber() != XXH_VERSION_NUMBER || ogg_sync_init(&state) || ogg_sync_clear(&state);
}
''')
        version = ogg.name.split('-libogg-')[1]
        run([cmake, '-S', '.', '-B', 'build', f'-DPREFIX={ogg}', f'-DEXPECTED={version}',
             f"-DXXHASH={packages['xxhash']}", f"-DDEFLATE={packages['libdeflate']}"], root)
        run([cmake, '--build', 'build'], root)
        for kind in ('static', 'shared'):
            run([root / f'build/consumer_{kind}'], root)


def check_dependent_libraries(packages):
    png, vorbis = packages['libpng'], packages['libvorbis']
    for pkg, stem, soname, dep in [(png, 'png16', '16', 'zlib'), (vorbis, 'vorbis', '0', 'libogg'),
                                   (vorbis, 'vorbisenc', '2', 'libvorbis'), (vorbis, 'vorbisfile', '3', 'libvorbis')]:
        elf = run(['readelf', '-d', pkg / f'lib/lib{stem}.so'])
        if f'[lib{stem}.so.{soname}]' not in elf or str(packages[dep] / 'lib') not in elf:
            raise SystemExit(f'{stem}: incorrect SONAME or runtime path')
        pc = 'libpng16' if pkg == png else stem
        metadata = (pkg / f'lib/pkgconfig/{pc}.pc').read_text()
        if f'prefix={pkg}' not in metadata or f'-l{stem}' not in metadata or '@' in metadata:
            raise SystemExit(f'{stem}: incorrect pkg-config metadata')
        archive = (pkg / f'lib/lib{stem}.la').read_text()
        if f"dlname='lib{stem}.so.{soname}'" not in archive or "dependency_libs=''" not in archive:
            raise SystemExit(f'{stem}: incorrect libtool metadata')
    if run([png / 'bin/libpng-config', '--prefix']).strip() != str(png):
        raise SystemExit('libpng: incorrect config script prefix')
    if 'PNG16_0' not in run(['readelf', '-V', png / 'lib/libpng.so']):
        raise SystemExit('libpng: missing exported symbol versions')
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'client.c').write_text('''#include <png.h>
#include <zlib.h>
#include <vorbis/vorbisenc.h>
#include <vorbis/vorbisfile.h>
int main(void) {
    if (PNG_ZLIB_VERNUM != ZLIB_VERNUM || png_access_version_number() != PNG_LIBPNG_VER) return 1;
    vorbis_info info;
    vorbis_info_init(&info);
    if (vorbis_encode_init_vbr(&info, 2, 44100, 0.4f)) return 2;
    vorbis_info_clear(&info);
    OggVorbis_File file;
    return ov_fopen("nonexistent.ogg", &file) == 0;
}
''')
        libs = [png, vorbis, packages['zlib'], packages['libogg']]
        run(['cc', 'client.c', '-o', 'client', *[f'-I{p}/include' for p in libs],
             *[f'-L{p}/lib' for p in libs], *[f'-Wl,-rpath,{p}/lib' for p in libs],
             '-lpng', '-lvorbisenc', '-lvorbisfile', '-lvorbis', '-lz', '-logg'], root)
        run([root / 'client'], root)


def smoke(cli, drvs, results, cmake_drv):
    paths = {r['drvPath']: Path(r['outputs']['out']) for r in results}
    packages = {name: paths[drv] for name, drv in drvs.items()}
    # Exercise demand-driven evaluation independently of the full graph. Never
    # replace a result link in the checkout, even on a failed comparison.
    with TemporaryDirectory() as tmp:
        for name, path in {'default': packages['hello'], **packages}.items():
            flags = [] if name == 'default' else ['--output', name]
            selected = run([cli, 'build', HERE / 'main.nk', *flags], tmp).strip()
            if selected != str(path) or (Path(tmp) / 'result').resolve() != path:
                raise SystemExit(f'{name}: selected build differs from the full catalog')
    # The compiler itself emits static PIE images. No C++ compiler, dynamic
    # loader or executable stack is needed to run a package builder.
    records = json.loads(run(['nix', 'derivation', 'show', *drvs.values()]))['derivations']
    builders = [record['builder'] for record in records.values() if record['builder'].endswith('-builder')]
    if len(builders) != len(drvs):
        raise SystemExit('missing native builder')
    # A cached package may outlive its build-time inputs after garbage collection.
    images = {dep for record in records.values() for dep in record['inputs']['drvs'] if dep.endswith('-builder.drv')}
    run(BUILD + ['/nix/store/' + drv + '^out' for drv in sorted(images)])
    for builder in builders:
        header = run(['readelf', '-W', '-h', '-l', builder])
        if ('DYN' not in header or 'INTERP' in header or 'DYNAMIC' in header or
                'GNU_STACK' not in header or 'RWE' in header):
            raise SystemExit(f'unexpected native ELF layout: {builder}')
    binaries = {
        'patchelf': 'patchelf', 'hello': 'hello', 'ed': 'ed', 'gnused': 'sed', 'gnum4': 'm4', 'tree': 'tree',
        'which': 'which', 'lzip': 'lzip', 'xxhash': 'xxhsum', 'libdeflate': 'libdeflate-gzip',
    }
    for name, binary in binaries.items():
        run([packages[name] / 'bin' / binary, '-V' if name == 'libdeflate' else '--version'])
    if run(['env', 'LC_ALL=C', packages['hello'] / 'bin/hello']).strip() != 'Hello, world!':
        raise SystemExit('unexpected greeting')
    for name, count in [('hello', 46), ('gnused', 42), ('gnum4', 27)]:
        domain = binaries[name]
        share = packages[name] / 'share'
        catalogs = list((share / 'locale').glob(f'*/LC_MESSAGES/{domain}.mo'))
        if len(catalogs) != count:
            raise SystemExit(f'{name}: unexpected catalog count')
        for catalog in catalogs:
            with catalog.open('rb') as stream:
                gettext.GNUTranslations(stream)
        if str(share / 'locale').encode() not in (packages[name] / 'bin' / domain).read_bytes():
            raise SystemExit(f'{name}: missing installed gettext prefix')
        for suffix in (['', '-1', '-2'] if name == 'gnum4' else ['']):
            if not (share / 'info' / f'{domain}.info{suffix}').stat().st_size:
                raise SystemExit(f'{name}: empty Info file')
        with gzip.open(share / f'man/man1/{domain}.1.gz', 'rt') as page:
            if '.SH SYNOPSIS' not in page.read():
                raise SystemExit(f'{name}: missing release manual')
    if run(['env', 'LC_ALL=C.UTF-8', packages['gnused'] / 'bin/sed', '-E', r's/(.)/\U\1/g'], stdin='éà\n') != 'ÉÀ\n':
        raise SystemExit('sed: failed multibyte substitution')
    if run([packages['gnum4'] / 'bin/m4'], stdin='esyscmd(printf hello) eval(6*7)\n') != 'hello 42\n':
        raise SystemExit('m4: failed macro or syscmd expansion')
    # A missing compiler-wrapper target marker silently disables hardening.
    for name, file in [('bzip2', 'bin/bzip2'), ('patchelf', 'bin/patchelf'),
                       ('hello', 'bin/hello'), ('gnused', 'bin/sed'), ('gnum4', 'bin/m4'),
                       ('tree', 'bin/tree'), ('which', 'bin/which'), ('lzip', 'bin/lzip'),
                       ('ed', 'bin/ed'), ('zlib', 'lib/libz.so'),
                       ('libogg', 'lib/libogg.so'), ('libpng', 'lib/libpng16.so'),
                       ('libpng', 'bin/pngfix'), ('libpng', 'bin/png-fix-itxt'),
                       ('libvorbis', 'lib/libvorbis.so'), ('libvorbis', 'lib/libvorbisenc.so'),
                       ('libvorbis', 'lib/libvorbisfile.so'),
                       ('xxhash', 'bin/xxhsum'), ('libdeflate', 'bin/libdeflate-gzip')]:
        elf = run(['readelf', '-l', '-d', packages[name] / file])
        if 'GNU_RELRO' not in elf or 'BIND_NOW' not in elf:
            raise SystemExit(f'{name}: missing ELF hardening')
    # Check both directions against an independent decoder, not just our own round trip.
    payload = b'naktam\x00bzip2 test\n' * 8192
    bz = packages['bzip2'] / 'bin/bzip2'
    if (bz2.decompress(subprocess.check_output([bz, '-c'], input=payload)) != payload or
            subprocess.check_output([bz, '-dc'], input=bz2.compress(payload)) != payload):
        raise SystemExit('bzip2: incompatible compression or extraction')
    elf = packages['patchelf'] / 'bin/patchelf'
    with TemporaryDirectory() as tmp:
        copy = Path(tmp) / 'hello'
        run([elf, '--set-rpath', '/unused', '--output', copy, packages['hello'] / 'bin/hello'])
        if run([elf, '--print-rpath', copy]).strip() != '/unused':
            raise SystemExit('patchelf: failed to replace RPATH')
        run([elf, '--shrink-rpath', copy])
        if run([elf, '--print-rpath', copy]).strip():
            raise SystemExit('patchelf: failed to shrink RPATH')
    payload = b'naktam\x00lzip test\n'
    lzip = packages['lzip'] / 'bin/lzip'
    compressed = subprocess.check_output([lzip, '-c'], input=payload)
    if subprocess.check_output([lzip, '-dc'], input=compressed) != payload:
        raise SystemExit('lzip: failed compression round trip')
    ed = packages['ed']
    if subprocess.check_output([ed / 'bin/ed', '-s'], input=b'a\nhello\n.\n1p\nQ\n') != b'hello\n':
        raise SystemExit('ed: unexpected editor output')
    if (ed / 'share/man/man1/red.1.gz').readlink() != Path('ed.1.gz'):
        raise SystemExit('ed: incorrect red manual link')
    run([ed / 'bin/red', '--version'])
    which = packages['which'] / 'bin/which'
    with TemporaryDirectory() as tmp:
        # A space in PATH is part of the directory, not an argument separator.
        dirs = [Path(tmp) / name for name in ('first match', 'not-executable', 'last')]
        for directory in dirs:
            directory.mkdir()
            file = directory / 'probe'
            file.touch(mode=0o644)
            if directory != dirs[1]:
                file.chmod(0o755)
        search = 'PATH=' + ':'.join(map(str, dirs))
        found = run(['env', search, which, '--all', 'probe']).splitlines()
        if found != [str(dirs[i] / 'probe') for i in (0, 2)]:
            raise SystemExit(f'which: unexpected executable search results: {found}')
    for name in ('which', 'lzip', 'ed'):
        for doc in (f'info/{name}.info', f'man/man1/{name}.1.gz'):
            if not (packages[name] / 'share' / doc).is_file():
                raise SystemExit(f'{name}: missing {doc}')
    tree_bin = packages['tree'] / 'bin'
    listing = json.loads(run([tree_bin / 'tree', '-J', '--noreport', tree_bin]))
    if listing[0]['contents'] != [{'type': 'file', 'name': 'tree'}]:
        raise SystemExit('tree did not list its own executable')
    with gzip.open(packages['tree'] / 'share/man/man1/tree.1.gz', 'rt') as page:
        if '.SH SYNOPSIS' not in page.read():
            raise SystemExit('tree installed an invalid manual')
    ogg = packages['libogg']
    if (ogg / 'lib/libogg.a').exists() or not (ogg / 'lib/libogg.so.0').samefile(ogg / 'lib/libogg.so'):
        raise SystemExit('unexpected Ogg linkage')
    if f'prefix={ogg}' not in (ogg / 'lib/pkgconfig/ogg.pc').read_text().splitlines():
        raise SystemExit('incorrect Ogg pkg-config prefix')
    for doc in ('index.html', 'libogg/index.html', 'rfc3533.txt'):
        if not (ogg / 'share/doc/ogg/html' / doc).is_file():
            raise SystemExit(f'missing Ogg documentation: {doc}')
    check_dependent_libraries(packages)
    check_consumers(packages, cmake_drv)
    programs = packages['libdeflate'] / 'bin'
    if not (programs / 'libdeflate-gzip').samefile(programs / 'libdeflate-gunzip'):
        raise SystemExit('gunzip is not an alias of gzip')
    with TemporaryDirectory() as tmp:
        sample = Path(tmp) / 'sample'
        payload = bytes(range(256)) * 32
        sample.write_bytes(payload)
        run([programs / 'libdeflate-gzip', sample], tmp)
        if sample.exists() or gzip.decompress(sample.with_suffix('.gz').read_bytes()) != payload:
            raise SystemExit('invalid gzip output')
        run([programs / 'libdeflate-gunzip', sample.with_suffix('.gz')], tmp)
        if sample.read_bytes() != payload:
            raise SystemExit('gzip round trip failed')
    refs = run(['nix-store', '-q', '--references', packages['libdeflate']]).splitlines()
    if str(packages['zlib']) in refs:
        raise SystemExit('test-only zlib leaked into installed libdeflate')
    zlib = packages['zlib']
    version = zlib.name.split('-zlib-')[1]
    shared = zlib / 'lib' / ('libz.so.' + version)
    for alias in ['libz.so', 'libz.so.1']:
        if (zlib / 'lib' / alias).readlink() != Path(shared.name):
            raise SystemExit(f'unexpected zlib link: {alias}')
    for file in ['lib/libz.a', 'include/zlib.h', 'include/zconf.h', 'share/man/man3/zlib.3.gz']:
        if not (zlib / file).is_file():
            raise SystemExit(f'missing zlib output: {file}')
    pc = (zlib / 'share/pkgconfig/zlib.pc').read_text().splitlines()
    if not {f'prefix={zlib}', f'Version: {version}', 'Libs: -lz'}.issubset(pc):
        raise SystemExit('unexpected zlib pkg-config metadata')
    for name, library in [('libpng', 'libpng'), ('libogg', 'libogg'), ('libvorbis', 'libvorbis'), ('zlib', 'libz')]:
        if not (packages[name] / 'lib' / (library + '.so')).is_file():
            raise SystemExit(f'missing shared library for {name}')
    for name, dep in [('libpng', 'zlib'), ('libvorbis', 'libogg')]:
        propagated = packages[name] / 'nix-support/propagated-build-inputs'
        if str(packages[dep]) not in propagated.read_text().split():
            raise SystemExit(f'{name} did not propagate the port of {dep}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cli', type=Path, default=HERE.parent / 'target/release/naktam')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--lock', action='store_true', help='regenerate the bootstrap lock only')
    mode.add_argument('--verify', action='store_true', help='check pins and wrapper parity without building')
    mode.add_argument('--rebuild', action='store_true', help='also force both sets to build from source')
    args = parser.parse_args()
    cli = args.cli.resolve()
    archive = json.loads(run(['nix', 'flake', 'archive', '--json', '--no-write-lock-file', '..']))
    source = archive['inputs']['nixpkgs']['path']
    # Resolve the flake once, not on every timed invocation.
    package_set = f'import {source} {{ system = "x86_64-linux"; config = {{}}; overlays = []; }}'
    prelude = f'let pkgs = {package_set}; inputs = import ./inputs.nix pkgs; in '
    prefix = prelude + 'builtins.mapAttrs (_: p: p.drvPath) '
    pins = json.loads(run(EVAL + [prefix + 'inputs']))
    if args.lock:
        run([cli, 'lock', *(f'{k}={v}' for k, v in pins.items())])
        return
    lock = (HERE / 'naktam.lock').read_text().splitlines()
    if lock != ['# naktam.lock v1', *(f'{k}={v}' for k, v in sorted(pins.items()))]:
        raise SystemExit('stale naktam.lock: review the recipes and run with --lock')

    add = [cli, 'add']
    direct = json.loads(run(add))
    native_inputs = [f'{key}={drv}' for key, drv in pins.items()]
    # Recompile all images even if the default entry already populated the cache.
    base = json.loads(run(['env', 'NAKTAM_IMAGE_CACHE=0', cli, 'add', 'base.nk', *native_inputs]))
    if base != direct:
        raise SystemExit('uncached base catalog differs from the full catalog')
    for name in ('tree', 'zlib'):
        standalone = json.loads(run([cli, 'add', name + '.nk', *native_inputs]))
        if standalone != {'default': direct[name]}:
            raise SystemExit(f'standalone {name} differs from the catalog')
    # The emitted catalog exceeds Linux's per-argument size limit.
    wrapper = prefix + '((' + run([cli, 'emit']) + ') inputs)'
    wrapped = [*EVAL[:-1], '--file', '-']
    if json.loads(run(wrapped, stdin=wrapper)) != direct:
        raise SystemExit('direct and emitted derivations differ')
    if direct.pop('default') != direct['hello']:
        raise SystemExit('default should alias hello')
    names = ' '.join(map(json.dumps, direct))
    selection = '''(pkgs.lib.genAttrs [ ''' + names + ''' ] (name:
      if name == "libpng" then pkgs.libpng.override { apngSupport = false; }
      else pkgs.${name}))'''
    upstream = EVAL + [prefix + selection]
    sources = 'builtins.mapAttrs (_: p: { path = p.src.outPath; inherit (p.src) outputHashMode outputHash; }) '
    trees = compare_sources(direct, json.loads(run(EVAL + [prelude + sources + selection])), pins)
    native = json.loads(run(upstream))
    for name, drv in direct.items():
        if drv == native[name] or drv.split('-', 1)[1] != native[name].split('-', 1)[1]:
            raise SystemExit(f'{name}: expected an independent build of the same version')
    print(f'{len(direct)} packages, {len(pins)} bootstrap inputs: '
          'lock, versions, '
          f'{len(direct) - len(trees)} flat sources and emitted derivations agree', flush=True)
    if args.verify:
        return

    port = [d + '^out' for d in direct.values()]
    original = [d + '^*' for d in native.values()]
    # Realize once before timing. --rebuild needs the build dependencies too,
    # even when all upstream binaries are already in the local store.
    results = json.loads(run(BUILD + ['--json', *port]))
    check_trees(trees)
    consumer_cmake = json.loads(run(EVAL + [prelude + 'pkgs.cmake.drvPath']))
    smoke(cli, direct, results, consumer_cmake)
    print(f'{len(trees)} unpacked sources match; selected builds and smoke tests passed', flush=True)
    run(BUILD + original)
    if args.rebuild:
        data = json.loads(run(['nix', 'derivation', 'show', *direct.values(), *native.values()]))
        deps = {'/nix/store/' + drv + '^' + ','.join(spec['outputs'])
                for d in data['derivations'].values() for drv, spec in d['inputs']['drvs'].items()}
        run(BUILD + sorted(deps))

    print(run(['nix', '--version']).strip(), '| wall time, median, 4 jobs × 3 cores')
    measure('Naktam check', [cli, 'check'], 5)
    with TemporaryDirectory() as cache:
        # Isolate the two caches: populate only the images before the empty-index add.
        fresh = ['env', f'XDG_CACHE_HOME={cache}']
        graph = [cli, 'graph']
        measure('Naktam graph, no image cache', [*fresh, 'NAKTAM_IMAGE_CACHE=0', *graph], 5)
        fresh.append('NAKTAM_IMAGE_CACHE=1')
        measure('Naktam graph, cold images', [*fresh, *graph], 1)
        if not (Path(cache) / 'naktam/images').is_dir():
            raise SystemExit('image cache unavailable for warm benchmark')
        measure('Naktam graph, warm images', [*fresh, *graph], 5)
        measure('Naktam add, empty index', [*fresh, *add], 1)
    measure('Naktam add, warm index', add, 5)
    measure('Nix eval emitted wrapper + inputs', wrapped, 5, stdin=wrapper)
    measure('Nix eval upstream drvPaths', upstream, 5)
    for label, targets in [('Naktam', port), ('upstream', original)]:
        measure(label + ' warm store, by drv', BUILD + ['--offline', *targets], 5)
    # Include CLI startup, evaluation, registration and the result symlink.
    # Use temporary working directories so existing result links are untouched.
    with TemporaryDirectory() as tmp:
        measure('Naktam warm build ed', [cli, 'build', HERE / 'main.nk', '--output', 'ed'], 5, tmp)
        measure('upstream warm build ed', ['nix', 'build', '--offline', '--impure', '--expr',
                                           f'({package_set}).ed'], 5, tmp)
    if args.rebuild:
        for label, targets in [('Naktam', port), ('upstream', original)]:
            measure(label + ' source rebuild, by drv', BUILD + ['--offline', '--rebuild', *targets], 1)


if __name__ == '__main__':
    main()
