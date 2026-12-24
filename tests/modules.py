"""End-to-end Build acceptance: no Nix expressions or host realization loop."""
import ctypes
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / 'target/debug/naktam'
PROJECT = ROOT / 'examples/modules'
CLIENT = Path(os.environ.get('NAKTAM_RPC_CLIENT') or Path(shutil.which('nix')).resolve())
CC = Path(shutil.which('gcc')).parent.parent
BASH = Path(shutil.which('bash')).resolve().parent.parent


def run(tmp):
    # A provisioned private store can be reused on runners whose daemon is
    # older than the local-store Nix client. Never modify daemon settings.
    store = Path(os.environ.get('NAKTAM_TEST_STORE', tmp / 'store'))
    if 'NAKTAM_TEST_STORE' not in os.environ:
        subprocess.run(['nix', 'copy', '--to', store, CC, BASH, CLIENT.parent.parent], check=True)
    config = f'''store = {store}
extra-experimental-features = nix-command ca-derivations dynamic-derivations
extra-system-features = builder-rpc-v0
substituters =
allow-import-from-derivation = false'''
    env = dict(os.environ, NIX_CONFIG=config, NAKTAM_RPC_CLIENT=str(CLIENT))

    def call(*args):
        return subprocess.check_output(args, cwd=tmp, env=env, text=True).strip()

    def write_pins(path, bindings):
        path.write_text('# naktam.lock v2\n' + '\n'.join(bindings) + '\n')
        return path

    def artifact(path):
        path = store / path.lstrip('/')
        while path.is_symlink():
            path = store / os.readlink(path).lstrip('/')
        return path

    def show(drv):
        return json.loads(call('nix', 'derivation', 'show', drv))['derivations'][Path(drv).name]

    def edges(drv):
        return {k: v['outputs'] for k, v in show(drv)['inputs']['drvs'].items()}

    sources = call('nix', 'store', 'add', PROJECT / 'src')
    modules = tmp / 'modules.txt'
    forward = tmp / 'forward.nk'
    forward.write_text('main : Objects -> Build Objects\nmain = pure\n')
    fixtures = ROOT / 'tests/build'

    def save(name, data):
        src = tmp / name
        src.write_bytes(data)
        pin = 'store:' + call('nix', 'store', 'add', src)
        call(CLI, 'add', fixtures / 'snapshot.nk', 'source=' + pin, '--manifest', 'targets.lock')
        manifest = artifact(call(CLI, 'build', forward, '--inputs', 'targets.lock', '--output', 'manifest'))
        exports = json.loads(call(CLI, 'add', forward, '--inputs', manifest))
        assert exports['source'] == pin
        producer = exports['default']
        assert producer.startswith('drv:') and producer.endswith('.drv^out')
        writer = show(producer[4:-4])
        assert writer['inputs'] == {'drvs': {}, 'srcs': [Path(writer['builder']).name]}
        assert not writer['args'] and writer['env']['passAsFile'] == 'naktamData'
        build = [CLI, 'build', forward, '--inputs', manifest]
        output = call(*build)
        assert artifact(output).read_bytes() == data
        # Contextual text must keep the new writer's selection visible to
        # the store, which substitutes the output path only at realization.
        assert edges(exports['label'][4:-4]) == {Path(producer[4:-4]).name: ['out']}
        assert artifact(call(*build, '--output', 'label')).read_text() == 'snapshot:' + output
        return producer

    save('empty', b'')
    save('small', b'\0\xff\x80\0')
    # Hex-encoded this exceeds Linux's usual aggregate execve argument limit.
    large = bytes(range(256)) * 4608
    saved = save('first', large)
    assert save('second', large) == saved
    assert save('first', large[:-1] + b'\0') != saved
    print('binary snapshots: empty, invalid UTF-8, large and changed bytes', flush=True)

    copy = tmp / 'copy.nk'
    copy.write_text('main = p => bind (store (readText p.manifest)) (r => pure { default = refStore r })\n')
    static = [PROJECT / 'static.nk', f'cc=store:{CC}', f'sources=store:{sources}']
    graph = json.loads(call(CLI, 'graph', *static))
    assert 'deferred' not in graph and len(graph['nodes']) == 5
    known = json.loads(call(CLI, 'add', *static))
    reference = ctypes.CDLL(str(artifact(call(CLI, 'build', *static))))
    for key in 'ABC':
        assert getattr(reference, 'module_' + key)() == ord(key)

    # Separate inputs, not multiple selections on a changed source tree.
    files = [PROJECT / 'files.nk', f'cc=store:{CC}']
    for key in 'ABC':
        path = call('nix', 'store', 'add', PROJECT / 'src' / (key + '.c'))
        files.append(f'{key.lower()}=store:{path}')
    old = write_pins(tmp / 'original.lock', files[1:])
    before = json.loads(call(CLI, 'add', *files))
    original = files[1:]
    changed = tmp / 'B.c'
    changed.write_text('int module_B(void) { return 123; }')
    files[3] = 'b=store:' + call('nix', 'store', 'add', changed)
    after = json.loads(call(CLI, 'add', *files))
    new = write_pins(tmp / 'modified.lock', files[1:])
    review = json.loads(call(CLI, 'diff', files[0], files[0], '--left-inputs', old,
                             '--right-inputs', new, '--json'))
    assert set(review['inputs']) == {'b'}
    changed_keys = {k for k in before if before[k] != after[k]}
    assert changed_keys == {'object-B', 'default'}
    assert before.keys() == after.keys() == review['exports'].keys()
    assert {k for k, v in review['exports'].items() if v['status'] != 'unchanged'} == changed_keys
    assert review['exports']['default']['path'] == ['object-B', 'input b']
    assert ctypes.CDLL(str(artifact(call(CLI, 'build', *files)))).module_B() == 123

    # Hand the same client two different layouts without translating the
    # manifest or evaluating a Nix expression. Only B's implementation changes.
    client = call('nix', 'store', 'add', PROJECT / 'client.c')
    # Only the shared declaration accompanies the client, not the providers.
    shutil.copy(PROJECT / 'Library.nk', tmp)
    shutil.copy(PROJECT / 'client.nk', tmp)
    for policy, header_key in [('split', 'dev'), ('independent', 'out')]:
        previous = None
        for pins, objects, expected in [(original, before, 198), (files[1:], after, 255)]:
            provider = [PROJECT / f'{policy}.nk', *pins, f'client=store:{client}']
            if policy == 'split':
                provider.append(f'shell=store:{BASH}')
            api = json.loads(call(CLI, 'add', *provider, '--manifest', 'library.lock'))
            assert api['cc'] == f'store:{CC}' and api['client'] == f'store:{client}'
            header, key = api['headers'].removeprefix('drv:').split('^')
            runtime, out = api['runtime'].removeprefix('drv:').split('^')
            assert key == header_key and out == 'out'
            assert (header == runtime) == (policy == 'split')
            assert edges(runtime) == {Path(objects['object-' + k]).name: ['out'] for k in 'ABC'}
            if policy == 'independent':
                assert runtime == objects['default']

            consumer = [tmp / 'client.nk', '--inputs', 'library.lock']
            app = json.loads(call(CLI, 'add', *consumer))
            assert edges(app['object']) == {Path(header).name: [key]}
            assert edges(app['default']) == {Path(runtime).name: ['out'], Path(app['object']).name: ['out']}
            # Execute in the private store, where the ELF's runtime path resolves.
            result = subprocess.run([CLI, 'build', *consumer, '--output', 'run'], cwd=tmp,
                                    env=env, text=True, capture_output=True)
            assert result.returncode == 0, result.stderr
            assert artifact(result.stdout.strip()).read_text() == f'{expected}\n'
            select = [CLI, 'build', forward, '--inputs', 'library.lock', '--output']
            dev = call(*select, 'headers')
            assert artifact(dev).read_text() == ''.join(f'int module_{k}(void);\n' for k in 'ABC')
            exe = call(CLI, 'build', *consumer)
            closure = call('nix', 'path-info', '--recursive', exe).splitlines()
            assert call(*select, 'runtime') in closure and dev not in closure
            if previous:
                old_api, old_app = previous
                assert api['runtime'] != old_api['runtime'] and app['default'] != old_app['default']
                assert (api['headers'] == old_api['headers']) == (policy == 'independent')
                assert (app['object'] == old_app['object']) == (policy == 'independent')
                if 'NAKTAM_TEST_STORE' not in os.environ:
                    built = {line.split("'")[1] for line in result.stderr.splitlines()
                             if line.startswith("building '")}
                    assert app['default'] in built, result.stderr
                    assert (app['object'] in built) == (policy == 'split'), result.stderr
            previous = api, app
            print('module client:', policy, expected, flush=True)

    # General generator registration must need only the explicit RPC client,
    # never a compiler, linker, ldd or source dependency at realization.
    only_nix = tmp / 'bin'
    only_nix.mkdir()
    (only_nix / 'nix').symlink_to(CLIENT)
    restricted = dict(env, PATH=str(only_nix), NAKTAM_IMAGE_CACHE='0')
    previous = None
    for names in ('ABC', 'AC'):
        modules.write_text('\n'.join(names) + '\n')
        src = call('nix', 'store', 'add', modules)
        project = [PROJECT / 'main.nk', f'cc=store:{CC}', f'sources=store:{sources}', f'modules=store:{src}']
        graph = json.loads(call(CLI, 'graph', *project))
        assert graph['deferred']['ReadBytes']['Selected']['drv'] == {'Node': 0}
        assert graph['outputs'] == {} and len(graph['nodes']) == 1
        pins = write_pins(tmp / f'{names}.lock', project[1:])
        if previous:
            review = json.loads(call(CLI, 'diff', project[0], project[0], '--left-inputs',
                                     tmp / 'ABC.lock', '--right-inputs', pins, '--json'))
            assert set(review['inputs']) == {'modules'}
            assert review['deferred']['exports'] == 'unresolved' and not review['exports']
            assert review['deferred']['frontier']['status'] == 'transitively_affected'
        # This is the sole realization request needed for the library.
        linked = artifact(call(CLI, 'build', *project))
        library = ctypes.CDLL(str(linked))
        for letter in 'ABC':
            symbol = getattr(library, 'module_' + letter, None)
            assert (symbol() if symbol else None) == (ord(letter) if letter in names else None)

        # Independently exercise manifest registration, recursive v3 paths,
        # direct selection and using a generated artifact as a dependency.
        targets = json.loads(subprocess.check_output([CLI, 'add', *project, '--manifest', 'targets.lock'],
            cwd=tmp, env=restricted))
        target = targets['manifest'].removeprefix('drv:')
        assert target.endswith('.drv^out^out')
        generator = show(target.split('^')[0])
        assert generator['env']['naktamClient'] == str(CLIENT)
        assert 'naktamLibraries' not in generator['env']
        assert artifact(generator['builder']).read_bytes().startswith(b'\x7fELF')
        assert json.loads(call(CLI, 'add', forward, '--inputs', 'targets.lock')) == targets
        manifest = artifact(call(CLI, 'build', copy, '--inputs', 'targets.lock'))
        exports = json.loads(call(CLI, 'add', forward, '--inputs', manifest))
        assert set(exports) == {'index', 'default', *('object-' + k for k in names)}
        assert exports['index'].endswith('.drv^out')
        assert artifact(call(CLI, 'build', forward, '--inputs', manifest)) == linked
        objects = {k: exports['object-' + k] for k in names}
        deps = show(exports['default'])['inputs']['drvs']
        assert set(deps) == {Path(path).name for path in objects.values()}
        if names == 'ABC':
            assert objects == {k: known['object-' + k] for k in names}
            assert deps == show(known['default'])['inputs']['drvs']
        for k, path in objects.items():
            assert show(path)['name'] == 'compile-' + k
            assert deps[Path(path).name]['outputs'] == ['out']
            if previous:
                assert previous['object-' + k] == path
        if previous:
            assert all(previous[k] != exports[k] for k in ('index', 'default'))
        previous = exports
        print('module discovery:', names, linked.name, flush=True)

    # A runtime-generated read must use the named edge, not out. The
    # second case allocates and loads a new Ref inside a pending bind.
    call(CLI, 'native', fixtures / 'dual.nk', '--output', 'dual')
    builder = call('nix', 'store', 'add', tmp / 'dual')
    modules.write_text('pair')
    src = call('nix', 'store', 'add', modules)
    for name, expected, extra in [('named', 'header:B', [f'builder=store:{builder}']),
                                  ('nested', 'pairpair', [])]:
        result = call(CLI, 'build', fixtures / f'{name}.nk', f'input=store:{src}', *extra)
        assert artifact(result).read_text() == expected
        print('dynamic continuation:', name, expected, flush=True)

    # Use a fresh input so the first run cannot hit cached effects. The
    # second result depends on the first; the generator restarts twice.
    modules.write_text(tmp.name)
    src = call('nix', 'store', 'add', modules)
    effects = subprocess.run([CLI, 'build', fixtures / 'effects.nk', f'input=store:{src}',
                              f'shell=store:{BASH}'], cwd=tmp,
                             env=env, text=True, capture_output=True)
    assert effects.returncode == 0, effects.stderr
    assert artifact(effects.stdout.strip()).read_text() == '!!' + tmp.name
    for name in ('first-effect', 'second-effect'):
        assert sum(line.startswith('building ') and f'-{name}.drv' in line
                   for line in effects.stderr.splitlines()) == 1, effects.stderr

    for malformed in ('', 'A\nA', 'A\n\nB', '../invalid\n', '-flag', 'é'):
        modules.write_text(malformed)
        bad = call('nix', 'store', 'add', modules)
        project[-1] = f'modules=store:{bad}'
        failed = subprocess.run([CLI, 'build', *project], cwd=tmp, env=env, capture_output=True, text=True)
        assert failed.returncode and 'invalid module list' in failed.stderr, failed.stderr


with TemporaryDirectory() as directory:
    run(Path(directory))
