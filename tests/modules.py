"""End-to-end Build acceptance: no Nix expressions or host realization loop."""
import ctypes
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from forward import forward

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
    fixtures = ROOT / 'tests/build'

    def save(name, data):
        src = tmp / name
        src.write_bytes(data)
        pin = 'store:' + call('nix', 'store', 'add', src)
        call(CLI, 'add', fixtures / 'snapshot.nk', 'source=' + pin, '--manifest', 'targets.lock')
        manifest = artifact(call(CLI, 'build', *forward(tmp, 'targets.lock'), '--output', 'manifest'))
        exports = json.loads(call(CLI, 'add', *forward(tmp, manifest)))
        assert exports['source'] == pin
        producer = exports['default']
        assert producer.startswith('drv:') and producer.endswith('.drv^out')
        writer = show(producer[4:-4])
        assert writer['inputs'] == {'drvs': {}, 'srcs': [Path(writer['builder']).name]}
        assert not writer['args'] and writer['env']['passAsFile'] == 'naktamData'
        build = [CLI, 'build', *forward(tmp, manifest)]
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

    # A member is read from the tree, never exported as a synthetic Store.
    # Compare its writer with the byte-for-byte standalone file above.
    tree = tmp / 'members'
    sub = tree / 'include'
    sub.mkdir(parents=True)
    file = sub / 'data.bin'
    file.write_bytes(large)
    member = fixtures / 'member.nk'

    def tree_pin():
        return 'tree=store:' + call('nix', 'store', 'add', tree)

    pin = tree_pin()
    call(CLI, 'add', member, pin, '--manifest', 'targets.lock')
    path = call(CLI, 'build', *forward(tmp, 'targets.lock'), '--output', 'manifest')
    manifest = store / path.lstrip('/')
    assert not manifest.is_symlink()
    assert json.loads(call(CLI, 'add', *forward(tmp, manifest))) == {'default': saved}
    other = tmp / 'other.nk'
    other.write_text(member.read_text().replace('data.bin', 'absent.bin'))

    def reject_member(entry, reason, *args):
        result = subprocess.run([CLI, 'build', entry, tree_pin(), *args], cwd=tmp, env=env,
                                capture_output=True, text=True)
        assert result.returncode and reason in result.stderr, result.stderr

    reject_member(other, 'expected regular member file')
    # A name discovered after the first request must pass the same checks.
    dynamic = tmp / 'dynamic-member.nk'
    dynamic.write_text(member.read_text().replace('!{', '!{ filename : Object.StoreRef = "name",')
                       .replace('bytes <-', 'name <- readText (refStore filename); bytes <-')
                       .replace('["include", "data.bin"]', '[name]'))
    name = tmp / 'name'
    name.write_text('include/data.bin')
    reject_member(dynamic, 'invalid member component', 'name=store:' + call('nix', 'store', 'add', name))
    name.write_text('include')
    reject_member(dynamic, 'expected regular member file', 'name=store:' + call('nix', 'store', 'add', name))
    file.rename(sub / 'real')
    file.symlink_to('real')
    reject_member(member, 'expected regular member file')
    file.unlink()
    (sub / 'real').rename(file)
    sub.rename(tree / 'dir')
    sub.symlink_to('dir')
    reject_member(member, 'expected member directory')
    print('member: nested binary read, shared writer, missing file and symlink rejection', flush=True)

    copy = tmp / 'copy.nk'
    copy.write_text('!{ Object = "Std/Object.nk", manifest : Object.StoreRef = "manifest" } main = bind (store (readText (refStore manifest))) (r => pure { default = refStore r })\n')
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

    # Register the actual generator, not just its symbolic graph. Only a and
    # c are used; rebinding b or naming c before the read changes neither its
    # code nor its input edges. Changing c must still redirect the result.
    direct, bound = tmp / 'direct.nk', tmp / 'bound.nk'
    direct.write_text('!{ Object = "Std/Object.nk", a : Object.StoreRef = "a", c : Object.StoreRef = "c" } main = { _ <- readText (refStore a); pure { default = c } }\n')
    bound.write_text('!{ Object = "Std/Object.nk", a : Object.StoreRef = "a", c : Object.StoreRef = "c" } main = { alias = c; _ <- readText (refStore a); pure { default = alias } }\n')

    def register(entry, bindings):
        return json.loads(call(CLI, 'add', entry, '--inputs', bindings, '--manifest', 'projection.lock'))['manifest']

    def selected_objects():
        path = call(CLI, 'build', *forward(tmp, 'projection.lock'), '--output', 'manifest')
        return json.loads(call(CLI, 'add', *forward(tmp, artifact(path))))

    generator = register(direct, old)
    assert register(bound, old) == register(direct, new) == generator
    ports = dict(binding.split('=', 1) for binding in original)
    assert selected_objects() == {'default': ports['c']}
    ports['c'] = ports['b']
    redirected = write_pins(tmp / 'redirect.lock', [f'{k}={v}' for k, v in ports.items()])
    assert register(direct, redirected) != generator
    print('projection: inline and bound fields shared a generator across an unrelated edit', flush=True)

    # The selector names the one object that changed. Importing it should
    # not affect a generator until the continuation actually uses it.
    selector = tmp / 'selector.nk'
    selector.write_text('main = { r <- store (pure "b"); pure { default = refStore r } }\n')
    source = json.loads(call(CLI, 'add', selector))['default'].removesuffix('^out')

    def object_map(name, objects):
        pins = [f'{k.lower()}=drv:{objects["object-" + k]}' for k in 'ABC']
        return write_pins(tmp / name, [*pins, f'selector={source}'])

    first, second = object_map('first.lock', before), object_map('second.lock', after)
    lookup = tmp / 'lookup.nk'
    literal = r'''!{ Object = "Std/Object.nk", a : Object.ProducerRef = "a", b : Object.ProducerRef = "b", c : Object.ProducerRef = "c", selector : Object.ProducerRef = "selector" }
main = {
  key <- readText (output selector "out");
  lookup = (name : Text) => (\{ True => Just c; False => Nothing; }) (name == "c");
  pure { default = c, hit = foldMaybe a (d => d) (lookup "c"), miss = foldMaybe a (d => d) (lookup "missing") }
}'''
    lookup.write_text(literal)
    assert register(lookup, first) == register(lookup, second)
    expected = {'default': before['object-C'], 'hit': before['object-C'], 'miss': before['object-A']}
    assert selected_objects() == expected
    lookup.write_text(literal.replace('default = c', r'''default = (\{ True => b; False => a; }) (key == "b"),
         replaced = (override { a, b, c } { c = a }).c'''))
    assert register(lookup, first) != register(lookup, second)
    assert selected_objects() == dict(expected, default=after['object-B'], replaced=before['object-A'])
    print('map: literal hit and miss shared the generator; a runtime key selected the new object', flush=True)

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
            select = [CLI, 'build', *forward(tmp, 'library.lock'), '--output']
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
        assert json.loads(call(CLI, 'add', *forward(tmp, 'targets.lock'))) == targets
        manifest = artifact(call(CLI, 'build', copy, '--inputs', 'targets.lock'))
        exports = json.loads(call(CLI, 'add', *forward(tmp, manifest)))
        assert set(exports) == {'index', 'default', *('object-' + k for k in names)}
        assert exports['index'].endswith('.drv^out')
        assert artifact(call(CLI, 'build', *forward(tmp, manifest))) == linked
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
    # Each resumption wraps the final manifest in one selector symlink.
    # Count these even on a warm store, not the number of builders executed.
    def first_resume(entry, count, expected, *args):
        batch = json.loads(call(CLI, 'add', fixtures / entry, f'input=store:{src}',
                                *args, '--manifest', 'batch.lock'))
        path = call(CLI, 'build', *forward(tmp, 'batch.lock'), '--output', 'manifest')
        manifest = store / path.lstrip('/')
        for _ in range(count):
            assert manifest.is_symlink(), manifest
            manifest = store / os.readlink(manifest).lstrip('/')
        assert not manifest.is_symlink(), 'independent reads resumed separately'
        assert artifact(call(CLI, 'build', *forward(tmp, manifest))).read_text() == expected
        root = batch['manifest'].removeprefix('drv:').removesuffix('^out')
        selector = call('nix', 'build', '--no-link', '--print-out-paths', root)
        child, = edges(selector)
        return show('/nix/store/' + child)

    resumed = first_resume('member-tree.nk', 1, 'secondfirst')
    producer, = resumed['inputs']['drvs']
    assert producer.endswith('-pair.drv')
    assert [v.split()[0] for k, v in resumed['env'].items() if k.startswith('naktamWait')] == [
        f'drv:/nix/store/{producer}^out']
    print('member: two reads from a newly discovered tree shared one wait', flush=True)

    # Inspect the already-realized first selector. Repeated dev reads
    # share one wait, not the slot for the other output of the same drv.
    resumed = first_resume('batch.nk', 2, 'combined:BAB', f'builder=store:{builder}')
    producer, = resumed['inputs']['drvs']
    assert resumed['inputs']['drvs'][producer]['outputs'] == ['dev', 'out']
    waits = [v.split()[0] for k, v in resumed['env'].items() if k.startswith('naktamWait')]
    assert sorted(waits) == [f'drv:/nix/store/{producer}^{key}' for key in ('dev', 'out')]
    print('dynamic continuation: named batch and dependent read in two resumptions', flush=True)

    # A later read restores exactly the imported selection, including a
    # recursive generator path. Only the root .drv is a source store path.
    pair = f'drv:/nix/store/{producer}'
    recursive = json.loads(call(CLI, 'add', fixtures / 'snapshot.nk', f'source=store:{src}',
                                '--output', 'default'))['default']
    assert recursive.endswith('.drv^out^out')
    for selection, text in [(pair + '^dev', 'B'), (recursive, 'pair')]:
        resumed = first_resume('late-import.nk', 1, f'pair:{text}',
                               f'shell=store:{BASH}', f'file={selection}')
        root = Path(selection.split('^')[0]).name
        assert root in resumed['inputs']['srcs']
        assert resumed['env']['naktamWait0'].split()[0] == selection
        edge = resumed['inputs']['drvs'][root]
        if selection == recursive:
            assert edge['outputs'] == [] and edge['dynamicOutputs']['out']['outputs'] == ['out']
        else:
            assert edge['outputs'] == ['dev']
            info, = [v for k, v in resumed['env'].items() if k.startswith('naktamRef')]
            assert info.split(' ')[1:3] == ['', 'dev'] and len(info.split(' ')) == 4

        # An env binding carries exactly the same edge, but only the workspace
        # needs it. The transformed capture must keep the general callback.
        generator = json.loads(call(CLI, 'add', fixtures / 'late-workspace.nk', f'input=store:{src}',
                                    f'shell=store:{BASH}', f'file={selection}',
                                    '--manifest', 'projection.lock'))['manifest']
        assert not edges(generator.split('^')[0].removeprefix('drv:'))
        jobs = selected_objects()
        for key, copies in [('direct', 1), ('twice', 2)]:
            drv = jobs[key].removeprefix('drv:').removesuffix('^out')
            inputs = show(drv)['inputs']
            assert inputs['drvs'] == {root: edge}
            assert (Path(src).name in inputs['srcs']) == (key == 'twice')
            path = call('nix', 'build', '--no-link', '--print-out-paths', drv + '^out')
            assert artifact(path).read_text() == f'pair:{text}' * copies
    print('recipe discovery: deferred named and recursive selections resume exactly once', flush=True)
    print('late commands: selected env edge isolated; transformed capture replayed', flush=True)

    # Reading dev first supplies its selection, whether we name it first
    # or select it again in the body.
    pins = write_pins(tmp / 'pair.lock', [f'pair={pair}'])
    inline = '''!{ Object = "Std/Object.nk", pair : Object.ProducerRef = "pair" }
main = {
  key <- readText (output pair "dev");
  pure { default = output pair "dev" }
}'''
    direct.write_text(inline)
    bound.write_text('!{ Object = "Std/Object.nk", pair : Object.ProducerRef = "pair" } main = { dev = output pair "dev"; _ <- readText dev; pure { default = dev } }')
    views = tmp / 'Views.nk'
    views.write_text('''!{ Object = "Std/Object.nk" }
select : Text -> Object.ProducerRef -> Object.Store
select = name => d => output d name
headers : Object.ProducerRef -> Object.Store
headers = select "dev"
{ headers, select }
''')
    viewed = tmp / 'viewed.nk'
    with_views = inline.replace('!{', '!{ V = "Views.nk",')
    viewed.write_text(with_views.replace('output pair "dev"', 'V.headers pair'))
    generator = register(direct, pins)
    assert generator == register(bound, pins) == register(viewed, pins)
    views.write_text(views.read_text().replace('headers : Object.ProducerRef -> Object.Store',
                     'Artifact : Type\nArtifact = Object.Store\nheaders : Object.ProducerRef -> Artifact'))
    assert register(viewed, pins) == generator
    assert selected_objects() == {'default': pair + '^dev'}
    # A partially applied transport must still forward the payload. An
    # ordinary implicit argument, unlike its proof, selects a live output.
    bound.write_text('''!{ Object = "Std/Object.nk", pair : Object.ProducerRef = "pair" }
same : (d : Object.ProducerRef) -> d === d
same = d => Refl
sibling : @{d : Object.ProducerRef} -> Object.Store -> Object.Store
sibling = ignored => output d "out"
main = {
  d = pair;
  dev = output d "dev";
  _ <- readText dev;
  move = transport (d => Object.Store) (sym (same pair));
  both <- independent (pure (move dev)) (pure (sibling @{d} dev));
  pure { default = both.first, sibling = both.second }
}''')
    register(bound, pins)
    assert selected_objects() == {'default': pair + '^dev', 'sibling': pair + '^out'}
    # The absent output must never become an eager requirement. A dynamic
    # name can still select the other output from the very same producer.
    viewed.write_text(with_views.replace('default = output pair "dev"', r'''
    default = (\{ True => V.headers pair; False => V.select "absent" pair; }) (key == "B"),
    sibling = V.select ((\{ True => "out"; False => "dev"; }) (key == "B")) pair'''))
    register(viewed, pins)
    assert selected_objects() == {'default': pair + '^dev', 'sibling': pair + '^out'}
    print('selection: imported views reused dev, selected out dynamically, left absent undemanded', flush=True)

    for name, expected, extra in [('named', 'header:B', [f'builder=store:{builder}']),
                                  ('nested', 'pairpair', [])]:
        result = call(CLI, 'build', fixtures / f'{name}.nk', f'input=store:{src}', *extra)
        assert artifact(result).read_text() == expected
        print('dynamic continuation:', name, expected, flush=True)

    # Use a fresh input so the first run cannot hit cached effects. The
    # second result depends on the first; the sibling is independent.
    modules.write_text(tmp.name)
    src = call('nix', 'store', 'add', modules)
    effects = subprocess.run([CLI, 'build', fixtures / 'effects.nk', f'input=store:{src}',
                              f'shell=store:{BASH}'], cwd=tmp,
                             env=env, text=True, capture_output=True)
    assert effects.returncode == 0, effects.stderr
    assert artifact(effects.stdout.strip()).read_text() == f'!!{tmp.name}!{tmp.name}'
    for name in ('first-effect', 'second-effect', 'sibling-effect'):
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
