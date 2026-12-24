"""Compare requested identities, realized paths and actual builds in a private store."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / 'target/debug/naktam'
PROJECT = ROOT / 'examples/documents'
PAGE_WORKERS = ('dynamic', 'inferred', 'closures', 'projected', 'interface', 'wrapped')
DEFERRED = (*PAGE_WORKERS, 'discovered', 'indexed')
CLIENT = Path(os.environ.get('NAKTAM_RPC_CLIENT') or Path(shutil.which('nix')).resolve())


def frames(data):
    """Std.Codec.frame: each payload octet is followed by 1, each frame by 0."""
    parts = []
    end = len(data)
    while end:
        assert data[end - 1] == 0
        start = end - 1
        while start and data[start - 1] == 1:
            assert start >= 2
            start -= 2
        parts.append(data[start:end - 1:2])
        end = start
    return parts[::-1]


def decode(path, index=False):
    header, payload = frames(path.read_bytes())
    assert header == (b'NK\x01\x02\x01' if index else b'NK\x01\x01')
    return [part.decode() for part in frames(payload)] if index else payload.decode()


def run(tmp):
    store = Path(os.environ.get('NAKTAM_TEST_STORE', tmp / 'store'))
    if 'NAKTAM_TEST_STORE' not in os.environ:
        subprocess.run(['nix', 'copy', '--to', store, CLIENT.parent.parent], check=True)
    config = f'''store = {store}
extra-experimental-features = nix-command ca-derivations dynamic-derivations
extra-system-features = builder-rpc-v0
substituters =
allow-import-from-derivation = false'''
    env = dict(os.environ, NIX_CONFIG=config, NAKTAM_RPC_CLIENT=str(CLIENT))
    built = []

    def call(*args):
        result = subprocess.run(args, cwd=tmp, env=env, text=True, capture_output=True)
        assert result.returncode == 0, (args, result.stderr)
        built.extend(re.findall(r"^building '([^']+\.drv)'", result.stderr, re.M))
        return result.stdout.strip()

    def artifact(path):
        file = store / path.lstrip('/')
        while file.is_symlink():
            file = store / os.readlink(file).lstrip('/')
        return file

    def pin(name, contents):
        file = tmp / f'{name}.txt'
        file.write_text(contents)
        return f'{name}=store:' + call('nix', 'store', 'add', file)

    forward = tmp / 'forward.nk'
    forward.write_text('main : Objects -> Build Objects\nmain = pure\n')
    manifest = tmp / 'exports.lock'
    sources = {name: (PROJECT / f'{name.lower()}.txt').read_text() for name in 'ABC'}
    description = (PROJECT / 'collection.txt').read_text()
    assert description == 'ABC\n'
    baseline = {}
    realized = {}

    # A cold AC request must not even run B's renderer. Give B an input
    # that fails readText, then request it to validate the negative control.
    invalid = tmp / 'invalid.txt'
    invalid.write_bytes(b'\xff')
    cold = [pin('a', 'cold A'), 'b=store:' + call('nix', 'store', 'add', invalid),
            pin('c', 'cold C')]
    for strategy in DEFERRED:
        project = [PROJECT / f'{strategy}.nk', *cold]
        book = artifact(call(CLI, 'build', *project, pin('collection', 'AC\n')))
        assert decode(book) == 'Contents\n- A\n- C\n\n## A\ncold A\n## C\ncold C\n'
        failed = subprocess.run([CLI, 'build', *project, pin('collection', 'B')],
                                cwd=tmp, env=env, text=True, capture_output=True)
        assert failed.returncode and 'invalid UTF-8' in failed.stderr, failed.stderr

    consumer = tmp / 'consumer'
    consumer.mkdir()
    interface_manifest = consumer / 'inputs.lock'
    for name in ('Interface.nk', 'consume.nk'):
        shutil.copyfile(PROJECT / name, consumer / name)

    def exercise(strategy, case, names, pins, expected, changed):
        built.clear()
        project = [tmp / f'{strategy}.nk', *pins]
        dynamic = strategy in DEFERRED
        if dynamic:
            project.append(pin('collection', description if names == 'ABC' else names))
        targets = json.loads(call(CLI, 'add', *project, '--manifest', manifest))
        assert json.loads(call(CLI, 'add', forward, '--inputs', manifest)) == targets
        exports = targets
        if dynamic:
            # One request runs discovery and all pending reads. The manifest is
            # for inspecting identities, never for scheduling a continuation.
            target = targets['manifest'].removeprefix('drv:')
            assert target.endswith('.drv^out^out')
            path = call('nix', 'build', '--no-link', '--print-out-paths', target)
            generated = artifact(path)
            exports = json.loads(call(CLI, 'add', forward, '--inputs', generated, '--manifest', manifest))
            # Even for predeclared candidates the generator only reads the
            # index, never the selected page payloads or the finished book.
            index = exports.get('index', '')[4:-4]
            assert all('-naktam-exports.drv' in drv or drv == index for drv in built), built
            assert json.loads(call(CLI, 'add', forward, '--inputs', manifest)) == exports
            if case == 'remove B':
                assert decode(artifact(call(CLI, 'build', *project))) == expected['default']

        assert set(exports) == set(expected), exports
        assert all(v.startswith('drv:') and v.endswith('.drv^out') for v in exports.values())
        drvs = {k: v[4:-4] for k, v in exports.items()}
        assert len(set(drvs.values())) == len(exports)
        outputs = json.loads(call('nix', 'build', '--no-link', '--json',
                                  *(v[4:] for v in exports.values())))
        paths = {item['drvPath']: item['outputs']['out'] for item in outputs}
        selected = {k: paths[drv] for k, drv in drvs.items()}
        decoded = {k: decode(artifact(path), k == 'index') for k, path in selected.items()}
        assert decoded == expected, (strategy, case, decoded)
        if strategy in ('interface', 'wrapped'):
            # Only the shared interface, consumer program and identity manifest
            # are available in this directory. Extra fields stay unselected.
            before = len(built)
            shutil.copyfile(manifest, interface_manifest)
            consumer_targets = json.loads(call(CLI, 'add', consumer / 'consume.nk', '--inputs', interface_manifest))
            extra = consumer / 'extra.lock'
            extra.write_text(interface_manifest.read_text() + 'unrelated=store:' + selected['document-A'] + '\n')
            assert json.loads(call(CLI, 'add', consumer / 'consume.nk', '--inputs', extra)) == consumer_targets
            consumer_drv = consumer_targets['default'].removeprefix('drv:').removesuffix('^out')
            spec = json.loads(call('nix', 'derivation', 'show', consumer_drv))['derivations'][Path(consumer_drv).name]
            assert set(spec['inputs']['drvs']) == {Path(drvs['default']).name}, spec
            consumed = artifact(call(CLI, 'build', consumer / 'consume.nk', '--inputs', interface_manifest))
            assert decode(consumed) == expected['default']
            if case in ('unchanged', 'restore B'):
                assert len(built) == before, built[before:]
            del built[before:]
        if dynamic:
            # Nix resolves the book's floating derivation after building its
            # page dependencies. Match the actual worker and ordered argv,
            # not just a name or the (different) registered derivation path.
            def show(drv):
                return json.loads(call('nix', 'derivation', 'show', drv))['derivations'][Path(drv).name]

            book = show(drvs['default'])
            if strategy in ('closures', 'projected', 'discovered', 'indexed'):
                # Projecting .page must send exactly the same payload as
                # passing List (Ref Text) directly, without a second title.
                assert bytes.fromhex(book['env']['naktamCaptureShape']) == b'lslt', book
                size = len(names).to_bytes(4, 'little')
                indices = b''.join(i.to_bytes(4, 'little') for i in range(len(names)))
                titles = b''.join(b'\0' * 4 + (1).to_bytes(4, 'little') + k.encode() for k in names)
                assert bytes.fromhex(book['args'][0]) == size + indices + size + titles, book
            pages = [f'document-{k}' for k in names]
            assert set(book['inputs']['drvs']) == {Path(drvs[k]).name for k in pages}, book
            for k in names:
                page = show(drvs[f'document-{k}'])
                source = pins[ord(k)-ord('A')].split('store:')[1]
                if strategy == 'closures':
                    # The local renderer takes one Store and closes over its title.
                    assert bytes.fromhex(page['env']['naktamCaptureShape']) == b'st', page
                if strategy not in PAGE_WORKERS:
                    assert page['args'] == [source], page
                elif strategy == 'dynamic':
                    assert page['args'] == [k.encode().hex(), source], page
                else:
                    assert page['args'][1:] == [source], page
                    assert bytes.fromhex(page['args'][0]).endswith(k.encode()), page
                assert not page['inputs']['drvs'] and 'naktamWrite' not in page['env'], page
            for i, drv in enumerate(built):
                if drv not in paths and '-naktam-bytes-v1.drv' in drv:
                    actual = show(drv)
                    assert actual['builder'] == book['builder'], actual
                    if strategy == 'dynamic':
                        assert actual['args'] == [k.encode().hex() for k in names] + [selected[k] for k in pages], actual
                    else:
                        assert actual['args'][1:] == [selected[k] for k in pages], actual
                    built[i] = drvs['default']
        if case == 'initial':
            baseline[strategy] = drvs, exports, selected
        else:
            for old, new in zip(baseline[strategy], (drvs, exports, selected), strict=True):
                delta = {k for k in old.keys() | new.keys() if old.get(k) != new.get(k)}
                assert delta == changed, (strategy, case, delta, changed, old, new)
        reused = []
        for key, drv in drvs.items():
            if drv in realized:
                assert realized[drv] == selected[key] and drv not in built, (case, drv, built)
                reused.append(key)
            elif 'NAKTAM_TEST_STORE' not in os.environ:
                assert built.count(drv) == 1, (case, drv, built)
            realized[drv] = selected[key]
        staging = [drv for drv in built if drv not in paths]
        assert all('-naktam-exports.drv' in drv for drv in staging), staging
        if case in ('unchanged', 'restore B'):
            assert not built, built
        print(case, strategy, json.dumps(dict(targets=targets, exports=exports, selected=selected,
                                               reused=reused, staging=staging)), flush=True)
        return exports

    for case, names in [('initial', 'ABC'), ('unchanged', 'ABC'), ('edit B', 'ABC'),
                        ('edit A', 'ABC'), ('reorder', 'CAB'), ('remove B', 'AC'),
                        ('restore B', 'ABC'), ('format', 'ABC'), ('render', 'ABC')]:
        bodies = sources.copy()
        if case.startswith('edit'):
            bodies[case[-1]] += 'Revised: café.\n'
        pins = [pin(k.lower(), v) for k, v in bodies.items()]
        heading = 'Reading list' if case == 'format' else 'Contents'
        prefix = 'Section' if case == 'render' else '##'
        # Change only the static order or the relevant formatting literal.
        for file in PROJECT.glob('*.nk'):
            source = file.read_text().replace('["A", "B", "C"]', json.dumps(list(names)))
            (tmp / file.name).write_text(source.replace('Contents', heading).replace('##', prefix))
        pages = {k: f'{prefix} {k}\n{bodies[k]}\n' for k in names}
        book = heading + '\n' + ''.join(f'- {k}\n' for k in names) + '\n' + ''.join(pages.values())
        changed = set() if case in ('initial', 'unchanged', 'restore B') else {'default'}
        expected = {'default': book}
        exercise('whole', case, names, pins, expected, changed)
        expected.update({'document-' + k: page for k, page in pages.items()})
        if case.startswith('edit') or case == 'remove B':
            changed.add('document-' + case[-1])
        if case == 'render':
            changed.update('document-' + k for k in names)
        exercise('separate', case, names, pins, expected, changed)
        interface = None
        for strategy in PAGE_WORKERS:
            exports = exercise(strategy, case, names, pins, expected, changed)
            if strategy == 'interface':
                interface = exports
            if strategy == 'wrapped':
                assert exports == interface, (case, exports, interface)
        direct = exercise('discovered', case, names, pins, expected, changed)
        expected['index'] = list(names)
        if names != 'ABC':
            changed.add('index')
        indexed = exercise('indexed', case, names, pins, expected, changed)
        assert direct == {k: v for k, v in indexed.items() if k != 'index'}

    # Importing an identity checks the declared shape without reading bytes.
    # The consumer rejects a malformed framed value only when it is loaded.
    malformed = consumer / 'malformed.lock'
    lines = interface_manifest.read_text().splitlines()
    bad = pin('default', 'not a framed value')
    malformed.write_text('\n'.join(bad if line.startswith('default=') else line for line in lines) + '\n')
    call(CLI, 'add', consumer / 'consume.nk', '--inputs', malformed)
    failed = subprocess.run([CLI, 'build', consumer / 'consume.nk', '--inputs', malformed],
                            cwd=tmp, env=env, text=True, capture_output=True)
    assert failed.returncode and 'invalid persisted data' in failed.stderr, failed.stderr

    for strategy in DEFERRED:
        for text, reason in [('', 'empty collection'), ('ABA', 'duplicate document'),
                             ('AD', 'unknown document'), ('A\nB', 'unknown document'),
                             ('ABC\n\n', 'unknown document'), ('é', 'invalid collection')]:
            failed = subprocess.run([CLI, 'build', PROJECT / f'{strategy}.nk', *pins,
                                     pin('collection', text)], cwd=tmp, env=env,
                                    text=True, capture_output=True)
            assert failed.returncode and reason in failed.stderr, failed.stderr


with TemporaryDirectory() as directory:
    run(Path(directory))
