"""An independently selected policy for one catalog change, not a source audit.

Run this file, the CLI and pkgs/main.nk from the trusted checkout. A candidate
supplies only the right project, never the executable, policy or baseline.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / 'pkgs'
CLI = ROOT / 'target/debug/naktam'


def review(*args):
    return json.loads(subprocess.check_output([CLI, *args, '--json'],
                      env=dict(os.environ, PATH='', NAKTAM_IMAGE_CACHE='0')))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(report):
    """Permit only the png redirect and the -O3 → -O2 replacement."""
    require(not report['inputs'] and not report['sharing'] and 'deferred' not in report,
            'input, sharing or unresolved change')
    changes = {k: v['status'] for k, v in report['exports'].items() if v['status'] != 'unchanged'}
    require(changes == {'libpng': 'directly_changed', 'zlib-custom': 'added'},
            f'unexpected export changes: {changes}')
    details = report['details']
    roots = details['exports']
    require(set(roots) == set(changes) and len(details['producers']) == 2,
            'unexpected producer or export')
    png, z = (roots[k][0] for k in ('libpng', 'zlib-custom'))
    require({png['cause'], z['cause']} == {0, 1}, 'expected two distinct causes')
    redirect, flags = (details['producers'][e['cause']] for e in (png, z))
    for edge, producer in [(png, redirect), (z, flags)]:
        ref = edge['after']['reference']
        require(ref['kind'] == 'Drv' and ref['producer'] == producer['after']['identity'],
                'exports must still publish whole producers')
    require(redirect['changes'] and flags['changes'], 'missing redirect or flag edits')
    for edit in redirect['changes']:
        old, new = edit['before']['reference'], edit['after']['reference']
        require(edit.get('cause') == z['cause'] and old['kind'] == new['kind'] == 'Drv^out'
                and old['label'] == 'zlib' and old['producer'] == flags['before']['identity']
                and new['producer'] == flags['after']['identity'], 'unexpected libpng change')
    for edit in flags['changes']:
        require(edit['before'] == {'literal': '-O3'} and edit['after'] == {'literal': '-O2'}
                and edit['occurrence'] == 0 and edit['field'].startswith(('workspace[', 'args[')),
                f'unexpected zlib change: {edit}')


def compare(candidate):
    return review('diff', CATALOG, candidate, '--all')


def test():
    allowed = compare(CATALOG / 'local.nk')
    check(allowed)
    with TemporaryDirectory() as tmp:
        copy = Path(tmp) / 'pkgs'
        shutil.copytree(CATALOG, copy)
        custom = copy / 'Custom.nk'
        custom.write_text(custom.read_text().replace('-static-libgcc', '-shared-libgcc'))
        hidden = compare(copy / 'local.nk')
        require(allowed['exports'] == hidden['exports'], 'control must have identical summaries')
    for rejected in [hidden, compare(CATALOG / 'shared.nk'), {**allowed, 'deferred': {}},
                     {**allowed, 'inputs': {'compiler': {'status': 'directly_changed'}}}]:
        try:
            check(rejected)
        except ValueError:
            continue
        raise AssertionError('accepted out-of-scope change')
    print('change scope: local override accepted; second flag, shared, deferred and input edits rejected')


if __name__ == '__main__':
    if sys.argv[1:] == ['--test']:
        test()
    elif len(sys.argv) == 2:
        try:
            check(sys.argv[1])
        except (ValueError, KeyError, IndexError, TypeError) as error:
            sys.exit(f'change rejected: {error}')
        print('local zlib change accepted')
    else:
        sys.exit('usage: python3 tests/review_scope.py CANDIDATE | --test')
