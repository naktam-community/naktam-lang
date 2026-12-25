"""Generate a typed consumer for a test manifest, outside Naktam evaluation."""
import json


def forward(work, manifest):
    path = work / manifest
    imports, exports = [], []
    for i, line in enumerate(path.read_text().splitlines()[1:]):
        key, value = line.split('=', 1)
        kind = 'Store' if value.startswith('store:') or '^' in value else 'Drv'
        name = json.dumps(key, ensure_ascii=False)
        imports.append(f'item{i} : {kind} = {name}')
        exports.append(f'Export{kind} {name} item{i}')
    entry = work / 'forward.nk'
    entry.write_text('!{ ' + ', '.join(imports) + ' }\n'
                     'main = pure (Exports [' + ', '.join(exports) + '])\n')
    return entry, '--inputs', path
