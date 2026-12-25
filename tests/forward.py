"""Generate a typed consumer for a test manifest, outside Naktam evaluation."""
import json


def forward(work, manifest):
    path = work / manifest
    imports, exports = ['Object = "Std/Object.nk"'], []
    for i, line in enumerate(path.read_text().splitlines()[1:]):
        key, value = line.split('=', 1)
        artifact = value.startswith('store:') or '^' in value
        kind = "Object.StoreRef" if artifact else "Object.ProducerRef"
        name = json.dumps(key, ensure_ascii=False)
        imports.append(f'item{i} : {kind} = {name}')
        exports.append(f'ExportRef {name} item{i}' if artifact else f'ExportDrv {name} item{i}')
    entry = work / 'forward.nk'
    entry.write_text('!{ ' + ', '.join(imports) + ' }\n'
                     'main = pure (Exports [' + ', '.join(exports) + '])\n')
    return entry, '--inputs', path
