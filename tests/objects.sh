#!/usr/bin/env bash
# Consumer suite: only the binary, Nix CLI and provisioned example pins are needed.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cli=${1:-$root/target/debug/naktam}
cli=$(realpath "$cli")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
unset IN_NIX_SHELL bashDrv helloDrv NIX_PATH
export NIX_CONFIG='allow-import-from-derivation = false
substituters ='
# No flakes, expression evaluator, generated Nix or attribute resolution.
export REAL_NIX=$(command -v nix)
mkdir bin a b
cat >bin/nix <<'EOF'
#!/usr/bin/env bash
case "$1 $2" in
  'derivation add'|'derivation show'|'path-info /nix/store/'*|'build --print-out-paths'|'store add') ;;
  *) echo "unexpected Nix call: $*" >&2; exit 1 ;;
esac
exec "$REAL_NIX" "$@"
EOF
chmod +x bin/nix
export PATH="$tmp/bin:$PATH"
"$cli" check "$root/examples/main.nk"
"$cli" graph "$root/examples/main.nk" > example.json
[[ $(cat "$("$cli" build "$root/examples/main.nk")") == 'Hello, world!' ]]
shell=$(sed -n 's/^bash=drv://p' "$root/examples/naktam.lock")
workspace=$("$cli" build "$root/examples/workspace.nk")
[[ $(cat "$workspace/greeting.txt") == "Captured: Hello, world!" ]]
# Publish a closed executable once. A second project can forward the
# producer and realize exactly the bytes extracted without a store.
"$cli" native "$root/examples/native.nk" --output ./hello-native >args.json
"$cli" add "$root/examples/native.nk" --manifest native.lock >native.json
printf 'main : Objects -> Build Objects\nmain = pure\n' >forward.nk
"$cli" add forward.nk --inputs native.lock >forward.json
cmp native.json forward.json
native=$("$cli" build forward.nk --inputs native.lock)
cmp ./hello-native "$native"
[[ $("$native") == 'Hello, Naktam!' ]]
# A checked workspace can consume the same typed executable like any tool.
cat >consumer.nk <<'NK'
!{ Mem = "Std/Memory.nk", M = "Std/Machine.nk", B = "Std/Build.nk", Cmd = "Std/Process.nk",
   T = "Std/Platform.nk", Perm = "Std/Permission.nk", File = "Std/LinuxFile.nk" }

main : Objects -> Build Objects
main = inputs => {
  env = B.environment Perm.build (T.Linux T.X86_64) "";
  program = M.compile Mem.functions ["ok"] [File.writeFrom File.stdout M.arg (M.constant 2)];
  bind (M.publish "say" program) (exe => bind (load exe) (path => {
    cmd = Cmd.command path program.args;
    job = B.workspaceBytes env "capture" (w => Cmd.capture w cmd []);
    bind job (captured => pure (Exports [B.exportRef "tool" exe, B.exportRef "default" captured]))
  }))
}
NK
[[ $(cat "$("$cli" build consumer.nk)") == 'ok' ]]
echo 'native executable interchange passed'
echo payload > source.txt
src=$(nix store add source.txt)
cat >a/main.nk <<'NK'
!{ B = "Std/Build.nk" }
main = p => {
  spec = B.bash p.shell "x86_64-linux" "naktam-split" "echo body > $out; echo header > $dev";
  split = drv (B.withOutputs ["out", "dev"] (B.withEnv { LABEL = "split" } spec));
  { split = split, header = output split "dev", source = p.source, shell = p.shell, data = p.data }
}
NK
"$cli" add a/main.nk shell="$shell" source="store:$src" data="store:$shell" --manifest objects.lock >a.json
rm -r a
cat >b/main.nk <<'NK'
main = p => p
NK
"$cli" add b/main.nk --inputs objects.lock --manifest again.lock >b.json
cmp a.json b.json
cmp objects.lock again.lock
[[ $("$cli" build b/main.nk --inputs objects.lock --output source) == "$src" && $(readlink result) == "$src" ]]
[[ $("$cli" build b/main.nk --inputs objects.lock --output data) == "$shell" ]]
[[ $(cat "$("$cli" build b/main.nk --inputs objects.lock --output header)") == header && -L result-dev ]]
cat >b/main.nk <<'NK'
main = p => {
  app = drv {
    name = "naktam-objects", system = "x86_64-linux", builder = "${p.shell.out}/bin/bash",
    args = ["-ec", "echo $(<${p.header}) $(<${p.source}) > $out", p.header, output p.split "dev"],
    env = { source = p.source.path, file = p.data.path },
  };
  { default = app, source = p.source }
}
NK
"$cli" add b/main.nk --inputs objects.lock --manifest final.lock >final.json
app=$(sed -n 's/^default=drv://p' final.lock)
split=$(sed -n 's/^split=drv://p' objects.lock)
nix derivation show "$app" > record.json
python3 - "$shell" "$src" "$split" <<'PY'
import json, sys
from pathlib import Path
shell, src, split = (Path(s).name for s in sys.argv[1:])
inputs = next(iter(json.load(open('record.json'))['derivations'].values()))['inputs']
assert set(inputs['srcs']) == {shell, src}, inputs
assert {k: v['outputs'] for k, v in inputs['drvs'].items()} == {shell:['out'], split:['dev']}, inputs
PY
[[ $(cat "$("$cli" build b/main.nk --inputs objects.lock)") == 'header payload' ]]
cp objects.lock naktam.lock
if "$cli" lock missing="drv:$split^foo" 2>error; then exit 1; fi
grep -q 'missing output `foo`' error
if "$cli" lock missing=store:/nix/store/00000000000000000000000000000000-missing 2>error; then exit 1; fi
grep -q 'cannot access store inputs' error
cmp objects.lock naktam.lock
echo 'mixed object interchange passed'

# Build boundaries introduce producers, not host reads. The next project can
# forward the two named selections using the ordinary manifest adapter.
"$cli" add "$root/examples/persist.nk" source="store:$src" --manifest text.lock >text.json
printf 'main : Objects -> Build Objects\nmain = pure\n' >b/main.nk
"$cli" add b/main.nk --inputs text.lock --manifest forwarded.lock >forwarded.json
cmp text.lock forwarded.lock
[[ $(cat "$("$cli" build b/main.nk --inputs forwarded.lock)") == 'copy: source: payload' ]]
echo 'native text persistence passed'

# No experimental Nix features are needed for a typed persistence chain.
"$cli" add "$root/tests/build/typed.nk" source="store:$src" --manifest typed.lock > typed.json
[[ $(cat "$("$cli" build b/main.nk --inputs typed.lock)") == 'loaded: payload' ]]
index=$("$cli" build b/main.nk --inputs typed.lock --output index)
cat >b/main.nk <<'NK'
!{ B = "Std/Build.nk", C = "Std/Codec.nk" }
main = p => {
  r = B.reference (C.list C.text) p.index;
  join = xs => foldList (x => y => "${x}${y}") "" xs;
  bind (store (B.map join (load r))) (s => pure { default = refStore s })
}
NK
[[ $(cat "$("$cli" build b/main.nk index="store:$index")") == 'loaded: payload' ]]
if "$cli" build b/main.nk index="store:$src" 2>error; then exit 1; fi
grep -q 'invalid persisted data' error
echo 'typed persistence and invalid input rejection passed'

# Local writes, argv, permissions and observed filesystem products. An
# independent producer is exported as a Drv, a selection always as a Store.
"$cli" add "$root/tests/build/products.nk" shell="$shell" --manifest products.lock >products.json
cat >b/main.nk <<'NK'
!{ B = "Std/Build.nk" }
main = p => {
  header = B.provided B.file p.header;
  pure (Exports [B.exportRef "header" header, ExportStore "runtime" p.runtime,
    ExportDrv "data" p.data, ExportDrv "tool" p.tool, ExportDrv "default" p.default])
}
NK
"$cli" add b/main.nk --inputs products.lock --manifest returned.lock >returned.json
cmp returned.lock products.lock
product() { "$cli" build b/main.nk --inputs products.lock --output "$1"; }
header=$(product header)
[[ $(cat "$header") == header && $(cat "$(product runtime)") == body ]]
[[ $(cat "$(product default)") == 'ok:a b$(literal)'"$header" && -x $(product tool) ]]
printf '\000\377\001' | cmp - "$(product data)/payload"
python3 - <<'PY'
import json
obj = json.load(open('products.json'))
assert obj['runtime'].removesuffix('^out') == obj['header'].removesuffix('^dev')
PY
echo 'workspace and typed product interchange passed'
for bad in capture execute kind traversal; do
  if "$cli" build "$root/tests/build/failed.nk" shell="$shell" --output "$bad" 2>error; then
    echo "unexpected success for $bad" >&2; exit 1
  fi
  grep -q 'nix build failed' error
done
echo 'workspace failures stop publication'

# Static local and persistent compilation share the checked C interface.
cc=$(sed -n 's/^compiler=drv://p' "$root/pkgs/naktam.lock")
sources=$(nix store add "$root/examples/modules/src")
combined=$("$cli" build "$root/tests/build/local.nk" cc="$cc" sources="store:$sources")
python3 - "$combined" <<'PY'
import ctypes, sys
lib = ctypes.CDLL(sys.argv[1])
assert lib.local() == 17 and lib.module_A() == ord('A')
PY
echo 'local and generated source compilation passed'

# A captured result larger than a single Linux argv slot stays in the
# workspace's native buffers, including embedded zeroes.
cat >b/main.nk <<'NK'
!{ B = "Std/Build.nk", P = "Std/Path.nk", T = "Std/Platform.nk",
   Perm = "Std/Permission.nk", Cmd = "Std/Process.nk" }
main = p => {
  env = B.environment Perm.build (T.Linux T.X86_64) "";
  cmd = Cmd.command (P.bin (P.store p.tools) "head") ["-c", "150000", "/dev/zero"];
  bind (B.workspaceBytes env "large-capture" (w => Cmd.capture w cmd [])) (r => pure { default = refStore r })
}
NK
tools=$(sed -n 's/^filesystem=drv://p' "$root/pkgs/naktam.lock")
large=$("$cli" build b/main.nk tools="$tools")
head -c 150000 /dev/zero | cmp - "$large"
echo 'large binary capture passed'
