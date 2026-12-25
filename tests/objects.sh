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
cat >forward.nk <<'NK'
!{ P = "Std/Path.nk", exe : Ref (P.Path P.Store P.Executable) = "default" }
main = pure exe
NK
"$cli" add forward.nk --inputs native.lock >forward.json
cmp native.json forward.json
native=$("$cli" build forward.nk --inputs native.lock)
cmp ./hello-native "$native"
[[ $("$native") == 'Hello, Naktam!' ]]
# A checked workspace can consume the same typed executable like any tool.
cat >consumer.nk <<'NK'
!{ Mem = "Std/Memory.nk", M = "Std/Machine.nk", B = "Std/Build.nk", Cmd = "Std/Process.nk",
   T = "Std/Platform.nk", Perm = "Std/Permission.nk", File = "Std/LinuxFile.nk" }

main = {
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
# A checked record and a legacy package with the same fields must register
# the same producer. Both named references retain their own selection.
cat >record.nk <<'NK'
!{ B = "Std/Build.nk", P = "Std/Producer.nk", Path = "Std/Path.nk",
   tools : Ref (Path.Path Path.Store Path.Directory) = "shell" }
layout = {
  pair = P.field (P.outputs ["out", "dev"]) "body" "out" B.file;
  P.contract (P.field pair "header" "dev" B.file)
}
main = {
  root <- load tools;
  spec : B.Drv = {
    name = "record-pair", system = "x86_64-linux", builder = Path.render (Path.bin root "bash"),
    args = ["-c", "echo body > $out; echo header > $dev"],
  };
  pair <- P.derive layout spec;
  pure { default = pair.body, header = pair.header, producer = pair.drv }
}
NK
cat >legacy.nk <<'NK'
!{ shell : Drv = "shell", B = "Std/Build.nk" }
main = {
  spec = B.bash shell "x86_64-linux" "record-pair" "echo body > $out; echo header > $dev";
  producer = package (B.withOutputs ["out", "dev"] spec);
  pure { default = output producer "out", header = output producer "dev", producer }
}
NK
for entry in legacy record; do
  "$cli" add "$entry.nk" shell="$shell" --manifest "$entry.lock" >"$entry.json"
done
cmp legacy.lock record.lock
[[ $(cat "$("$cli" build record.nk shell="$shell" --output header)") == header ]]
echo 'derivation record and named selection interchange passed'
echo payload > source.txt
src=$(nix store add source.txt)
cat >a/main.nk <<'NK'
!{ shell : Drv = "shell", source : Store = "source", data : Store = "data", B = "Std/Build.nk" }
main = {
  spec = B.bash shell "x86_64-linux" "naktam-split" "echo body > $out; echo header > $dev";
  split = drv (B.withOutputs ["out", "dev"] (B.withEnv { LABEL = "split" } spec));
  pure { split = split, header = output split "dev", source = source, shell = shell, data = data }
}
NK
"$cli" add a/main.nk shell="$shell" source="store:$src" data="store:$shell" --manifest objects.lock >a.json
rm -r a
cat >b/main.nk <<'NK'
!{ split : Drv = "split", header : Store = "header", source : Store = "source", shell : Drv = "shell", data : Store = "data" }
main = pure { split, header, source, shell, data }
NK
"$cli" add b/main.nk --inputs objects.lock --manifest again.lock >b.json
cmp a.json b.json
cmp objects.lock again.lock
[[ $("$cli" build b/main.nk --inputs objects.lock --output source) == "$src" && $(readlink result) == "$src" ]]
[[ $("$cli" build b/main.nk --inputs objects.lock --output data) == "$shell" ]]
[[ $(cat "$("$cli" build b/main.nk --inputs objects.lock --output header)") == header && -L result-dev ]]
cat >b/main.nk <<'NK'
!{ split : Drv = "split", header : Store = "header", source : Store = "source", shell : Drv = "shell", data : Store = "data" }
main = {
  app = drv {
    name = "naktam-objects", system = "x86_64-linux", builder = "${shell.out}/bin/bash",
    args = ["-ec", "echo $(<${header}) $(<${source}) > $out", header, output split "dev"],
    env = { source = source.path, file = data.path },
  };
  pure { default = app, source = source }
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
# forward the two named selections using typed artifact imports.
"$cli" add "$root/examples/persist.nk" source="store:$src" --manifest text.lock >text.json
cat >b/main.nk <<'NK'
!{ copy : Ref Text = "default", description : Ref Text = "description" }
main = pure { default = copy, description }
NK
"$cli" add b/main.nk --inputs text.lock --manifest forwarded.lock >forwarded.json
cmp text.lock forwarded.lock
[[ $(cat "$("$cli" build b/main.nk --inputs forwarded.lock)") == 'copy: source: payload' ]]
echo 'native text persistence passed'

# A shared port chooses the writer and reader. Forwarding its reference
# does not realize the payload or create a new producer.
formats=$root/examples/representations
printf 'Naktam λ\n' > message.txt
message=$(nix store add message.txt)
"$cli" add "$formats/write.nk" source="store:$message" --manifest formats.lock >formats.json
cp "$formats/Fields.nk" "$formats/read.nk" b/
cat >b/forward.nk <<'NK'
!{ raw : Store = "raw", framed : Store = "framed", I = "Std/Interface.nk", F = "Fields.nk" }
main = pure (Exports [I.export F.raw (I.get F.raw { raw }), I.export F.framed (I.get F.framed { framed })])
NK
"$cli" add b/forward.nk --inputs formats.lock --manifest returned.lock >returned.json
cmp formats.lock returned.lock
cmp message.txt "$("$cli" build b/read.nk --inputs returned.lock)"
raw=$("$cli" build b/forward.nk --inputs formats.lock --output raw)
framed=$("$cli" build b/forward.nk --inputs formats.lock --output framed)
cmp message.txt "$raw"
python3 - "$raw" "$framed" <<'PY'
from pathlib import Path
import sys
def frame(b):
    return b''.join(bytes([x, 1]) for x in b) + b'\0'
assert Path(sys.argv[2]).read_bytes() == frame(b'NK\x01\x01') + frame(Path(sys.argv[1]).read_bytes())
PY
# External identities carry no proof of their contents.
if "$cli" build b/read.nk raw="store:$raw" framed="store:$raw" 2>error; then exit 1; fi
grep -q 'invalid persisted data' error

# An unused import must not change the native builder or its derivation.
cat >b/stable.nk <<'NK'
!{ source : Store = "source", C = "Std/Codec.nk", B = "Std/Build.nk" }
main = {
  r <- B.persist C.text (readText source);
  pure { framed = refStore r }
}
NK
sed '1s/!{/!{ Unused = "Std\/Interface.nk",/' b/stable.nk >b/stable-import.nk
"$cli" add b/stable.nk source="store:$message" --manifest stable.lock >stable.json
"$cli" add b/stable-import.nk source="store:$message" --manifest stable-import.lock >stable-import.json
cmp stable.lock stable-import.lock
cmp "$framed" "$("$cli" build b/stable-import.nk source="store:$message" --output framed)"

cat >b/bytes.nk <<'NK'
!{ input : Store = "raw", I = "Std/Interface.nk", C = "Std/Codec.nk" }
raw = I.stored "raw" I.RawBytes
framed = I.stored "framed" (I.Framed C.binary)
main = {
  encoded <- I.persist framed (I.load (I.get raw { raw = input }));
  decoded <- I.persist raw (I.load encoded);
  pure (Exports [I.export raw decoded, I.export framed encoded])
}
NK
printf '\0\377\001' > binary
blob=$(nix store add binary)
cmp binary "$("$cli" build b/bytes.nk raw="store:$blob" --output raw)"
echo 'representation-aware text and binary interchange passed'

# No experimental Nix features are needed for a typed persistence chain.
"$cli" add "$root/tests/build/typed.nk" source="store:$src" --manifest typed.lock > typed.json
cat >b/main.nk <<'NK'
!{ A = "Std/Artifact.nk", C = "Std/Codec.nk",
   page : Ref Text = "default", index : Ref (List Text) = "index" }
indexReader : A.Reader Store (List Text)
indexReader = A.Decode (C.decode (C.list C.text))
join = xs => foldList (x => y => "${x}${y}") "" xs
main = {
  decoded <- store (bind (load index) (xs => pure (join xs)));
  pure { default = page, index, decoded }
}
NK
[[ $(cat "$("$cli" build b/main.nk --inputs typed.lock)") == 'loaded: payload' ]]
[[ $(cat "$("$cli" build b/main.nk --inputs typed.lock --output decoded)") == 'loaded: payload' ]]
index=$("$cli" build b/main.nk --inputs typed.lock --output index)
# A separately loaded consumer shares only the interface module. It needs
# neither the provider code nor the representation of the persisted index.
cp "$root/tests/build/Index.nk" b/
cat >b/main.nk <<'NK'
!{ index : Store = "index", B = "Std/Build.nk", I = "Std/Interface.nk", Index = "Index.nk" }
main = {
  r = I.get Index.index { index };
  join = xs => foldList (x => y => "${x}${y}") "" xs;
  result <- store (B.map join (I.load r));
  pure (Exports [B.exportRef "default" result, I.export Index.index r])
}
NK
"$cli" add b/main.nk --inputs typed.lock --manifest imported.lock >imported.json
# Only index is forwarded. The consumer constructs its own default.
cmp <(grep '^index=' typed.lock) <(grep '^index=' imported.lock)
[[ $(cat "$("$cli" build b/main.nk --inputs typed.lock)") == 'loaded: payload' ]]
[[ $(cat "$("$cli" build b/main.nk index="store:$index")") == 'loaded: payload' ]]
if "$cli" build b/main.nk index="store:$src" 2>error; then exit 1; fi
grep -q 'invalid persisted data' error
echo 'typed persistence and invalid input rejection passed'

# Local writes, argv, permissions and observed filesystem products. An
# independent producer is exported as a Drv, a selection always as a Store.
"$cli" add "$root/tests/build/products.nk" shell="$shell" --manifest products.lock >products.json
cat >b/main.nk <<'NK'
!{ header : Store = "header", runtime : Store = "runtime", data : Drv = "data", tool : Drv = "tool", default : Drv = "default", B = "Std/Build.nk" }
main = {
  file = B.provided B.file header;
  pure (Exports [B.exportRef "header" file, ExportStore "runtime" runtime,
    ExportDrv "data" data, ExportDrv "tool" tool, ExportDrv "default" default])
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
!{ tools : Drv = "tools", B = "Std/Build.nk", P = "Std/Path.nk", T = "Std/Platform.nk",
   Perm = "Std/Permission.nk", Cmd = "Std/Process.nk" }
main = {
  env = B.environment Perm.build (T.Linux T.X86_64) "";
  cmd = Cmd.command (P.bin (P.store tools) "head") ["-c", "150000", "/dev/zero"];
  bind (B.workspaceBytes env "large-capture" (w => Cmd.capture w cmd [])) (r => pure { default = refStore r })
}
NK
tools=$(sed -n 's/^filesystem=drv://p' "$root/pkgs/naktam.lock")
large=$("$cli" build b/main.nk tools="$tools")
head -c 150000 /dev/zero | cmp - "$large"
echo 'large binary capture passed'
