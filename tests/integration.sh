#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
cli=$root/target/debug/naktam
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export NIX_CONFIG="allow-import-from-derivation = false
pure-eval = true
eval-cache = false"

# The example flake must work from the checked-in wrappers alone.
for file in main modular; do
    "$cli" emit "examples/$file.nk" > "$tmp/$file.nix"
    diff -u "examples/$file.nix" "$tmp/$file.nix"
done

# Resolve the demo inputs once, outside Naktam. Build by .drv path first.
inputs=(bash="$(nix eval --raw .#devShells.x86_64-linux.demo.bashDrv)"
        hello="$(nix eval --raw .#devShells.x86_64-linux.demo.helloDrv)")
mkdir "$tmp/project"
cp examples/*.nk "$tmp/project/"
(
    cd "$tmp/project"
    "$cli" lock "${inputs[1]}" "${inputs[0]}"
    diff -u "$root/examples/naktam.lock" naktam.lock
    "$cli" check
    "$cli" emit | diff -u "$root/examples/main.nix" -
)
for name in default greeting modular; do
    file=examples/main.nk
    args=()
    if [[ $name == modular ]]; then file=examples/modular.nk; args=(modular.nk); fi
    if [[ $name != default ]]; then args+=(--output "$name"); fi
    direct=$(cd "$tmp/project" && "$cli" build "${args[@]}")
    [[ $(readlink "$tmp/project/result") == "$direct" && $(cat "$direct") == 'Hello, world!' ]]
    registered=$("$cli" add "$file" "${inputs[@]}" | python3 -c 'import json,sys;print(json.load(sys.stdin)[sys.argv[1]])' "$name")
    wrapped=$(nix eval --raw "./examples#$name.drvPath")
    [[ $wrapped == "$registered" ]] || { echo "$name: $wrapped != $registered" >&2; exit 1; }
    [[ $(nix build --no-link --print-out-paths "./examples#$name") == "$direct" ]]
    echo "$name: $registered"
done

# A Naktam literal must never be executed as a Nix interpolation. Check the
# entire derivation, including escape sequences and an environment key.
cat > "$tmp/literal.nk" <<'NK'
main = { default = drv {
  name = "literal", system = "x86_64-linux", builder = "/bin/false",
  args = ["\${throw \"oops\"}", "\t\r\n\\\"🍵", "$"], env = { let = "\${1 + 1}" },
} }
NK
literal=$("$cli" emit "$tmp/literal.nk")
wrapped=$(nix eval --raw --expr "(($literal) {}).default.drvPath")
registered=$("$cli" add "$tmp/literal.nk" | python3 -c 'import json,sys;print(json.load(sys.stdin)["default"])')
[[ $wrapped == "$registered" ]]

# Register the source recipes, including fixed-output fetchers and shared
# dependencies, without compiling any of the packages in the normal suite.
python3 pkgs/bench.py --cli "$cli" --verify

# Exercise the actual argv adapter without downloading a compiler toolchain.
# The fixture supplies only the setup hooks this recipe needs.
mkdir "$tmp/phase"
cp pkgs/Phases.nk "$tmp/phase/"
cat > "$tmp/phase/main.nk" <<'NK'
!{ B = "Std/Build.nk", P = "Std/Path.nk", F = "Std/File.nk", Ph = "Phases.nk" }
main = inputs => {
  tools = P.store inputs.tools;
  dir = P.dir P.work "space here";
  file = P.file dir "notes";
  changes = [
    F.MakeDir dir,
    F.Write file "a\nb\n",
    F.Replace file "a\nb" "$(literal)\n*",
    F.Write (P.file dir "empty") "",
  ];
  flags = Ph.Configure ["a b", "", "edits"] ["V=$(literal) *"];
  phases = Ph.prepare (P.bin tools "bash") flags None changes;
  { default = package (B.process "x86_64-linux" "fixture" phases.command) }
}
NK
cat > "$tmp/phase/setup" <<'SH'
substituteInPlace() {
    [[ $2 == --replace-fail && $(<"$1") == "$3" && $3 == $'a\nb' ]]
    printf '%s' "$4" > "$1"
}
genericBuild() {
    [[ ${#configureFlagsArray[@]} == 3 && ${configureFlagsArray[0]} == 'a b' ]]
    [[ ${configureFlagsArray[1]} == '' && ${configureFlagsArray[2]} == edits ]]
    [[ ${#makeFlagsArray[@]} == 1 && ${makeFlagsArray[0]} == 'V=$(literal) *' ]]
    postPatch
    [[ $(<"space here/notes") == $'$(literal)\n*' && -f 'space here/empty' && ! -s 'space here/empty' ]]
}
SH
(
    cd "$tmp/phase"
    "$cli" graph main.nk tools | stdenv="$PWD" python3 -c '
import json, subprocess, sys
args = json.load(sys.stdin)["nodes"][0]["args"]
subprocess.run(["bash", *("".join(p["Literal"] for p in arg) for arg in args)], check=True)'
)

# Exercise the actual native adapter, not a reimplementation of its protocol.
mkdir "$tmp/task"
cp pkgs/Native.nk "$tmp/task/"
cat > "$tmp/task/main.nk" <<'NK'
!{ Native = "Native.nk", T = "Std/Task.nk", P = "Std/Path.nk",
   Cmd = "Std/Process.nk", L = "Std/List.nk", B = "Std/Build.nk" }
main = inputs => {
  jobs = T.parallelBy (x => x) "first" ["second", "third"];
  steps = L.append (T.map (x => Cmd.command (P.tool "job") [x, "join", "", "arg spawn"]) jobs)
    (T.serial [Cmd.command (P.tool "link") []]);
  command = Native.prepare (P.bin (P.store inputs.tools) "bash") steps;
  { default = package (B.process "x86_64-linux" "task-test" command) }
}
NK
cat > "$tmp/task/setup" <<'SH'
set -eu
runPhase() { echo "$1" >> phases; }
job() {
    [[ $# == 4 && $2 == join && -z $3 && $4 == 'arg spawn' ]] || exit 20
    if [[ $NIX_BUILD_CORES == 1 ]]; then
        echo "$1" >> order
    elif [[ $1 == third ]]; then
        [[ -f first.done || -f second.done ]] || exit 21
    else
        # Both workers must be running; the outer timeout catches deadlocks.
        touch "$1.ready"
        until [[ -f first.ready && -f second.ready ]]; do sleep 0.01; done
        if [[ $1 == first && $FAIL == yes ]]; then exit 17; fi
    fi
    touch "$1.done"
}
link() {
    [[ -f first.done && -f second.done && -f third.done ]] || exit 22
    touch linked
}
SH
(
    cd "$tmp/task"
    "$cli" graph main.nk tools | stdenv="$PWD" python3 -c '
import json, os, pathlib, subprocess, sys
args = json.load(sys.stdin)["nodes"][0]["args"]
cmd = ["bash", *("".join(p["Literal"] for p in arg) for arg in args)]
for cores, fail in [(2, "no"), (1, "no"), (2, "yes")]:
    work = pathlib.Path(f"{cores}-{fail}")
    work.mkdir()
    env = dict(os.environ, NIX_BUILD_CORES=str(cores), FAIL=fail)
    result = subprocess.run(cmd, cwd=work, env=env, timeout=10)
    assert (work / "second.done").exists()
    assert (work / "linked").exists() == (fail == "no")
    assert result.returncode == (17 if fail == "yes" else 0), result
    phases = (work / "phases").read_text().splitlines()
    assert phases == (["unpackPhase"] if fail == "yes" else ["unpackPhase", "fixupPhase"])
    if cores == 1:
        assert (work / "order").read_text().splitlines() == ["first", "second", "third"]'
)

# A single store input and no shell: Nix must rewrite the output placeholder
# in cp's argv. Check it against the evaluator as well as running the result.
src=$(nix flake archive --json --no-write-lock-file . | python3 -c 'import json,sys;print(json.load(sys.stdin)["inputs"]["nixpkgs"]["path"])')
pkgs="path:$src#legacyPackages.x86_64-linux"
coreutils=$(nix eval --offline --raw "$pkgs.coreutils.drvPath")
copy=$("$cli" emit tests/copy.nk coreutils)
wrapped=$(nix eval --offline --raw "$pkgs" --apply "p: (($copy) { inherit (p) coreutils; }).default.drvPath")
registered=$("$cli" add tests/copy.nk coreutils="$coreutils" | python3 -c 'import json,sys;print(json.load(sys.stdin)["default"])')
[[ $registered == "$wrapped" ]]
exe=$(nix build --no-link --print-out-paths "$registered^out")
# Coreutils dispatches on argv[0]; the raw store name is not a program name.
ln -s "$exe" "$tmp/true"
"$tmp/true"
