#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
cli=$root/target/debug/naktam
tmp=$(mktemp -d)
cleanup() {
    # Local test stores contain read-only source directories. Only the
    # directories need to be writable to unlink their contents.
    find "$tmp" -type d -exec chmod u+w {} +
    rm -rf "$tmp"
}
trap cleanup EXIT
export NIX_CONFIG="allow-import-from-derivation = false
pure-eval = true
eval-cache = false"

# Compare batched acquisition with Nix's own installable lookup on a local flake.
bash tests/lock-flake.sh "$cli" "$tmp"
bash tests/export.sh "$cli" "$tmp"

# The default and explicit reduced paths must cover the whole corpus.
for file in tests/*.nk tests/machine/{actions,native-files}.nk pkgs/main.nk; do
    args=()
    if [[ $file == tests/copy.nk ]]; then args=(coreutils); fi
    "$cli" check "$file" "${args[@]}"
    "$cli" check --reduced "$file" "${args[@]}"
done
NAKTAM="$cli" python3 tests/elaboration.py
NAKTAM="$cli" python3 tests/math-foundations.py
if "$cli" check --compat tests/families.nk 2> "$tmp/error"; then exit 1; fi
grep -q -- "invalid input: --compat" "$tmp/error"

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
!{ B = "Std/Build.nk" }
main = pure { default = B.allocate evidence {
  name = "literal", system = "x86_64-linux", builder = "/bin/false",
  args = ["\${throw \"oops\"}", "\t\r\n\\\"🍵", "$"], env = { let = "\${1 + 1}" },
} }
NK
literal=$("$cli" emit "$tmp/literal.nk")
wrapped=$(nix eval --raw --expr "(($literal) {}).default.drvPath")
registered=$("$cli" add "$tmp/literal.nk" | python3 -c 'import json,sys;print(json.load(sys.stdin)["default"])')
[[ $wrapped == "$registered" ]]

# A cached path is only a hint. Exercise partial hits and the fixed-output
# case where changing the URL leaves the output path, but not the drv, equal.
(
    cd "$tmp"
    export XDG_CACHE_HOME="$tmp/cache" REAL_NIX="$(command -v nix)" CALLS="$tmp/calls"
    mkdir bin
    cat > bin/nix <<'SH'
#!/usr/bin/env bash
if [[ $1 == derivation ]]; then echo "$2" >> "$CALLS"; fi
exec "$REAL_NIX" "$@"
SH
    chmod +x bin/nix
    export PATH="$tmp/bin:$PATH"
    cat > reuse.nk <<'NK'
!{ B = "Std/Build.nk" }
main = {
  src = B.fetchurl "example.tar.gz" "https://example.invalid/a" "sha256-AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=";
  other = B.allocate evidence (B.recipe "independent" "x86_64-linux" "/bin/false" []);
  app = B.allocate evidence (B.recipe "consumer" "x86_64-linux" "/bin/false" [src.out]);
  pure { default = app, other = other }
}
NK
    first=$("$cli" add reuse.nk)
    [[ $(grep -c '^add$' calls) == 3 ]]
    : > calls
    [[ $("$cli" add reuse.nk) == "$first" && $(cat calls) == show ]]
    sed -i 's|invalid/a|invalid/b|' reuse.nk
    : > calls
    second=$("$cli" add reuse.nk)
    [[ $first != "$second" && $(grep -c '^add$' calls) == 2 ]]
    # A malformed index must not prevent registration or influence results.
    echo broken > "$XDG_CACHE_HOME"/naktam/*.json
    : > calls
    [[ $("$cli" add reuse.nk) == "$second" && $(grep -c '^add$' calls) == 3 ]]
)

# Register the source recipes, including fixed-output fetchers and shared
# dependencies, without compiling any of the packages in the normal suite.
python3 pkgs/bench.py --cli "$cli" --verify

# Exercise the actual argv adapter without downloading a compiler toolchain.
# The fixture supplies only the setup hooks this recipe needs.
mkdir "$tmp/phase"
cp pkgs/Phases.nk "$tmp/phase/"
cat > "$tmp/phase/main.nk" <<'NK'
!{ Object = "Std/Object.nk", tools : Object.ProducerRef = "tools", B = "Std/Build.nk", P = "Std/Path.nk", F = "Std/File.nk", Ph = "Phases.nk" }
main = {
  root = P.store tools;
  dir = P.dir P.work "space here";
  file = P.file dir "notes";
  changes = [
    F.MakeDir dir,
    F.Write file "a\nb\n",
    F.Replace file "a\nb" "$(literal)\n*",
    F.Write (P.file dir "empty") "",
  ];
  flags = Ph.Configure ["a b", "", "edits"] ["V=$(literal) *"];
  phases = Ph.prepare (P.bin root "bash") flags Nothing changes;
  pure { default = B.allocate evidence (B.process "x86_64-linux" "fixture" phases.command) }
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

# Compile and run a staged program with the same Linux ELF backend as Nix.
python3 tests/io.py "$cli"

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
