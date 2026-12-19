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
