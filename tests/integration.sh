#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export NIX_CONFIG="plugin-files = $PWD/target/debug/naktam.so
allow-import-from-derivation = false
pure-eval = true
eval-cache = false"
[[ $(nix eval --expr 'builtins ? naktam') == true ]]
# The native entry point must preserve source locations on verifier failures.
if error=$(nix eval --expr 'builtins.naktam {
    src = builtins.toFile "invalid.nk" "main : Nat\nmain = True";
    inputs = {};
}' 2>&1); then
    echo "invalid program was accepted" >&2
    exit 1
fi
[[ $error == *'<naktam>:2:8: Type mismatch'* ]] || { echo "$error" >&2; exit 1; }
# A bad inferred type argument must also fail at the native verification gate.
if error=$(nix eval --expr 'builtins.naktam {
    src = builtins.toFile "bad-implicit.nk" "discard : {a : Type} -> a -> Nat\ndiscard = x => 0\np : 0 === 0\np = Refl\nmain = discard p";
    inputs = {};
}' 2>&1); then
    echo "invalid core program was accepted" >&2
    exit 1
fi
[[ $error == *'<naktam>:5:1: core check failed:'* ]] || { echo "$error" >&2; exit 1; }
for name in default greeting modular; do
    result=$(nix build --no-link --print-out-paths "./examples#$name")
    [[ $(cat "$result") == 'Hello, world!' ]]
done
# A dirty git+file URL lacks a locked revision. The path snapshot has a
# narHash, so getFlake can still read the same examples lock in pure mode.
examples=$(nix flake metadata --json "path:$PWD/examples" | python3 -c 'import sys,json; print(json.dumps(json.load(sys.stdin)["url"]))')
input() {
    nix eval --raw --expr "(builtins.getFlake $examples).inputs.nixpkgs.legacyPackages.x86_64-linux.$1.drvPath"
}
bash_drv=$(input bash)
hello_drv=$(input hello)
standalone=$(target/debug/naktam add examples/main.nk bash="$bash_drv" hello="$hello_drv")
for name in default greeting modular; do
    if [[ $name == modular ]]; then
        standalone=$(target/debug/naktam add examples/modular.nk bash="$bash_drv" hello="$hello_drv")
    fi
    plugin=$(nix eval --raw "./examples#$name.drvPath")
    other=$(python3 -c 'import json,sys;print(json.load(sys.stdin)[sys.argv[1]])' "$name" <<<"$standalone")
    [[ $plugin == "$other" ]] || { echo "$name: $plugin != $other"; exit 1; }
    echo "$name: $plugin"
done
