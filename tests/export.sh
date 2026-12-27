#!/usr/bin/env bash
# No network or external flake dependencies. Compare Nix's registration to
# the same graph submitted directly, including a named-output-only edge.
set -euo pipefail
cli=$1
native=$PWD/examples/native.nk
mkdir "$2/export"
cd "$2/export"
cat >main.nk <<'NK'
!{ B = "Std/Build.nk" }
main = {
  d = B.allocate evidence { name = "lib", system = "x86_64-linux", builder = "/unused",
                            args = [], outputs = ["out", "dev"] };
  dev = output d "dev";
  app = B.allocate evidence { name = "app", system = "x86_64-linux", builder = "/unused",
                              args = ["$HOME", dev.path], env = { HEADERS = dev.path } };
  pure { default = app, lib = d }
}
NK
"$cli" export flake --output .
"$cli" add >native.json
nix eval --json .#packages.x86_64-linux --apply 'ps: builtins.mapAttrs (_: p: p.drvPath) ps' >flake.json
cmp native.json flake.json

# An explicit input function accepts producer values, not path strings, and
# evaluating one package doesn't force the other one.
cat >manual.nk <<'NK'
!{ O = "Std/Object.nk", a : O.StoreRef = "nix:./example#lib^dev",
   b : O.StoreRef = "nix:./example#extra^out" }
main = pure { headers = a, extra = b }
NK
"$cli" export nix manual.nk --output manual.nix
cat >flake.nix <<'NIX'
{
  outputs = { self }:
    let
      lib = (import ./naktam.generated.nix {}).lib;
      call = a: (import ./manual.nix { inherit a; b = throw "not requested"; }).headers;
    in {
      correct = (call lib).outPath == lib.dev.outPath;
      invalid = (call (lib // { outPath = "/nix/store/forged"; })).outPath;
    };
}
NIX
[[ $(nix eval --json .#correct) == true ]]
if nix eval .#invalid 2>error; then exit 1; fi
grep -q 'assertion' error

# The published executable keeps its registration identity and can use a
# conventional binary cache, without a Naktam-specific substituter.
"$cli" export flake "$native" --output native
"$cli" add "$native" >native.json
nix eval --json ./native#packages.x86_64-linux --apply 'ps: builtins.mapAttrs (_: p: p.drvPath) ps' >flake.json
cmp native.json flake.json
out=$(nix build --no-link --print-out-paths ./native)
[[ $("$out") == 'Hello, Naktam!' ]]
nix copy --to "file://$PWD/cache" "$out"
[[ $(nix path-info --store "file://$PWD/cache" "$out") == "$out" ]]
