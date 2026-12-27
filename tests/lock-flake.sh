#!/usr/bin/env bash
# Called by integration.sh with an absolute CLI path and a temporary directory.
set -euo pipefail
cli=$1
mkdir "$2/lock-test"
cd "$2/lock-test"
mkdir provider
cat >provider/flake.nix <<'NIX'
{
  outputs = { self }:
    let
      system = "x86_64-linux";
      pkg = name: derivation { inherit name system; builder = "/unused"; };
    in {
      packages.${system} = {
        editor = pkg "first";
        plugins.rust-extra = throw "discovery forced a package";
      };
      legacyPackages.${system} = {
        editor = pkg "second";
        plugins.some-name = pkg "nested";
      };
      editor = pkg "root";
      plugins.some-name = pkg "shadowed";
      plugins.root-only = throw "discovery forced a root member";
      plugins."not a member" = false;
      outPath = pkg "root-only";
      unused = throw "must not evaluate unrelated packages";
    };
}
NIX
cat >main.nk <<'NK'
!{ O = "Std/Object.nk",
   a : O.StoreRef = "nix:./provider#editor^out",
   b : O.StoreRef = "nix:./provider#plugins.some-name^out",
   c : O.StoreRef = "nix:./provider#outPath^out",
   d : O.StoreRef = "nix:./provider#.editor^out" }
main = pure { a, b, c, d }
NK
"$cli" lock --timings 2>timings || { cat timings >&2; exit 1; }
grep -q '4 targets, 2 nix eval calls' timings
for attr in editor plugins.some-name outPath .editor; do
    drv=$(nix eval --raw --apply 'p: p.drvPath' "./provider#$attr")
    grep -Fxq "nix:./provider#$attr^out=drv:$drv^out" naktam.lock
done
cp naktam.lock before.lock
sed 's/plugins.some-name/plugins.does-not-exist/' main.nk >broken.nk
if "$cli" lock broken.nk 2>error; then exit 1; fi
grep -q 'plugins.does-not-exist' error
cmp before.lock naktam.lock

# Pin a Git tree alongside the flake. A new local store simulates another
# machine without deleting anything from the developer's store.
git init -q --object-format=sha1 plugin
echo pinned >plugin/source
git -C plugin add source
git -C plugin -c user.name=Test -c user.email=test@example.org -c commit.gpgSign=false commit -qm snapshot
rev=$(git -C plugin rev-parse HEAD)
echo untracked >plugin/extra
key="git:file://$PWD/plugin#$rev/plugin"
sed -i "s|a : O.StoreRef|tree : O.StoreRef = \"$key\", a : O.StoreRef|; s/pure { a/pure { tree, a/" main.nk
"$cli" check
"$cli" lock
cp naktam.lock mixed.lock
export NIX_REMOTE="local?root=$PWD/empty-store"
if "$cli" sync --offline 2>error; then exit 1; fi
grep -q 'missing local inputs' error
"$cli" sync --locked
snapshot=$(sed -n 's/^git:.*=store://p' naktam.lock)
[[ $(cat "empty-store$snapshot/source") == pinned ]]
[[ ! -e "empty-store$snapshot/.git" && ! -e "empty-store$snapshot/extra" ]]
mv plugin gone
mv provider gone-too
"$cli" sync --locked
"$cli" sync --offline
cmp mixed.lock naktam.lock

# Named providers use the package root, not the cwd or src/. Restore both
# recipes into another empty store, then swap the flake for plain objects.
mv gone plugin
mv gone-too provider
mkdir src
cat >naktam.toml <<TOML
[package]
name = "Example"
[targets]
default = "Main.nk"
[inputs.tools]
type = "flake"
url = "./provider"
[inputs.plugin]
type = "git"
url = "file://$PWD/plugin"
rev = "$rev"
[inputs.unused]
type = "manifest"
path = "does-not-exist.lock"
TOML
sed -e "s|$key|input:plugin|" -e 's|nix:./provider#|input:tools#|g' main.nk >src/Main.nk
"$cli" check
"$cli" lock --timings 2>timings || { cat timings >&2; exit 1; }
grep -q '4 targets, 2 nix eval calls' timings
cp src/naktam.lock named.lock
grep -Fxq "input:plugin=store:$snapshot" named.lock
# Use the exact same keys through namespaces. Keep the unusual absolute
# installable as an explicit import. The unused manifest must not be opened.
cat >src/Main.nk <<'NK'
!{ O = "Std/Object.nk", tools = "input:tools^out",
   plugins = "input:tools#plugins^out", plugin = "input:plugin",
   unused = "input:unused", d : O.StoreRef = "input:tools#.editor^out" }
main = pure { tree = plugin, a = tools.editor, again = tools.editor,
              b = plugins["some-name"], c = tools.outPath, d }
NK
"$cli" lock --timings 2>timings || { cat timings >&2; exit 1; }
grep -q '4 targets, 2 nix eval calls' timings
cmp named.lock src/naktam.lock
# Discover the same keys transitively, with no entry lock to guide discovery.
# Two modules use the same editor and one forwards a nested module's exports.
rm src/naktam.lock
mkdir src/ui
cat >src/ui/Plugins.nk <<'NK'
!{ plugins = "input:tools#plugins^out", plugin = "input:plugin" }
{ tree = plugin, search = plugins["some-name"] }
NK
cat >src/Editing.nk <<'NK'
!{ P = "ui/Plugins.nk", tools = "input:tools^out" }
{ tree = P.tree, a = tools.editor, b = P.search }
NK
cat >src/Other.nk <<'NK'
!{ O = "Std/Object.nk", tools = "input:tools^out",
   d : O.StoreRef = "input:tools#.editor^out" }
{ again = tools.editor, c = tools.outPath, d }
NK
cat >src/Main.nk <<'NK'
!{ { tree, a, b } = "Editing.nk", { again, c, d } = "Other.nk" }
main = pure { tree, a, again, b, c, d }
NK
"$cli" check
"$cli" lock --timings 2>timings || { cat timings >&2; exit 1; }
grep -q '4 targets, 2 nix eval calls' timings
cmp named.lock src/naktam.lock
[[ ! -e src/ui/naktam.lock ]]
"$cli" freeze
"$cli" check --frozen
"$cli" graph >before.json
export NIX_REMOTE="local?root=$PWD/new-store"
"$cli" sync --locked
"$cli" sync --offline
cmp named.lock src/naktam.lock
# A second view of the same flake uses logical keys, but evaluates the
# prefixed target just once, including on a cold-store restore.
cat >>naktam.toml <<'TOML'
[inputs.plugins]
type = "flake"
url = "./provider"
prefix = "plugins"
output = "out"
TOML
cat >src/ui/Defaults.nk <<'NK'
!{ p = "input:plugins", tools = "input:tools^out" }
main = pure { a = p["some-name"], b = tools.plugins["some-name"] }
NK
entry=src/ui/Defaults.nk
"$cli" lock "$entry" --timings 2>timings || { cat timings >&2; exit 1; }
grep -q '1 targets, 1 nix eval calls' timings
cp src/ui/naktam.lock defaults.lock
selected=$(sed -n 's/^input:tools#plugins.some-name\^out=//p' named.lock)
grep -Fxq "input:plugins#some-name=$selected" defaults.lock
# Factoring the same declaration into forward references must neither
# invalidate the lock nor add pins for intermediate views.
sed -i '/^\[inputs.plugins\]/,$d' naktam.toml
cat >>naktam.toml <<'TOML'
[inputs.plugins]
from = "suite"
prefix = "plugins"
[inputs.suite]
from = "tools"
output = "out"
TOML
"$cli" check "$entry"
"$cli" lock "$entry" --timings 2>timings || { cat timings >&2; exit 1; }
grep -q '1 flakes, 1 targets, 1 nix eval calls' timings
cmp defaults.lock src/ui/naktam.lock
# Discovery is shallow, non-IFD and independent of acquisition. It sees the
# union of the ordinary lookup scopes but doesn't force even throwing members.
[[ $("$cli" inputs plugins --entry "$entry" --json) == '["some-name"]' ]]
[[ $("$cli" inputs plugins --entry "$entry" --refresh --search RUST --json) == '["rust-extra"]' ]]
[[ $(PATH= "$cli" inputs tools.plugins --entry "$entry" --json) == '["root-only","rust-extra","some-name"]' ]]
[[ $("$cli" inputs tools --entry "$entry" --refresh --search unused) == unused ]]
cmp defaults.lock src/ui/naktam.lock
NIX_REMOTE="local?root=$PWD/default-store" "$cli" sync --locked "$entry"
for change in 's/prefix = "plugins"/prefix = "other"/' 's/output = "out"/output = "dev"/'; do
    cp naktam.toml saved.toml
    sed -i "$change" naktam.toml
    if "$cli" check "$entry" 2>error; then exit 1; fi
    grep -q 'lock --update' error
    if "$cli" lock "$entry" 2>error; then exit 1; fi
    grep -q 'lock --update' error
    cmp defaults.lock src/ui/naktam.lock
    mv saved.toml naktam.toml
done
# The upstream object manifest contains producers, not selected outputs.
{ echo '# naktam.lock v2'; sed -n 's/^input:tools#\(.*\)\^out=\(drv:.*\)\^out$/\1=\2/p' named.lock; } >tools.lock
sed -i 's/type = "flake"/type = "manifest"/;s|url = "./provider"|path = "tools.lock"|' naktam.toml
if "$cli" sync --locked 2>error; then exit 1; fi
grep -q 'provider for' error
if "$cli" lock 2>error; then exit 1; fi
grep -q 'lock --update' error
cmp named.lock src/naktam.lock
mv provider gone-too
"$cli" lock --update
"$cli" lock "$entry" --update
diff <(tail -n+3 defaults.lock) <(tail -n+3 src/ui/naktam.lock)
mv tools.lock gone.lock
[[ $(PATH= "$cli" inputs plugins --entry "$entry" --json) == '["some-name"]' ]]
"$cli" sync --offline
"$cli" sync --offline "$entry"
"$cli" graph >after.json
cmp before.json after.json
diff <(tail -n+3 named.lock) <(tail -n+3 src/naktam.lock)
