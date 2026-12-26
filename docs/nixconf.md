# From Nix to Naktam: which packages change if I override zlib?

You want to compile zlib with `-O2` instead of `-O3` **for libpng only**.
Another package, libdeflate, uses zlib in its tests. How do you know you
haven't changed that build too?

In Nixpkgs you might pass a replacement to one package with `.override`,
or change the package set with an overlay. Both are useful. The question
for a reviewer is **which dependency did each consumer actually get?**

Naktam replaces the language used to describe this build, not the Nix store.
We'll use existing Nixpkgs packages, make a wiring mistake the checker can
catch, then compare two versions of a 15-package build. We can do all three
without resolving a flake, fetching a source archive or building a package.

**Live demo:** [set up the CLI](../README.md#get-started) beforehand. Run
all commands from the repository root. For a short slot, start with
[the override comparison](#4-which-consumers-change), then try the
[missing output](#3-can-the-provider-supply-both-outputs). The only step
that needs a store after setup is the [optional build](#5-build-with-nix).

## 1. Translate one derivation

Start with the sort of job you'd write with `pkgs.runCommand`: run GNU
Hello and save its stdout in a file. Here's the Nix expression using
`builtins.derivation` so we can see the builder and arguments without
bringing in the rest of `stdenv`:

```nix
{ bash, hello }:
builtins.derivation {
  name = "my-greeting";
  system = "x86_64-linux";
  builder = "${bash.out}/bin/bash";
  args = [ "-c" ''${hello.out}/bin/hello > "$out"'' ];
}
```

Here's the [runnable Naktam version](../examples/external/main.nk):

```haskell
!{ B = "Std/Build.nk", O = "Std/Object.nk",
   bash : O.ProducerRef = "nix:nixpkgs#bash",
   hello : O.ProducerRef = "nix:nixpkgs#hello" }

main = {
  cmd = "${(O.default hello).path}/bin/hello";
  recipe = B.bash bash "x86_64-linux" "my-greeting" "${cmd} > \"$out\"";
  B.derive B.file recipe
}
```

Read the last three lines as a Nix `let … in …`: name two values, then
return an expression. `B` and `O` are bundled modules. The two other
imports describe **producers** (whole derivations). `nix:nixpkgs#hello`
tells `naktam lock` where to get one; it doesn't evaluate Nixpkgs here.

| In Nix | In this program |
| --- | --- |
| `${hello.out}` | `O.default hello` selects `out`. Its `.path` carries dependency context through interpolation, just as a Nix string can. |
| `builder` and `args` | `B.bash` fills in the Bash path and `["-c", script]` in an ordinary recipe record of type `B.Drv`. |
| `builtins.derivation attrs` | `B.derive B.file recipe` describes a producer and gives its result a file-path view. It doesn't register a `.drv`. |

**Predict the inputs.** If `hello` only appears inside a string, can we
still find the dependency?

```sh
naktam inspect examples/external
naktam why examples/external default input:hello
```

```text
default → input:hello: direct construction dependency
    input:hello: Drv^out at args[1] "<ref>/bin/hello > \"$out\""
```

`<ref>` stands for the selected output. It's not a guessed store path.
The input to `args[1]` is the script; Bash itself appears in `builder`.
Try `naktam why examples/external default input:bash` to see the difference.

### Make a mistake on purpose

In Nix, `attrs // { naem = "v2"; }` adds a field and leaves `name`
unchanged. Naktam distinguishes replacing a field from adding one. Try
this edit on a temporary copy:

```sh
demo=$(mktemp -d)
sed 's/B.derive B.file recipe/B.derive B.file (override recipe { naem = "v2" })/' \
  examples/external/main.nk > "$demo/main.nk"
naktam check "$demo/main.nk"
```

```text
override must preserve field `naem` and its type
```

Change `naem` to `name` in the copy and run `naktam inspect "$demo/main.nk"`.
Look for `default: Drv #0 v2`. You edited the **recipe** before deriving
anything. An imported `O.ProducerRef` is already an identity; it doesn't
expose a record of Nixpkgs attributes for `overrideAttrs`.

## 2. Read a build result without reading it during evaluation

Now put `NixCon: ` before the greeting. In Nix you could do that in a
second builder. If you instead use `builtins.readFile greeting` to get a
Nix string, forcing that string requires the output during evaluation
(import from derivation).

In [banner.nk](../examples/external/banner.nk) the imports and recipe stay
the same. Replace the last expression of the block with these lines:

```haskell
  original <- B.derive B.file recipe;
  banner <- store {
    text <- readText (refStore original);
    pure "NixCon: ${text}"
  };
  pure { default = banner, original }
```

`readText` describes a read of the selected artifact. The `<-` binds its
result for the following expression. `store` gives the new text its own
producer. The original file is still available as a separate export.

```sh
naktam inspect examples/external/banner.nk
naktam why examples/external/banner.nk default input:hello
```

```text
default → input:hello: transitive construction dependency
  default → original → input:hello
```

The plan already contains both producers. Naktam doesn't need the bytes
of the greeting to check the text operation or show that path. You wrote
the second step in the same language as the recipe, without writing a
second shell script. This example has a known graph; when file contents
determine future jobs, [inspection can stop at a deferred step](../BUILD.md#dynamic-exports-and-selectors).

## 3. Can the provider supply both outputs?

Nixpkgs users often need `zlib.dev` for headers and `zlib.out` for the
shared library. Naktam can select them directly with `O.select zlib "dev"`
and `O.select zlib "out"`. But what if a replacement only offers `out`?

The [zlib example](../examples/external/zlib.nk) uses the same
[adapter](../pkgs/ZlibInterface.nk) as the catalog's libpng build. It
asks the checker to verify the mapping against a list of promised outputs:

```haskell
!{ O = "Std/Object.nk", S = "Packages/Stdenv.nk", Z = "Packages/ZlibInterface.nk",
   zlib : O.ProducerRef = "nix:nixpkgs#zlib" }

main = {
  api = S.interface "z" "1" ["zlib.h", "zconf.h"];
  outputs = ["dev", "out"];
  keys = { headers = "dev", shared = "out" };
  z <- Z.split api outputs keys zlib;
  pure { default = z.shared, headers = z.headers }
}
```

`--library` points `Packages/` at the checked-in catalog source. The
lowercase `zlib` is a separate input from Nixpkgs.

```sh
naktam inspect examples/external/zlib.nk --library Packages=pkgs
```

```text
exports:
  default: Store input zlib^out
  headers: Store input zlib^dev
```

Two names, one producer, no copy. Now remove `dev` from the provider's
promise but leave the consumer unchanged:

```sh
demo=$(mktemp -d)
sed 's/outputs = .*/outputs = ["out"];/' examples/external/zlib.nk > "$demo/zlib.nk"
naktam check "$demo/zlib.nk" --library Packages=pkgs
```

```text
cannot establish evidence: Requires ["dev", "out"] ["out"]
```

This is where dependent types help: the **values** in `keys` and `outputs`
appear in the condition that must hold to call `Z.split`. The library asks
for that condition; the compiler has no special rule for zlib. A Nix
function could assert the same condition explicitly.

The checker proves consistency with the declared interface. It hasn't
inspected the external `.drv`, proved that `zlib.h` exists, or tested a
binary's ABI. A provider that promises the wrong thing can still fail at
build time.

## 4. Which consumers change?

Return to the opening question. This time we use the repository's
[15-package catalog](catalog.md), **not** the imported Nixpkgs zlib.
The recipes build from source using [pinned bootstrap tools](../pkgs/naktam.lock).
Both variants change the same flag in [Custom.nk](../pkgs/Custom.nk):

```haskell
options = override Zlib.options { flags = ["-O2", "-static-libgcc"] }
zlib = override Zlib.plan { products = Zlib.productsWith options }
plans = override Catalog.defaults { zlib }
```

**Replace the plan before composing the package set.** Like consumers
using `final.zlib` in an overlay, both consumers see the replacement.
[shared.nk](../pkgs/shared.nk) passes `Custom.plans` to `Catalog.constructWith`.

```sh
naktam diff pkgs pkgs/shared.nk
```

```text
  libdeflate: transitively affected → zlib (workspace[4].args[2]: "-O3" → "-O2")
  libpng: transitively affected → zlib (workspace[4].args[2]: "-O3" → "-O2")
  zlib: directly changed (workspace[4].args[2]: "-O3" → "-O2")
```

**Select just one consumer after composing both variants.** The Nixpkgs
analogy is `pkgs.libpng.override { zlib = customZlib; }` when `zlib` is a
package argument. [local.nk](../pkgs/local.nk) takes the custom libpng job
and keeps every other job from the standard set:

```haskell
products <- B.collect (override jobs.standard { libpng = jobs.custom.libpng });
```

```sh
naktam diff pkgs pkgs/local.nk
naktam why pkgs/local.nk --dependents zlib-custom
naktam why pkgs/local.nk libpng zlib-custom
```

```text
  libdeflate: unchanged
  libpng: directly changed (workspace[4].args[3]: zlib → zlib-custom)
  zlib: unchanged
  zlib-custom: added
```

```text
libpng → zlib-custom: direct construction dependency
    zlib-custom: Drv^out at workspace[4].args[3] (run gcc) "-I<ref>/include"
    89 more reference sites (use --all)
```

**Choose the local variant.** Only libpng depends on `zlib-custom`. The
report even shows the compiler argument that selects its headers. Check
the other side with `naktam why pkgs/local.nk libdeflate zlib`.

This compares build instructions and references, not cache hits or runtime
closures. A test-only dependency can affect a build without appearing in
its installed output. Use `nix why-depends` on realized outputs when the
question is what ships to users.

## 5. Build with Nix

Optional, on [x86-64 Linux with Nix](../README.md#build-with-nix) and
flakes enabled. Use the banner from step 2, not the catalog:

```sh
naktam lock examples/external/banner.nk
naktam build examples/external/banner.nk
cat result                               # NixCon: Hello, world!
naktam build examples/external/banner.nk --output original
cat result                               # Hello, world!
```

`lock` evaluates the requested flake installables and writes the pins beside
the entry in `examples/external/naktam.lock`. `build` registers derivations
and asks Nix to realize the selected export. Nix still handles substitution,
sandboxing and reuse. To register without building, use
[`naktam add`](usage.md#from-a-program-to-a-build).

**When is this worth it?** For a single `runCommand`, the Nixpkgs helper
is shorter. For a package set where different consumers require different
outputs or variants, Naktam lets you reject inconsistent wiring and review
the exact dependency changes before involving the store. You can keep
existing Nixpkgs producers at the boundary and move just the composition
you want to check.
