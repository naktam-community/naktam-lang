# From Nix to Naktam

## Typed build composition without giving up the Nix store

> **The short version:** Naktam makes derivations, store outputs and package
> composition explicit values. It checks the wiring before asking Nix to build.

This is a self-contained presentation handout. It is written as a demo script:
show the code, run the commands, and let the graph answer the dependency
questions before a store path exists.

The examples use the repository checkout. Build the CLI once, then run every
command below from the repository root:

```sh
cargo build --locked -p naktam-cli
export PATH="$PWD/target/debug:$PATH"
```

No Nix store is needed for the first six steps. The last step is optional.

---

## 1. Start with the Nix model

A Nix build has four separate ideas:

```text
recipe ──evaluation──▶ derivation (.drv)
                           │ realization
                           ▼
                    store outputs: out, dev, ...
                           │ composition
                           ▼
                    another derivation
```

- A **recipe** says what to run: builder, arguments, environment, system and
  output names.
- A **derivation** is the registered, immutable build description. Its `.drv`
  path is itself a store object; it is not the built output.
- A **store output** is an immutable artifact such as `out` or `dev`.
- **Composition** decides which derivations consume which outputs.

Naktam keeps these distinctions visible in types:

| Nix concept | Naktam value | Meaning |
| --- | --- | --- |
| Derivation attributes | `B.Drv` | An editable recipe record |
| A derivation input or `.drv` identity | `Object.ProducerRef` | One opaque producer and its dependency context |
| `/nix/store/...` or `foo^dev` | `Object.StoreRef` / `Ref a` | One direct artifact or selected output |
| `${foo.out}` | `O.default foo` and `.path` | A path view that preserves the dependency edge |
| `builtins.derivation` / `runCommand` | `B.derive` / `B.bash` | Checked construction logic |
| `nix build` | `naktam build` | The explicit realization boundary |

The important distinction is this:

```text
B.Drv              = recipe description; safe to edit and pass to functions
Object.ProducerRef = producer identity; opaque and immutable
Object.StoreRef    = one artifact or selected output
```

Naktam does not turn a store path into a bag of mutable attributes. It also
does not pretend that `out` and `dev` are interchangeable strings.

---

## 2. Translate one derivation

Here is a small Nix derivation: run GNU Hello with Bash and save its output.

```nix
{ bash, hello }:
builtins.derivation {
  name = "my-greeting";
  system = "x86_64-linux";
  builder = "${bash.out}/bin/bash";
  args = [ "-c" ''${hello.out}/bin/hello > "$out"'' ];
}
```

The Naktam version is an ordinary checked program:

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

The mapping is direct:

- `bash` and `hello` are typed producer inputs.
- `O.default hello` selects the `out` output.
- `B.bash` creates a typed `B.Drv` recipe.
- `B.derive B.file recipe` describes a producer whose output is a file.
- The quoted `nix:nixpkgs#...` values are acquisition requests. They are
  symbolic during checking; they do not evaluate Nixpkgs.

Save that program as `demo.nk`, or inspect the checked-in copy:

```sh
naktam check examples/external/main.nk
naktam inspect examples/external/main.nk
```

Expected shape:

```text
inputs:
  bash: Drv input bash
  hello: Drv input hello
exports:
  default: Drv #0 my-greeting
#0 my-greeting (x86_64-linux)
  dependency: input bash (out)
  dependency: input hello (out)
  outputs: out
```

Nothing was built. We can still ask why the output depends on Hello:

```sh
naktam why examples/external/main.nk default input:hello
```

```text
default → input:hello: direct construction dependency
    input:hello: Drv^out at args[1] "<ref>/bin/hello > \"$out\""
```

The dependency survives interpolation. `<ref>` is a symbolic selected output,
not a guessed filename.

---

## 3. Change a recipe, not an identity

A recipe is ordinary Naktam data until it is derived. That makes package
customization explicit:

```haskell
makeGreeting = shell => tool => {
  command = "${(O.default tool).path}/bin/hello";
  recipe = B.bash shell "x86_64-linux" "greeting" "${command} > \"$out\"";
  B.derive B.file recipe
}

main = {
  greeting <- makeGreeting bash hello;
  pure { default = greeting }
}
```

This is the complete [composition example](../examples/external/stack.nk).
The function is the reusable package piece. `main` is the composition root:
it supplies Bash and Hello, then publishes one result.

Try changing `name` correctly by replacing the final expression:

```haskell
B.derive B.file (override recipe { name = "greeting-debug" })
```

Now try a typo:

```haskell
B.derive B.file (override recipe { naem = "greeting-debug" })
```

The checker rejects it instead of silently adding an unrelated field:

```text
override must preserve field `naem` and its type
```

This is not a new Nix evaluation rule hidden in the compiler. `override` is a
checked library operation over a known record shape.

---

## 4. Read outputs without making evaluation query the store

Suppose the first build creates the greeting, and the second build prefixes
it with `Build demo:`. In Nix, using `builtins.readFile` to obtain a value during
evaluation can force a derivation output and lead to import-from-derivation
behavior.

In Naktam, the read is an explicit construction step:

```haskell
original <- B.derive B.file recipe;
banner <- store {
  text <- readText (refStore original);
  pure "Build demo: ${text}"
};
pure { default = banner, original }
```

The [banner example](../examples/external/banner.nk) has two outputs:

- `original` preserves the first producer identity.
- `default` is a new persisted text artifact depending on `original`.

Inspect it without the file existing:

```sh
naktam inspect examples/external/banner.nk
naktam why examples/external/banner.nk default input:hello
```

The dependency path includes both stages:

```text
default → input:hello: transitive construction dependency
  default → original → input:hello
```

`check`, `graph`, `inspect` and `why` inspect symbolic shapes. They do not
open the input file, run a builder, query Nix or realize a staged output.
`naktam build` is the explicit point where Nix is asked to do those things.

---

## 5. Make outputs part of the type-level contract

Nix packages commonly expose several outputs. Headers might be in `dev`; a
shared library might be in `out`.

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

The [zlib example](../examples/external/zlib.nk) selects two outputs from one
producer:

```sh
naktam inspect examples/external/zlib.nk --library Packages=pkgs
```

```text
exports:
  default: Store input zlib^out
  headers: Store input zlib^dev
```

Now remove `dev` from `outputs` while leaving the consumer unchanged. The
checker rejects the call before Nix is involved:

```text
cannot establish evidence: Requires ["dev", "out"] ["out"]
```

The compiler has not inspected the external `.drv`, opened `zlib.h` or
proved the ABI. It has checked the contract declared by the Naktam adapter.
The provider assertion still has to be honest, but a missing declared output
cannot be hidden by a stringly-typed path.

---

## 6. Compose pieces and review the changed graph

Now scale the same idea up. The catalog has a graph like this:

```text
bootstrap tools ──▶ zlib ──▶ libpng
                         └──▶ libdeflate
```

The question is not just “did zlib change?” It is “which consumers received
the replacement?”

### Replace the plan before composing

```haskell
options = override Zlib.options { flags = ["-O2", "-static-libgcc"] }
zlib = override Zlib.plan { products = Zlib.productsWith options }
plans = override Catalog.defaults { zlib }
```

This is the equivalent of changing the package argument used by all
consumers. Compare the standard and shared variants:

```sh
naktam diff pkgs pkgs/shared.nk
```

```text
libdeflate: transitively affected → zlib (... "-O3" → "-O2")
libpng: transitively affected → zlib (... "-O3" → "-O2")
zlib: directly changed (... "-O3" → "-O2")
```

### Replace only one consumer

The local variant redirects only libpng:

```haskell
products <- B.collect (override jobs.standard {
  libpng = jobs.custom.libpng
});
```

```sh
naktam diff pkgs pkgs/local.nk
naktam why pkgs/local.nk --dependents zlib-custom
naktam why pkgs/local.nk libpng zlib-custom
```

```text
libdeflate: unchanged
libpng: directly changed (... zlib → zlib-custom)
zlib: unchanged
zlib-custom: added
```

This is the useful review result: the replacement is not merely present in
an attribute set; the report shows exactly which export points to it.

---

## 7. A small composition root instead of a large flake wrapper

A flake is a good distribution boundary. It can expose packages, dev shells,
checks and applications with a standard interface. But for a small build,
its wrapper often contains more ceremony than the composition itself:

```nix
{
  inputs.nixpkgs.url = "nixpkgs";

  outputs = { nixpkgs, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
    in {
      packages.${system}.default = import ./default.nix {
        inherit (pkgs) bash hello;
      };
    };
}
```

The Naktam composition root says the interesting part directly:

```haskell
!{ B = "Std/Build.nk", O = "Std/Object.nk",
   bash : O.ProducerRef = "nix:nixpkgs#bash",
   hello : O.ProducerRef = "nix:nixpkgs#hello" }

makeGreeting = shell => tool => {
  command = "${(O.default tool).path}/bin/hello";
  recipe = B.bash shell "x86_64-linux" "greeting" "${command} > \"$out\"";
  B.derive B.file recipe
}

main = {
  greeting <- makeGreeting bash hello;
  pure { default = greeting }
}
```

What moved where?

- The Nix store remains the execution and substitution backend.
- `nix:` imports identify external Nix producers.
- Naktam modules contain reusable package policy.
- `main` is the composition root and names its typed inputs.
- `inspect` and `diff` explain the graph before Nix evaluates an installable.
- `naktam.toml` and `naktam.package.lock` handle source packages separately
  from `naktam.lock`, the artifact manifest.

The claim is deliberately modest: Naktam is not “better than flakes” for
every project. Flakes are excellent when the goal is a conventional Nix
interface. Naktam is attractive when the goal is to make package composition,
output contracts and dependency changes easy to check and review.

---

## 8. Optional: let Nix realize the result

After the symbolic demo, let Nix do what Nix is good at:

```sh
naktam lock examples/external/banner.nk
naktam build examples/external/banner.nk
cat result
# Build demo: Hello, world!
```

To select the preserved first-stage output instead:

```sh
naktam build examples/external/banner.nk --output original
cat result
# Hello, world!
```

`lock` resolves the requested `nix:` installables. `build` registers the
checked graph and asks Nix to realize the selected export. Nix still provides
sandboxing, substitution, caching and store garbage collection.

---

## Closing line

> Nix gives us excellent immutable builds. Naktam makes the recipe, the
> output identity and the composition graph explicit enough to check before
> we build.
