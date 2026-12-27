# From Nix to Naktam

**Can we tell which packages a change affects before we build anything?**

We'll start with a single `.drv`, change a dependency in a 15-package
catalog, then assemble three outputs from one greeting. Naktam describes
and checks the graph. Nix still realizes it.

Run the examples from the repository root with `naktam` on `PATH`.
On x86-64 Linux, use `nix shell .` or [build the CLI with Cargo](../README.md#get-started).
After setup, only the final build needs Nix.

---

## What does “the package” mean?

```text
                         ┌─ out ──▶ shared library for a linker
recipe ──▶ zlib.drv ─────┤
                         └─ dev ──▶ headers for a compiler
```

- A **recipe** describes a builder, arguments, platform and output names.
- A **derivation** is an immutable build description. The `.drv` file is
  itself a store object, distinct from the files produced by the build.
- An **output selection** names a result of that derivation. You can ask
  for `dev` before the headers exist locally.

**Composition** connects those selections to other recipes. **Realization**
makes the requested objects available, by substitution or by building.

---

## Three values you can pass to a function

`B` is `Std.Build`. `O` is `Std.Object`.

| Expression | Type | What you can do with it |
| --- | --- | --- |
| `recipe` | `B.Drv` | Make a revised record with `override`. |
| `d = B.allocate evidence recipe` | `O.ProducerRef` | Refer to the whole producer. |
| `O.select d "dev"` | `O.StoreRef` | Pass on this particular output. |

A direct store object, such as an imported source file, can also be an
`O.StoreRef`. It needn't have a producer in our graph.

Both `out` and `dev` have the same raw reference type. Their **identities**
differ. We'll see how a library adds a stronger contract for headers.

---

## One job in Nix

Run GNU Hello with Bash and put its stdout in a file. Here's the job
underneath a `runCommand`-style helper, written as `default.nix`:

```nix
{ bash, hello }:
builtins.derivation {
  name = "my-greeting";
  system = "x86_64-linux";
  builder = "${bash.out}/bin/bash";
  args = [ "-c" ''${hello.out}/bin/hello > "$out"'' ];
}
```

Bash appears in `builder`. Hello appears only inside the script.
**Can we find both dependencies without running the script?**

---

## The same job in Naktam

[examples/external/main.nk](../examples/external/main.nk)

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

`nix:` says where to get a producer **when we lock**. `B.bash` fills in
`builder` and `args`. `B.derive B.file` combines producer creation with a
file-path view of its result. No `.drv` has been registered.

---

## Follow the string back to its producer

```sh
naktam check examples/external
naktam inspect examples/external
naktam why examples/external default input:hello
```

```text
default → input:hello: direct construction dependency
    input:hello: Drv^out at args[1] "<ref>/bin/hello > \"$out\""
```

```sh
naktam why examples/external default input:bash
```

```text
default → input:bash: direct construction dependency
    input:bash: Drv^out at builder "<ref>/bin/bash"
```

Like a Nix string, interpolated text carries dependency context. `<ref>`
marks a selected output. Typing a literal path wouldn't create that edge.

---

## Change the recipe, not the producer

Nix's `attrs // { naem = "v2"; }` adds a new field. If we intended to
replace `name`, that's an easy mistake to miss.

Try the same typo in a temporary copy of the greeting:

```sh
demo=$(mktemp -d)
sed 's/B.derive B.file recipe/B.derive B.file (override recipe { naem = "v2" })/' \
  examples/external/main.nk > "$demo/main.nk"
naktam check "$demo/main.nk"
```

```text
override must preserve field `naem` and its type
```

Fix `naem` to `name` and run `naktam inspect "$demo/main.nk"`.
The revised recipe produces `v2`. An imported `.drv` doesn't give us
its original recipe to edit.

---

## What if we need the file's contents?

In Nix, forcing `builtins.readFile greeting` needs the output during
**evaluation**. We could instead read it in a second builder.

In [banner.nk](../examples/external/banner.nk), replace the last expression
of `main` with a second step written in Naktam itself:

```haskell
  original <- B.derive B.file recipe;
  banner <- store {
    text <- readText (refStore original);
    pure "Build demo: ${text}"
  };
  pure { default = banner, original }
```

`<-` binds a computation's result. `readText` describes a future read;
`store` gives the new text its own identity. `original` still points to
the first producer.

---

## The read can wait. The dependency is already known.

```sh
naktam why examples/external/banner.nk default input:hello
```

```text
default → input:hello: transitive construction dependency
  default → original → input:hello
```

```text
Bash ──┐
       ├──▶ original ──▶ read, prefix, persist ──▶ default
Hello ─┘
```

We know which file to read without knowing its contents. If the contents
instead decide **which jobs to create**, inspection can report a deferred
step rather than guessing the rest of the graph.

---

## Can this zlib supply both outputs?

[examples/external/zlib.nk](../examples/external/zlib.nk)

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

```sh
naktam inspect examples/external/zlib.nk --library Packages=pkgs
```

```text
exports:
  default: Store input zlib^out
  headers: Store input zlib^dev
```

Two exports. One imported producer. No copies.

---

## Remove `dev` from the promise

Keep the request for headers, but offer only `out`:

```sh
demo=$(mktemp -d)
sed 's/outputs = .*/outputs = ["out"];/' examples/external/zlib.nk > "$demo/zlib.nk"
naktam check "$demo/zlib.nk" --library Packages=pkgs
```

```text
cannot establish evidence: Requires ["dev", "out"] ["out"]
```

This is where dependent types earn their keep. The [library function
`Z.split`](../pkgs/ZlibInterface.nk) requires the actual names in `keys`
to be members of `outputs`. The compiler needs no special rule for zlib.

**Limit:** this checks the declared contract. It doesn't inspect the
external `.drv`, open `zlib.h` or verify a binary's ABI.

---

## Change zlib for libpng only

Now use our [15-package source catalog](../pkgs/Catalog.nk), not the
imported zlib. Both libpng and libdeflate consume zlib. We want `-O2`
instead of `-O3` for the zlib used by **libpng only**.

```text
                      ┌──▶ libpng
standard zlib (-O3) ──┤
                      └──▶ libdeflate tests
```

[Custom.nk](../pkgs/Custom.nk) changes the library compiler flags:

```haskell
options = override Zlib.options { flags = ["-O2", "-static-libgcc"] }
zlib = override Zlib.plan { products = Zlib.productsWith options }
plans = override Catalog.defaults { zlib }
```

Do we replace the plan for everyone, or select one job built from it?

---

## Replace the plan before composition

```sh
naktam diff pkgs pkgs/shared.nk
```

```text
  libdeflate: transitively affected → zlib (workspace[4].args[2]: "-O3" → "-O2")
  libpng: transitively affected → zlib (workspace[4].args[2]: "-O3" → "-O2")
  zlib: directly changed (workspace[4].args[2]: "-O3" → "-O2")
```

Like two packages taking `final.zlib` from an overlay, both consumers
see the replacement. The edit is one flag. The effect reaches three exports.

**That's too broad.**

---

## Select one job after composition

[local.nk](../pkgs/local.nk) keeps the standard jobs except for libpng:

```haskell
products <- B.collect (override jobs.standard { libpng = jobs.custom.libpng });
```

```sh
naktam diff pkgs pkgs/local.nk
naktam why pkgs/local.nk --dependents zlib-custom
```

```text
  libdeflate: unchanged
  libpng: directly changed (workspace[4].args[3]: zlib → zlib-custom)
  zlib: unchanged
  zlib-custom: added
```

```text
dependents of zlib-custom:
  libpng: direct
```

This is a **build dependency** report, not a cache prediction or a
runtime closure. A test dependency matters even if it never ships.

---

## Back to our greeting: one producer, two readers

Let's publish the original file, a banner and a log line. All three
should share the same invocation of GNU Hello.

```text
                         ┌──▶ banner    Build demo: Hello, world!
Hello ──▶ original ──────┤
             │           └──▶ log       [hello] Hello, world!
             └──────────────▶ default   Hello, world!
```

The reusable pieces are a job that produces a file and a function that
prefixes its contents. What should the project that connects them look like?

---

## A flake exposing those three packages

Use the Nix function from earlier as `default.nix`:

```nix
{
  inputs.nixpkgs.url = "nixpkgs";
  outputs = { nixpkgs, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      original = import ./default.nix { inherit (pkgs) bash hello; };
      prefix = name: label: pkgs.runCommand name { inherit label; } ''
        printf '%s' "$label" > "$out"
        cat ${original} >> "$out"
      '';
    in {
      packages.${system} = {
        default = original;
        banner = prefix "banner" "Build demo: ";
        log = prefix "log" "[hello] ";
      };
    };
}
```

Nix already lets us share `original`. What changes when we make the
interface between the jobs explicit?

---

## A checked Naktam module

[examples/external/Greeting.nk](../examples/external/Greeting.nk)

```haskell
!{ B = "Std/Build.nk", O = "Std/Object.nk", P = "Std/Path.nk" }

File = P.Path P.Store P.File

greeting : O.ProducerRef -> O.ProducerRef -> Build (Ref File)
greeting = shell => tool => {
  command = "${(O.default tool).path}/bin/hello";
  recipe = B.bash shell "x86_64-linux" "greeting" "${command} > \"$out\"";
  B.derive B.file recipe
}

prefix : Text -> Ref File -> Build (Ref Text)
prefix = label => file => store {
  text <- readText (refStore file);
  pure "${label}${text}"
}

{ greeting, prefix }
```

`prefix` takes a file reference, not a producer or a string spelling a path.
Neither function chooses where to get Bash or GNU Hello.

---

## The entire project entry

[examples/external/stack.nk](../examples/external/stack.nk)

```haskell
!{ G = "Greeting.nk", O = "Std/Object.nk",
   bash : O.ProducerRef = "nix:nixpkgs#bash",
   hello : O.ProducerRef = "nix:nixpkgs#hello" }

main = {
  original <- G.greeting bash hello;
  banner <- G.prefix "Build demo: " original;
  log <- G.prefix "[hello] " original;
  pure { default = original, banner, log }
}
```

A flake gives Nix clients a standard interface. Here we only need to
choose two providers, connect three jobs and name the results. The
platform and builder details live in the module, not in `main`.

---

## Did we really share the greeting?

```sh
naktam inspect examples/external/stack.nk
naktam why examples/external/stack.nk --dependents default
```

```text
exports:
  banner: Store #1 naktam-text-v1^out
  default: Drv #0 greeting
  log: Store #2 naktam-text-v1^out
```

```text
dependents of default:
  banner: direct
  log: direct
```

`default` is a project export, not a fourth job. Both readers depend on
`#0`'s `out`. Neither depends on the other.

---

## One last edit: change `[hello]` to `[info]`

Predict the affected exports, then compare two copies:

```sh
demo=$(mktemp -d)
cp examples/external/Greeting.nk "$demo/"
cp examples/external/stack.nk "$demo/stack.nk"
sed 's/\[hello\]/[info]/' "$demo/stack.nk" > "$demo/info.nk"
naktam diff "$demo/stack.nk" "$demo/info.nk"
```

```text
exports:
  banner: unchanged
  default: unchanged
  log: directly changed (image: …)
```

Only the log writer changed. We answered the opening question without
resolving a flake or running a builder.

---

## Optional: let Nix realize the result

On x86-64 Linux with `nix-command` and `flakes` enabled:

```sh
naktam lock examples/external/stack.nk
naktam build examples/external/stack.nk --output banner
cat result    # Build demo: Hello, world!
naktam build examples/external/stack.nk --output log
cat result    # [hello] Hello, world!
naktam build examples/external/stack.nk
cat result    # Hello, world!
```

`lock` resolves the two Nixpkgs installables into `naktam.lock` beside
the entry. `add` can register derivations without building. `build`
registers what's needed and asks Nix to realize the selected export.

**Naktam checks what we connected. Nix makes the result available.**
