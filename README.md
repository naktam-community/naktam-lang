# Naktam

Naktam is a pure, dependently typed language for constructing immutable software.
**Naktam describes computations; the Nix store realizes them.** Construction
entry points transform named collections of `Store` and `Drv` references.
Ordinary modules can compute arbitrary checked values. Recipes and policy are
ordinary Naktam data; opaque references preserve identity and dependencies.

Evaluation computes values, graphs and programs without consulting the store.
Use `Build` for file and process operations as well as pure composition.
Only explicit realization executes a builder. Neither
checking nor building requires a Nix-language evaluator.

See [Build semantics, supported native operations and backend tests](BUILD.md)
for typed persistence and the [module-discovery project](examples/modules/main.nk).

## Quick start

With `naktam`, a Nix CLI supporting derivation JSON v4 and the two
[example pins](examples/naktam.lock) provisioned on `x86_64-linux`:

```sh
cd examples
naktam check              # silent on success
naktam graph              # symbolic JSON, no store access
naktam inspect            # readable dependencies from the same graph
naktam build
cat result                # Hello, world!
naktam build --output greeting
cd ..
```

No shell activation, flake evaluation or generated wrapper is required.
`naktam build` reads [main.nk](examples/main.nk) and the sibling lock.
Acquisition is separate: use an existing store, copy closures from another
store or use `nix develop .#demo` as an optional development provider. For the
CLI alone use `nix shell .` or `nix run . -- --help`. With Rust and no Nix,
try `cargo run --locked -p naktam-cli -- eval tests/tree.nk`. Only `lock`,
`add` and `build` invoke Nix.

### Write a construction

Start with a function such as `label = s => "source: ${s}"`. Given an
immutable input `p.source`, `bind (readText p.source) (s => pure (label s))`
describes how to obtain the labelled text. `store` gives that result its
own identity. Pass `refStore r` to a consumer without reading the file.
See [a complete project](examples/persist.nk) and the [authoring guide](BUILD.md#authoring-a-construction)
for scoped files, structured commands and persistent software products.

The [static module example](examples/modules/static.nk) and [runtime version](examples/modules/main.nk)
use the same checked [compile and link functions](examples/modules/Modules.nk).
Try `naktam graph examples/modules/static.nk cc=store:/nix/store/cc sources=store:/nix/store/src`
with symbolic inputs. [The unified catalog](pkgs/unified.nk) applies the
same Build model to six packages, including zlib and its consumers.

### Compile a standalone executable (advanced)

On Linux x86-64, [examples/native.nk](examples/native.nk) prints a greeting using a native write to stdout. It needs no Nix store, external assembler, linker, system headers or C/C++ compiler:

```sh
cargo build --locked --release -p naktam-cli
target/release/naktam native examples/native.nk --output ./hello-native
./hello-native   # Hello, Naktam!
```

`native` writes the ELF atomically and prints its argument list as JSON (`[]` here). It does **not** run the result. `main` must return a compiled `Std.Machine.Program`, for example from `Std.IO.compile`, or a closed pure `Build` of one. Programs with store references in their arguments need a Nix derivation instead. Only execute trusted programs: standalone binaries run with your permissions, outside the Nix sandbox.

### Pin a project's inputs

`main = inputs => inputs` forwards the exact objects it receives, with no
new graph nodes. `Drv` describes a construction; `Store` refers to an immutable
artifact, either a direct store object or a producer's selected output.
Derivation-only inputs retain `Packages keys`. Mixed inputs use a record
with the actual field types. Text cannot create either kind of reference.

Use `naktam lock` with the **complete** set of bindings. Local acquisition must
be explicit, for example `nix store add ./source.txt`. These are the v2 forms
(paths abbreviated):

```text
# naktam.lock v2
compiler=drv:/nix/store/…-gcc.drv
headers=drv:/nix/store/…-zlib.drv^dev
source=store:/nix/store/…-source.txt
```

The `drv:` form without a selection denotes a `Drv`; the other two bindings
are `Store`. Even a `.drv` **file used as data** is `store:`, not `drv:`.
Repeated selectors such as `drv:/nix/store/…-generator.drv.drv^out^dev`
use a v3 manifest. Only the final selector describes the artifact. See
[dynamic exports](BUILD.md#dynamic-exports-and-selectors) for the distinction
between registering a selector and realizing a manifest of original identities.
`naktam lock` validates the available roots and their selections, then atomically replaces
`naktam.lock`. Bare `KEY=/nix/store/….drv` arguments and v1 locks remain
valid derivation inputs. Pure commands use names and kinds, not store contents.

- With no filename the entry is `main.nk`. The lock is **beside the entry**, not in parent directories. A missing sibling lock means no inputs.
- Explicit inputs replace the entire sibling lock for one invocation. For example, `naktam check examples/main.nk bash hello` only needs names for `Drv` fields. `--inputs FILE` instead loads a required manifest; it does not merge bindings.
- **Manifests identify objects, not their availability.** They are not GC roots. Another machine needs the store objects, derivation closures or appropriate substitutes.

### From a program to a build

Here is a project with a provisioned Bash derivation and an immutable file.
The first project need not build its outputs before sharing them:

```haskell
-- project-a/main.nk
!{ B = "Std/Build.nk" }
main = inputs => {
  spec = B.bash inputs.bash "x86_64-linux" "example" "echo body > $out; echo header > $dev";
  lib = drv (B.withOutputs ["out", "dev"] spec);
  { library = lib, headers = output lib "dev", source = inputs.source }
}
```

```haskell
-- project-b/main.nk
main = inputs => { default = inputs.headers, source = inputs.source }
```

```sh
naktam add project-a/main.nk --manifest objects.lock
naktam inspect project-b/main.nk --inputs objects.lock
naktam build project-b/main.nk --inputs objects.lock
naktam build project-b/main.nk --inputs objects.lock --output source
```

`add` registers reachable derivations without realizing them. It prints JSON
(bare paths for `Drv`, tagged strings for `Store`) and optionally writes a
sorted, atomically replaced manifest. Project B needs neither A's code nor
its evaluator. `--output` chooses an **export**. A derivation export builds
`out`; a selected artifact builds its named output; a direct artifact is
linked unchanged. The CLI prints the concrete path. Nix names the link
`result` for `out` and direct artifacts, or e.g. `result-dev` for `dev`.

`output : Drv -> Text -> Store` preserves producer identity without guessing
paths. Use `d.out` for the original contextual **text** convenience, or
`output d "out"` to export the artifact itself. `s.path` renders a `Store`
as contextual text; interpolation and arguments expecting `Text` also render
it. `Path.artifact s` constructs a typed store path. Direct references become
source dependencies, while selected outputs become deduplicated requirements
on their producer. Literal path strings carry no dependency. `graph` checks
local selections; validating an external selection requires an explicit store
command. The legacy `emit` command is restricted to default-output derivation
graphs; use manifests for interchange.

`build` checks the whole program, including unused recipes, then evaluates the requested export (`default` if omitted). It shares the results of top-level definitions, lambda arguments, local bindings and record fields on first use. Lists and constructor arguments are still eager. When the checked result type doesn't establish that a sibling export is an object, the evaluator checks its value too. For static results, `graph`, `emit` and unselected `add` evaluate the full collection; use `graph` to catch runtime errors or invalid derivation attributes in recipes you aren't building.

Useful commands from the repository root:

```sh
naktam std                                # list bundled modules
naktam std Std.List                       # print the bundled Naktam source
naktam eval tests/stdlib.nk               # lists, vectors, records and proofs
naktam types tests/tree.nk                # includes foldTree, recTree and inductTree
naktam graph examples/modular.nk           # inspect the graph as JSON
naktam add examples/main.nk                # register only; print .drv paths as JSON
naktam build examples/modular.nk --output modular
```

## Building a nixpkgs subset from source

[unified.nk](pkgs/unified.nk) is the Build-native entry for `tree`, `zlib`,
`libpng`, `libdeflate`, `libogg` and `libvorbis`. It uses the catalog's
existing plans and pins. `S.program` and `S.library` consume those plans in
a workspace, without generating package-specific machine programs. Try
`naktam build pkgs/unified.nk --output tree` or `python3 tests/unified.py`
for the opt-in realization and manifest checks. The full catalog below
remains the compatibility baseline.

[Catalog.nk](pkgs/Catalog.nk) ports 15 recipes from the revision in [flake.lock](flake.lock) to `x86_64-linux`. The [Build entry](pkgs/main.nk) composes indexed artifacts without discarding program, library, linkage or header evidence. The graph has **15 package builds, 15 fixed-output downloads, 15 native builder images and one shared tool environment**. None of the catalog recipes runs `configure`, Make, CMake or `genericBuild`.

[pkgs/naktam.lock](pkgs/naktam.lock) pins 11 explicit bootstrap providers in place of the previous `bash` and opaque `stdenv` pair. This exposes more direct inputs, not a bootstrap from scratch: the pinned compiler and linker are still nixpkgs wrappers with transitive dependencies. [base.nk](pkgs/base.nk) remains a compatibility entry for [main.nk](pkgs/main.nk). Use the sibling lock for either entry; passing just `bash stdenv` no longer works. `bench.py --verify` audits the actual provider paths, builder images and direct package edges in Nix.

[Sources.nk](pkgs/Sources.nk) declares versions, archive formats, URLs and flat SHA-256 hashes. [Stdenv.nk](pkgs/Stdenv.nk) tracks a package's role and name from `Source role name` through `Plan role name` to `Artifact role name`. Native programs use `ProgramPlan name language` (`NativePlan name` for C) and native libraries use `LibraryPlan name stem headers linkage`. These plans are data: inspect them or use `override` before calling `S.buildNative` or `S.buildLibrary`. For example, with `Png` bound to [PngRecipe.nk](pkgs/PngRecipe.nk):

```haskell
libpng : {headers : List Text} -> {kind : Lib.Linkage}
       -> ?{Requires ["zlib.h", "zconf.h"] headers} -> ?{Lib.hasShared kind === True}
       -> S.Installed "zlib" "z" headers kind
       -> S.LibraryPlan "libpng" "png16" ["png.h", "pngconf.h", "pnglibconf.h"] Lib.Shared
libpng = zlib => Png.plan zlib
```

Passing `libogg` instead of `zlib` fails even though both are libraries. The linker stem must be `z`, the declared headers must include both files in any order, and the provider must supply a shared library. The checker also rejects using a raw `Drv` as a library, replacing a plan's source with another package's source, or applying `TestVersion` to a library. These checks concern the declared identities and roles; they don't prove that a tarball implements an ABI or that a command exists.

The same libpng recipe takes the native checked interface, a split external
provider ([png-split.nk](pkgs/png-split.nk)) or two artifact roots
([png-stores.nk](pkgs/png-stores.nk)). The latter two adapters **assert**
that `dev/include` supplies `zlib.h` and `zconf.h` and `out/lib` supplies a
compatible shared `libz`; store identity cannot prove this. With provisioned
bootstrap and external zlib pins, `python3 tests/libraries.py` checks actual
files, inspects dependency edges and builds libpng in all three configurations,
including a native manifest round trip. Successful compilation and executed
recipe tests are evidence for these combinations, not a universal ABI proof.

[Phases.nk](pkgs/Phases.nk) remains available for generic configure/make, make-only and CMake experiments outside the catalog. Its `S.build` adapter takes a separate record with `bash` and `stdenv` paths, not the native runtime.

| Exports | What the recipes exercise |
| --- | --- |
| `bzip2`, `patchelf` | Source-built bootstrap tools, without either program as an external pin |
| `tree` | Typed C compilation, linking and installation without Make or `genericBuild` |
| `which` | Native GNU C23 build with glibc’s `getopt_long`, three translation units and the release manual and Info file |
| `hello`, `gnused`, `gnum4` | Generated configuration headers, selected gnulib modules, gettext catalogs, release documentation and version checks |
| `lzip`, `ed` | GNU C++20 compressor, GNU C23 editor, typed `.tar.lz` extraction and upstream test suites |
| `zlib`, `libpng`, `libdeflate` | One native static/shared build of `zlib`, propagated by `libpng` and used only by test code in `libdeflate` |
| `libogg`, `libvorbis` | Native shared-only library, required Ogg headers and propagation of `libogg` |
| `xxhash` | Shared library with a companion executable and installed manual |

With the catalog pins provisioned:

```sh
naktam graph pkgs/main.nk  # works without the Nix store
naktam build pkgs/main.nk --output ed
result/bin/ed --version
```

For optional upstream provisioning and comparison, build the release CLI
and run `python3 pkgs/bench.py --verify` with flake-enabled Nix. This uses
[inputs.nix](pkgs/inputs.nix) outside the ordinary Naktam workflow.
`--verify` checks [naktam.lock](pkgs/naktam.lock), cached/uncached parity and exact bootstrap output selection, upstream versions and the twelve matching flat source paths without building the packages. Repeat it after garbage collection to provision the bootstrap derivations. The full benchmark compares all 16 selected builds (including `default`) with the outputs of the full graph. It also checks `tree`, `libdeflate` and `xxhash`: upstream pins unpacked trees, so it extracts the three archives and compares their NAR hashes. On updates, review `Sources.nk` and `Catalog.nk`; `python3 pkgs/bench.py --lock` changes only the bootstrap pins. The adapted recipes retain the [nixpkgs license](pkgs/COPYING).

The port uses one `out` per recipe rather than splitting headers, manuals and libraries. It selects `libpng` without APNG on both sides. Cross compilation and other platforms are not covered.

### Native C and C++ builds without Make

[The `tree` recipe](pkgs/Catalog.nk) lists 13 C translation units in link order. [Std.C](Std/C.nk) models compilation and linking as pure operations. A `Unit` takes a working directory and a stem; `C.Unit P.work "main"` reads `./main.c` and produces `./main.o`. The plan stores the objects and libraries, not just a list of command lines. To inspect a small plan without a compiler or the Nix store, save this as `plan.nk` and run `naktam eval plan.nk`:

```haskell
!{ C = "Std/C.nk", T = "Std/Platform.nk", P = "Std/Path.nk",
   TC = "Std/Toolchain.nk", L = "Std/List.nk", Process = "Std/Process.nk" }
main = {
  kit = TC.kit (T.Linux T.X86_64) ["cc", "mkdir"];
  cc = TC.compiler kit TC.CC C.defaults;
  obj = C.compile cc (C.Unit P.work "main");
  exe = C.link cc (P.executable P.work "app") obj [] [];
  L.map Process.argv (C.commands exe)
}
```

`C.link` requires a first object, then a list of additional objects and a list of libraries. `Compiler target`, `Object target`, `Library target` and `Executable target` must agree on the target. A mismatched AArch64 object or library fails checking before any command runs. This checks declarations, not compiler binaries, custom flags, ABI compatibility or the contents of external libraries. Native package builders require `S.Stage (Linux X86_64) Linux.tools` and plans for that same target.

[Std.Toolchain](Std/Toolchain.nk) checks both the tool role and the declared search path. In the example, `TC.Ar` is not a C driver and `TC.GCC` is not in the manifest. Either substitution fails before execution. The compiler requires `mkdir` because its PIC plans can create object directories. `TC.manifest kit` returns the very list used in membership proofs. The lower-level `C.compiler` is still available for custom drivers.

For C++, use `TC.cxxCompiler kit TC.CXX C.cxxDefaults` with `"c++"` and `"mkdir"` in the manifest. `C.compile` then selects `.cc` rather than `.c` and `C.link` uses the C++ driver. `Frontend target lang`, `Translation target lang mode` and `Binary target lang` keep the language through linking. The C aliases still work. C and C++ standards are distinct, and a link cannot mix object languages. The library plans and companion suites are still C-only.

[Native.nk](pkgs/Native.nk) produces a plan of typed actions. A generated native executable runs the plan in a single package sandbox. Object files are not separately cached. [tree.nk](pkgs/tree.nk) can build the same package as the catalog without assembling the full graph. After provisioning the pins above:

```sh
target/release/naktam graph pkgs/tree.nk
target/release/naktam build pkgs/tree.nk
result/bin/tree -J --noreport result/bin
```

The native `lzip` → `ed` chain uses neither configure nor Make. `ed` supplies the built `lzip` executable to tar by store path, not through `PATH`. Both packages run the release’s `testsuite/check.sh` with Bash after linking and before installation. `Native.check` verifies that the declared helpers are available. `Native.checkUsing` adds the ported `gnused` binary directory only to `ed`’s test `PATH`; the runtime doesn't pin another copy of sed. The `red` script is installed executable without ELF processing, alongside its relative manual-page link.

### Building GNU releases without Autoconf

[GNU.nk](pkgs/GNU.nk) turns a `NativeSource Program key` and a `GNU.Release` into a `NativePlan key`. A release specifies its program name separately from the package key (`sed` vs. `gnused`), source directory, primary and additional units, config template, compatibility modules, languages and documents. For example, [GNURecipes.nk](pkgs/GNURecipes.nk) builds `hello` with `GNU.properNames` while M4 also needs subprocess, file and formatted I/O support.

- A `GNU.Module` groups gnulib units with `C.Definition` values, target requirements, C declarations and generated files. `Config.probe` checks required declarations before compilation. `Config.header` renders the definitions, including the source version and the output-relative locale directory. The builder disables the template’s `#undef` placeholders but retains the release’s own attribute and inline macros. It never evaluates configure scripts or Makefile rules.
- These are **pinned Linux/glibc decisions**, not general feature detection. The plans use glibc wide-character functions, the release’s no-SELinux headers for sed, and a store-qualified Bash for M4’s `syscmd` and `esyscmd`. That last path is an intentional direct dependency of `gnum4`. Review module lists, declarations and templates on source or toolchain upgrades.
- The builder installs the release `.gmo` catalogs as `share/locale/<language>/LC_MESSAGES/<program>.mo` (46 for Hello, 42 for sed and 27 for M4). `GNU.documents` installs the real compressed manual and Info files, including both split M4 parts. `which`, `lzip` and `ed` reuse the same document installer.
- All three run `--version` after linking. Hello runs six upstream scripts, excluding the clock-dependent full-moon test. The full benchmark parses the catalogs, checks installed prefixes and documents, and exercises multibyte sed substitution and M4 macro and shell expansion. This is not the full sed or M4 upstream suite.

### Static and shared libraries

[Std.Library](Std/Library.nk) models the product as `Plan target linkage`. An `Archive` can use ordinary or position-independent objects. `Dynamic`, `Dependent` and `Dual` require a nonempty `Objects target C.PIC` built with `C.compilePIC`. The archiver, compiler and objects must agree on the target. `Dual` compiles once and uses the same objects for both products.

[ZlibRecipe.nk](pkgs/ZlibRecipe.nk) specifies 15 translation units, a linker version script, the Linux/glibc configuration and template substitutions. One layout derives `libz.a`, `libz.so`, the SONAME `libz.so.1` and the release filename `libz.so.1.4`. The declared headers also drive installation. `S.header pkg "zlib.h"` needs membership evidence; `S.staticLibrary pkg` and `S.sharedLibrary pkg` select the corresponding files for a native C link.

The build compiles and runs upstream's `example` and `minigzip` against the installed library in three configurations: static, shared and static with 64-bit file offsets. Each also checks a compression round trip. As with `tree`, the [standalone zlib entry](pkgs/zlib.nk) needs no CMake pin. `bench.py --verify` checks that both standalone derivations match the catalog.

```sh
target/release/naktam build pkgs/zlib.nk
ls -l result/lib
```

[OggRecipe.nk](pkgs/OggRecipe.nk) builds just the shared library and runs both upstream self-tests. It separates the source version (`1.3.6`) from the library filename (`libogg.so.0.8.6`) and SONAME (`libogg.so.0`). `S.staticLibrary ogg` is a type error because the installed linkage is `Lib.Shared`. `libvorbis` asks for evidence that the provider includes a shared library and all three Ogg headers. It accepts a dual provider too.

[Std.ELF](Std/ELF.nk) pairs each product’s working and installed paths. `ELF.install` sets executable permissions for programs and shared libraries, but not archives. All three can be stripped; `ELF.shrink` requires a dynamic product and a kit with `patchelf`. `ELF.wrapperRpath` takes an output directory, not a file or an arbitrary string. These checks describe the plan, not the bytes of the files.

### Checking target features and linking dependent libraries

[Std.Config](Std/Config.nk) turns a list of `Requirement target` records into a C probe and compiler definitions. A requirement pairs a header, function declaration or architecture-specific feature with a macro. For example, `Config.SSE2` is specific to Linux x86-64; using it with an AArch64 compiler fails verification. The build runs `-fsyntax-only` with the recipe’s actual compiler and include paths. It checks declarations, not linkability, and stops on missing features rather than guessing fallbacks. The evaluator never inspects the host headers or executes target binaries.

`Lib.Dependent` adds target-matched link inputs after the PIC objects. `S.sharedLibrary` supplies the provider’s file and runtime directory. `S.noExtras` is the starting point for generated files, additional shared objects, versioned include directories, upstream scripts and propagated libraries. The installer writes `nix-support/propagated-build-inputs` directly from those typed dependencies.

- [PngRecipe.nk](pkgs/PngRecipe.nk) uses the release’s AWK generators and the C preprocessor to derive `pnglibconf.h` and the `PNG16_0` symbol map against the selected zlib. It installs the shared library, `pngfix`, `png-fix-itxt`, config script, headers and manuals, then runs all 36 release test scripts, including the exhaustive image suite.
- [VorbisRecipe.nk](pkgs/VorbisRecipe.nk) links `libvorbis` against Ogg, then builds the `vorbisfile` and `vorbisenc` companion libraries against the installed core. It runs the sharedbook self-test and the upstream encode/decode suite. The three libraries share one output; the typed primary linker stem is `vorbis`.

[Libtool.nk](pkgs/Libtool.nk) derives names and installed `.la` metadata from the same ABI description. The `.la` files are data, not executables. The full benchmark compiles and runs a separate C client of both installed library chains and checks their SONAMEs, search paths and consumer metadata.

### Tools and tests built with a library

`Native.Suite kind` describes a group of C programs that use one of the package's installed libraries. `Lib.useArchive kind` requires evidence that the producer builds an archive; `Lib.useShared kind` requires a shared object. These selections are also used by the library targets in [CMakeExport.nk](pkgs/CMakeExport.nk). For example, `Lib.useArchive Lib.Shared` fails before any derivation is registered.

- [XxhashRecipe.nk](pkgs/XxhashRecipe.nk) uses `Lib.useShared Lib.Shared` to link `xxhsum`. The linker records the installed library directory as a runtime search path. The build then runs the installed executable's `--version` sanity checks.
- [DeflateRecipe.nk](pkgs/DeflateRecipe.nk) uses `Lib.Separate` for ordinary and PIC object sets with different symbol visibility. It chooses the CPU feature source by target. `Lib.useArchive Lib.Both` selects the static library for the tools. The suite publishes `libdeflate-gzip` and its hard-link alias `libdeflate-gunzip`, compiles two uninstalled helpers and runs eight upstream tests. Common objects are compiled once. Test objects get the zlib include path and archive directly from the typed provider; the published tool does not link to zlib.

The full benchmark obtains CMake separately from the pinned nixpkgs revision **only for consumer testing**. It checks version selection, runs the exported `xxHash::xxhsum` target, and compiles and runs C clients of `Ogg::ogg`, `xxHash::xxhash` and both libdeflate targets. `--verify` skips this test and does not need a CMake pin.

### Staged IO (compatibility)

For new software prefer [Build workspaces](BUILD.md#bytes-local-files-and-commands).
This lower-level path is retained for the original catalog and standalone
native programs. The staged buffer helpers formerly in `Std.Bytes` are now
in `Std.Buffer`; `Std.IO.Bytes` is still a symbolic buffer.

[Std.IO](Std/IO.nk) represents a computation as `IO effects a`. `effects` is a closed record of permissions, and `a` describes the result passed to the next step. `IO.pure` introduces a value; `IO.bind` sequences two computations under the same permissions. For example, save this as `copy.nk` and run `naktam eval copy.nk`:

```haskell
!{ I = "Std/IO.nk", P = "Std/Path.nk" }
main = {
  caps = override I.none { readWork = True, writeOutput = True };
  src = P.file P.work "notes";
  dest = P.file P.output "copy";
  job = I.bind (I.read caps src) (I.write caps dest);
  I.compile job
}
```

This prints an opaque `NativeImage` summary and the two arguments. `naktam native copy.nk --output ./copy-builder` writes the image; `out="$PWD/output" ./copy-builder ./notes ./copy` runs it on an existing `notes` file. Evaluation alone does not perform these effects. Remove `writeOutput` and verification fails. The continuation receives an opaque `Bytes` value representing a local in the generated program, not the contents of a file on the evaluator's machine. It can use that same read more than once. This is staged IO, not a general runtime evaluator for arbitrary Naktam functions. Only a computation returning `Unit` can become a builder.

When the steps have different budgets, `I.bindWith (I.read r src) (I.write w dest)` has budget `I.join r w`, the field-wise union. `I.weaken I.build job` embeds the result in a larger budget without emitting any instructions. It requires evidence that joining the old budget into the new one leaves the new one unchanged. Weakening a copy to a read-only budget fails.

[Std.Action](Std/Action.nk) implements installation, publication, rewriting and other package operations as compositions of these effects. `A.Action` is `IO.IO IO.build IO.Unit`. `A.program` lowers a `Task.Plan A.Action` to a single computation. `IO.compile` generates direct calls and control flow, **not** an instruction stream for a separate interpreter. All paths, flags, substitutions, environment bindings and other input data stay in separate argv slots with their Nix references. The compiler assigns static argument indices and checks the argument count before execution. No input text is interpolated into code.

### From staged operations to Linux machine code

[Std.Machine](Std/Machine.nk) separates word expressions, statements and functions. During evaluation, `linuxX86_64` lowers the resulting program to an opaque `NativeImage`. The [native backend](crates/native/src/lib.rs) validates the operation stream, call arities, operand stack, structured branches and argv reservations. It [lowers the validated program](crates/native/src/lower.rs) to Cranelift SSA. Cranelift optimizes for speed, allocates registers and generates machine code for a fixed Linux x86-64 target, independent of the evaluator's CPU features.

The [static linker](crates/native/src/x86_64.rs) resolves local calls and literals using PC-relative relocations. It includes only reachable functions and small fixed routines for process entry, system calls and bulk copying. The resulting [position-independent ELF](crates/native/src/elf.rs) has a read/execute segment and a non-executable stack. On a cache miss Cranelift runs during evaluation, not inside the generated builder. The builder needs no interpreter, libc or dynamic loader.

On Unix, the evaluator reuses [compiled images](crates/native/src/cache.rs) across CLI invocations in `$XDG_CACHE_HOME/naktam/images` (default `~/.cache/naktam/images`). Each lookup follows core checking, decoding and native IR validation. The SHA-256 key covers the functions in name order, including parameters, operations and embedded literals, the argv count, the target, backend sources, native crate manifest and `Cargo.lock`. It excludes runtime argument values, including contextual store paths. Changing a flag or path without changing the generated program can therefore reuse an image while still changing the package derivation.

This is a **trusted local compiler cache**, separate from the registration index. Use a cache directory controlled by your account. Entries are private and atomically replaced. A checksum bound to the key detects damaged or misplaced images, not malicious rewrites by the same user. Unavailable caches, malformed entries and images larger than 16 MiB fall back to compilation. You can delete the directory or set `NAKTAM_IMAGE_CACHE=0` to skip both reads and writes. No cache is needed to run a generated executable or evaluate an emitted Nix wrapper.

The operating-system routines are staged Naktam functions, not package-specific compiler primitives:

- [Std.Memory](Std/Memory.nk) allocates from the process heap and rewinds temporary storage after closed serial steps. [Std.Buffer](Std/Buffer.nk) stores an address and length, preserving NULs in files and doing non-overlapping replacement without modifying the original.
- [Std.LinuxFile](Std/LinuxFile.nk) handles rooted paths, short transfers, links and permissions. Its `Descriptor` index separates readers from writers. [Std.Directory](Std/Directory.nk) copies immediate regular files, excluding names with byte-oriented `*`, `?`, bracket ranges and escapes. It does not implement locale-specific glob classes.
- [Std.LinuxProcess](Std/LinuxProcess.nk) implements environment overrides, executable lookup without shell fallback, fork/exec, waiting and bounded pools. The child receives the original argv boundaries and only its own environment changes.

The low-level interface is **not memory safe**. Words are 64-bit values with wrapping arithmetic and signed comparisons. Explicit loads, stores and system calls have no bounds, lifetime or effect proofs. The backend validates IR structure, not arbitrary machine program behavior. `Std.IO` is the higher-level, capability-checked interface. This is native compilation of staged programs, not automatic lowering of arbitrary Naktam terms.

### Delivering builders to Nix

[Bootstrap.nk](pkgs/Bootstrap.nk) assigns distinct provider types to the compiler, linker, libc, filesystem utilities, tar, decoders and helpers. The same groups determine both the names used in membership proofs and the absolute paths symlinked into `tools` and `checks`. Bash is available to upstream scripts, not on the compiler search path. The decoder uses `output inputs.xz "bin"` directly, without a wrapper derivation.

[Runtime.nk](pkgs/Runtime.nk) assembles these tools once without sourcing `stdenv/setup` or discovering commands on an inherited `PATH`. It checks that the compiler uses the selected linker and that both wrappers report the pinned libc before installing links. `imageChunks` encodes the already compiled ELF as NUL-free byte escapes in bounded chunks. A fixed Bash step uses `printf` and `chmod` to materialize each executable in a separately cached derivation. The final package runs that executable directly. Changing only argument values leaves its image unchanged. This still costs one image derivation per native package; the compiler cache avoids repeated code generation, not Nix image materialization. Upstream C/C++ sources such as `lzip` still need their own compilers.

[Seed.nk](pkgs/Seed.nk) extends the build path in two steps. `S.initial` supplies only the pinned tools. `S.buildTool` checks the archive decoder against the current stage and returns both a named program artifact and a new stage with that executable’s directory prepended to `PATH`. The materializer and upstream check directory remain unchanged.

1. Build `bzip2` 1.0.8 from a gzip archive. Link the codec directly into the command and check all three release samples in both directions. This is the command and manual, not a separate libbz2 or recovery utility.
2. Use that decoder for the `.tar.bz2` release of `patchelf` 0.15.2. Build it with C++17. Neither seed tool needs a private output RPATH, so both are stripped without calling `patchelf`.
3. Use the completed stage for the other 13 builds. Their ELF installation steps shrink RPATHs with this `patchelf`, and GNU M4 uses this `bzip2` for extraction. The benchmark checks the actual paths and dependencies at each step.

[Linux.nk](pkgs/Linux.nk) uses the build manifest to select the compiler and archiver, and lowers `TC.Hardening` into the Nix wrapper settings. `Fortify3` enables both the base and level-3 flags. Wrapper target markers, purity settings, seed, timestamp, timezone, RPATH and the stage-specific `PATH` are explicit in each native derivation; there is no sidecar configuration. This narrows what can be found by name, not what the tools themselves can access through absolute paths.

[Std.Archive](Std/Archive.nk) derives the filename suffix, decoder requirements and GNU tar command from one `Tar a` value. `S.nativeSource Src.libogg` checks for `xz` in the native manifest, and `Src.gnum4` requires `bzip2`. For `.tar.lz`, the catalog supplies an `Artifact Program "lzip"` rather than searching `PATH`. A `NativeSource role name` pairs the release with its checked extractor. Constructing a plan does not create a fetch derivation: the standalone `tree` and `zlib` graphs each have ten nodes (the initial tool environment and three nodes each for bzip2, patchelf and the requested package).

The permissions apply to operations constructed through this library. They are **not** a security boundary: an external process can use all the access provided by its sandbox. The filesystem primitives reject `..` and existing symlink components, but checks can race. Nix still provides isolation. See [tests/actions.nk](tests/actions.nk) and [tests/io.py](tests/io.py) for data separation, failure and concurrency tests.

### Scheduling independent work

[Std.Task](Std/Task.nk) represents a `Plan a` as an ordered list of nonempty stages. `Task.serial` makes one stage per action; `Task.parallelBy key first rest` groups independent actions into one stage, falling back to serial order if two keys match. A stage must finish before the next can start. `Task.map` transforms actions without losing these boundaries. `Task.interpret` takes separate handlers for single actions and batches; `Task.flatten` gives a deterministic serial view.

`C.compilePlan` uses rendered object paths as keys while the actions are still typed `Translation target lang mode` values. `C.schedule` and `Lib.schedule` lower these plans to commands. Directory creation precedes compilation and linking follows the barrier, in source order rather than completion order. The runtime limits concurrent jobs to `NIX_BUILD_CORES`, waits for all active workers on failure and skips subsequent stages. Distinct keys are not a proof of independence: callers must account for path aliases and side effects of custom compiler options. This is a staged schedule, not a general dependency solver.

### Measuring build speed

```sh
python3 pkgs/bench.py            # build, smoke-test and measure warm operations
python3 pkgs/bench.py --rebuild  # also recompile both sets, checking against stored outputs
```

The benchmark resolves the flake once, outside the timers. The warm measurements use fresh CLI processes and report medians of five runs. `naktam add` includes checking, graph evaluation, batched inspection of locked inputs and registration. It measures `graph` with image caching disabled, cold and warm, then times an add with warm images and an empty registration index. None of these clears the Nix store. The upstream comparison imports the pinned nixpkgs expression and forces all 15 `.drvPath` values, without a flake evaluation cache. The `ed` test includes creating a result link in a temporary directory. It is a comparison of these workflows, not of two evaluators doing identical work.

For source timings the script first realizes all outputs and build dependencies (potentially a substantial download). It then runs `nix build --offline --rebuild` by derivation path with four jobs and three cores per job, once per set. This excludes evaluation, registration and downloads, and does not delete any store paths. Both sets use the same Nix executor. A difference in compilation time can reflect recipe differences and scheduling; it does not measure the speed of the language.

Example local measurements for the 46-node native graph on a Ryzen 5 5600X with Nix 2.35.6, the release CLI and nixpkgs `1e69be93f906`:

| Wall time | Naktam port | Upstream nixpkgs |
| --- | ---: | ---: |
| Produce all derivation paths, warm index | 601 ms | 346 ms |
| Warm `ed` build including evaluation | 376 ms | 317 ms |
| Warm store by derivation path, all 15 | 25 ms | 26 ms |

`check` took 226 ms. On the same 15-package graph, `graph` took 673 ms with `NAKTAM_IMAGE_CACHE=0` and 537 ms with warm images (20% less wall time). The first run in an empty image cache took 675 ms. With warm images and an empty registration index, `add` took 1.519 s. The two cold measurements are single runs; all timings are local observations, not performance guarantees.

The evaluator borrows closure bodies from the checked program and shares records and contextual text. The checker projects known fields before reducing whole records and reuses computed literal text lists within a pass. Neither the reduction cache nor proof assumptions cross from elaboration to core replay.

On an empty index the direct backend starts one `nix derivation add` process per node, up to four concurrently. `build --output` inspects and registers only the selected dependency closure. In the catalog, `ed` evaluates 16 nodes instead of 46: the shared tool environment plus downloads, builders and builds for `bzip2`, `patchelf`, `lzip`, `gnused` and `ed`. Only five images reach the native compiler or its cache. `bzip2` alone evaluates four nodes and one image.

The [registration index](crates/nix/src/hints.rs) stores only candidate `.drv` paths under `$XDG_CACHE_HOME/naktam` (default `~/.cache/naktam`). It is not a lockfile or a GC root. `add` and `build` still check and evaluate the graph, ask Nix for the candidate records in one batch, then compare every field with the newly rendered specifications in dependency order, accounting for output paths filled by Nix. Only exact matches skip registration. Even if a fixed-output download keeps its output path, a changed source URL changes its derivation and the downstream dependency edges. Missing, malformed or unavailable indexes fall back to normal registration. Removing the index is safe. `graph` and `emit` do not use it.

## What belongs in the core?

**A name being available without an import does not make it a primitive.** If a definition can be written and checked in Naktam, put it in `Std` by default. The [initial data declarations](crates/verify/src/data.nk) and [implicit prelude](crates/verify/src/prelude.nk) supply definitions every module needs. For example:

```haskell
Nat ::= NatZero | NatSucc Nat
List a ::= ListNil | ListCons a (List a)
Bool ::= True | False
Option a ::= None | Some a

foldNat : {a : Type} -> a -> (Nat -> a -> a) -> Nat -> a
foldNat = base => step => recNat (n => a) base step

foldList : {a : Type} -> {b : Type} -> (a -> b -> b) -> b -> List a -> b
foldList = step => base => iterList base step

Packages : List Text -> Type
Packages = KnownMap Drv

Requires : List Text -> List Text -> Prop
Requires = needed => available => All (key => Member key available) needed

divide : Nat -> (n : Nat) -> ?{n > 0} -> Nat
divide = x => n => quotient x n (nonzero n evidence) (n - 1)
```

These declarations go through the same elaboration and core recheck as user code. `Bool` and `Option` get ordinary generated eliminators: `foldBool yes no b` and `foldOption fallback f value` take handlers in constructor order. `Packages` is a type alias. Its [map interface](crates/verify/src/maps.nk) exposes one read operation and a checked replacement contract. [Naktam adapters](crates/verify/src/map-reads.nk) require membership evidence for static projection and return `Option` for dynamic lookup. `/` calls `divide`. Its two private imports are a [proof that a positive natural cannot be zero](crates/verify/src/order.nk) and a [checked recursive worker](crates/verify/src/arithmetic.nk) that requires that proof. The worker counts complete groups of `n`, starting its countdown at `n - 1`.

The [definitions of `+`, `-` and `*`](crates/verify/src/naturals.nk) recurse on `Nat`. Before enabling fast integer operations, the checker replays their [constructor equations](crates/verify/src/natural-steps.nk). Those equations drive computation on open terms: `x + 0` reduces to `x`. The reverse order, `0 + x`, needs a [checked theorem](crates/verify/src/natural-laws.nk) when `x` is unknown. Large literal operands still use compact integers, not chains of successors.

The [list comparison library](crates/verify/src/comparators.nk) checks `sameLength` before comparing elements. The worker `pairs` stops at the first mismatch or undecided comparison. Before enabling either shortcut, the checker replays [four worker equations and the length specialization](crates/verify/src/pairs-steps.nk). Only `sameLength` gets a direct length check; Rust never inspects a comparator's source or compiled body to decide whether to skip it.

The [kernel trust inventory](crates/verify/TRUST.md) describes the current elimination-based core. The installed prelude contains no self-recursive definitions. Signed, flat matches can elaborate to ordinary recursor applications; [indexed and nested coverage](crates/verify/src/indices.rs) remains available for cases that need it. These are internal changes, not new syntax.

The [Rust reduction roadmap](ROADMAP.md) separates the **logical core** from the **host interface**. The [kernel audit](crates/kernel/AUDIT.md) and [frozen interface](crates/verify/TRUST.md#frozen-interface-kernel-xxxii) identify the remaining trusted Rust decisions and the checks against expanding them:

| Layer | Responsibility |
| --- | --- |
| Logical core | Sorts, dependent functions, application, inductive declarations and elimination, equality and conversion. Source recursion lowers to checked eliminators, local bindings to lambda applications and dependent pairs to library data. |
| Other compiler-supported operations | Compact literal storage, arithmetic, text, records and schemas, known maps and evidence search. Comparison still produces `True` or `False`, and dynamic lookup produces `Some` or `None`. |
| Host interface | Supply a typed record or `KnownMap Drv keys`, preserve artifact and output references in text, construct derivation nodes and lower machine programs to native images. Recipe and scheduling policy belong in Naktam. |

The [trust inventory](crates/verify/TRUST.md#assumed-signatures) lists every assumed signature and explains why it remains. A [bootstrap test](crates/verify/src/audit.rs) checks the list and argument modes against the installed prelude. These signatures are **not** a complete list of compiler rules. Projections and special forms also have [typing rules in Rust](crates/kernel/src/lib.rs). The [private build interface](crates/verify/src/host.nk) accepts typed arguments from checked recipe adapters.

## Minimal grammar

The parser has no keywords, including contextual declaration words. `module`, `import`, `as`, `export` and `rec` are ordinary identifiers. Files define modules, records describe their public interfaces, and the checker detects recursion. Prelude names and special operations still have their own binding rules.

Use a matching lambda as a conditional. Both arms must type-check, but only the selected body runs. This matters when a branch creates a derivation. `Bool.choose` in `Std.Bool` is an ordinary function. Full evaluation (`eval`, `graph`, `emit`, `add`, `native`) evaluates both arguments, even though `build` can skip the unused one.

```haskell
main = {
  x = 1;
  y = x;
  \{ True => y; False => 0; } (x == 1)
}
```

The block binds `x` and then `y` with inferred types, and returns its last expression. The condition uses `==` (a `Bool`), not `===` (a proposition).

### Local annotations and inference

Use `name : Type = value;` to check a local binding against a type. An annotation can refer to earlier bindings, just like the value. You can mix typed and inferred bindings:

```haskell
!{ L = "Std/List.nk" }

identity = x => x

main = {
  xs : List Nat = [];
  n = identity 3;
  proof : n === 3 = Refl;
  names = L.map (r => r.name) [{ name = identity "Naktam" }];
  { numbers = listCons n xs, names = names }
}
```

The checker can use later arguments to check a callback: here the list tells it that `r` has a `name` field. It can also use the expected result type, for example in `xs : List Nat = L.map (x => x) [];`. Only checking order changes, not evaluation order.

For a top-level function like `identity = x => x`, the checker turns an unconstrained parameter type into an implicit type parameter. The inferred signature is `{a : Type} -> (x : a) -> a`. This does not apply to `main` or recursive definitions. A local binding instead shares one inferred type across all uses: `{ xs = []; listCons 1 xs }` works, but `{ xs = []; xs }` needs more information. For a polymorphic local, write `id : {a : Type} -> a -> a = x => x;`. See the [inference tests](crates/cli/tests/inference.rs).

## Types and evidence

```haskell
fromOption : {a : Type} -> a -> Option a -> a
fromOption = fallback => \{ None => fallback; Some x => x; }

positiveHalf : (n : Nat) -> ?{positive : n > 0} -> Nat
positiveHalf = n => divide n 2

main = {
  x = fromOption 0 (Some 8);
  positiveHalf x
}
```

- `{a : Type}` introduces an inferred argument. `(n : Nat)` names an explicit parameter that may appear in the result type. `?{P}` or `?{p : P}` requests a proof. These binders are inserted at use sites; they are not editor holes.
- `==` computes a `Bool`; `===` forms an equality proposition. The [comparison library](crates/verify/src/comparators.nk) defines comparison of naturals, text, booleans, options and lists. `!=` uses [checked negation](crates/verify/src/compare.nk). Two plain texts compare equal when each is a prefix of the other. Lists of different lengths compare unequal without comparing elements.
- `Refl` checks definitional equality. The elaborator can also replace it with a checked arithmetic proof, for example for `n + (n - n) === n`. `evidence` also considers local hypotheses, natural-number comparisons and positivity, concrete list membership, package requirements and record schemas. Solving is bounded and conservative. Unsupported or unresolved obligations are errors, not axioms.
- `Sigma Nat (n => n > 0)` describes a dependent pair. `certify 7` constructs one when that type is expected. `Pair`, `fst` and `snd` support general dependent pairs. The [pair declaration and projections](crates/verify/src/pairs.nk) and [certification function](crates/verify/src/certify.nk) are checked Naktam code. See [tests/pairs.nk](tests/pairs.nk) for examples with data and proofs in either field.
- Blocks use semicolons, bind in order and end in an expression. Comma-separated records are nonrecursive. `Record s`, `HasField`, `Missing` and `extend` describe generic schemas; concrete schemas are inferred. [`HasField` and `Missing`](crates/verify/src/schema.nk) compare the selected schema with a singleton or an empty row. See [tests/schemas.nk](tests/schemas.nk).

The [order library](crates/verify/src/order.nk) supplies checked Naktam proofs. For example, proving `5 > 2` uses `NatSucc ((5 - 2) - 1) === 5 - 2`. To prove `x * y > 0`, the checker applies the product theorem to proofs of `x > 0` and `y > 0`. It can also derive `x <= y` from `x < y` or `x === y`, but not the converse. See [tests/order.nk](tests/order.nk).

`All p [x, y]` requires evidence for both `p x` and `p y`. Conversely, given a local proof of `All p [x, y]`, `evidence` can recover either fact. This is how `Requires ["cc", "ld"] keys` lets a function project `inputs.cc` without knowing the entire list of keys. It does not imply membership in a different list.

`evidence` can use local equalities in either direction and chain them when their endpoints have the same type. For example, `xy` and `zy` meet at `y`:

```haskell
join : {a : Type} -> (x : a) -> (y : a) -> (z : a) -> (x === y) -> (z === y) -> x === z
join = x => y => z => xy => zy => evidence
```

Replacing `evidence` with `Refl` here fails: the hypotheses do not make `x` and `z` definitionally equal. Search uses up to 64 same-type local equalities and does not rewrite unrelated terms. It chooses a direction for each step. Search compiles the [Naktam proofs of `sym` and `trans`](crates/verify/src/lemmas.nk) into substitutions. Replay checks those steps without consulting the search templates. See [tests/equality.nk](tests/equality.nk).

### Using equality proofs

Given `xy : x === y`, choose the family that should change. `rewrite` moves a proof between propositions; `transport` moves a value between types. Both go from the left endpoint to the right.

```haskell
positive : {m : Nat} -> {n : Nat} -> (m === n) -> (m > 0) -> n > 0
positive = eq => h => rewrite (k => k > 0) eq h

-- With Vec from tests/transport.nk:
reindex : {a : Type} -> {m : Nat} -> {n : Nat} -> (m === n) -> Vec a m -> Vec a n
reindex = eq => xs => transport (Vec a) eq xs
```

`sym xy` reverses the direction. `trans xy yz` joins two proofs. `cong f xy` proves `f x === f y` for a function with a fixed small result type. Use `congType` for a type-valued family. For example, `congType (Vec a) eq` proves `Vec a m === Vec a n`, so `cast (congType (Vec a) eq) xs` is another way to implement `reindex`. `cast` takes an equality between small types, not a runtime type tag.

[`rewrite`, `transport` and `cast`](crates/verify/src/equality.nk) are checked Naktam functions over one private equality substitution rule. `cast` uses the identity family on `Type`. The four [equality lemmas](crates/verify/src/lemmas.nk) also pass both verification stages before becoming available as opaque proofs. Computational reduction contracts substitution only at matching endpoints. The elaborator can use six checked arithmetic laws to build explicit proof terms; the kernel never uses them as conversion shortcuts. A local equality does not change conversion.

Replay checks all seven operands of the private substitution rule. [Executable export](crates/core/src/term.rs) then replaces each such application with its payload. During bootstrap the verifier also checks which arguments the equality wrappers can skip, including the [inverse operations](crates/verify/src/pull.nk) used for arithmetic rewrites. The evaluator uses that layout even for partial applications. For example, a derivation mentioned only in a transported index does not create a build node. See [tests/transport.nk](tests/transport.nk) and the [regression suite](crates/cli/tests/transport.rs).

### Inductives and recursion

```haskell
Tree a ::= Leaf a | Node (Tree a) (Tree a)

sum : Tree Nat -> Nat
sum = \{ Leaf n => n; Node l r => sum l + sum r; }

xs = Node (Leaf 4) (Node (Leaf 2) (Leaf 9))
count = foldTree (x => 1) (l => r => l + r) xs
proof : sum xs === 15
proof = Refl
main = [sum xs, count]
```

Each data declaration exposes three eliminators, with handlers in constructor order. The fold is a checked constant-motive adapter over the recursor. `foldTree` replaces recursive children with their folded results. `recTree` takes a type-valued motive and `inductTree` takes a proposition-valued motive; their handlers receive original fields followed by one recursive result per recursive field. The scrutinee comes last. For indexed families the motive also takes the indices. Inspect the inferred signatures with `naktam types FILE`.

`Nat` and `List` have the same rules. Their generated folds are called `iterNat` and `iterList` so the ordinary prelude functions `foldNat` and `foldList` can keep their existing argument conventions. `iterNat base step n` passes only the previous result to `step`; `foldNat` also passes the predecessor. `iterList` takes the empty case first, whereas `foldList` takes the step first. Use `recList` when the step needs the original tail as well as its result.

When a recursor handler ignores a recursive result, the evaluator can skip computing it. For example, `recNat (n => Nat) 0 (n => ih => n)` takes the predecessor of a positive literal in one step, even for a very large number. The verifier records unused arguments before execution. Ordinary function calls keep their usual evaluation behavior.

A matching lambda can also define a [recursive type family](tests/families.nk). For example, `Family 2` here computes to `List (List Nat)`:

```haskell
Family : Nat -> Type
Family = \{ NatZero => Nat; NatSucc n => List (Family n); }
```

Deeper recursive calls work too. Here `Alternating 4` is `List (List Nat)` and `Alternating 5` is `List (List Bool)`:

```haskell
Alternating : Nat -> Type
Alternating = \{
  NatZero => Nat;
  NatSucc NatZero => Bool;
  NatSucc (NatSucc n) => List (Alternating n);
}
```

The compiler uses a private eliminator whose handlers return a small type, or a function `Nat -> Type` selecting a small type for each required descendant. It cannot unpack an arbitrary hidden `Type` from a small datatype. This does not add a fourth public eliminator or make `Type` an inhabitant of itself.

You can match literals directly without expanding a number into a chain of heap objects. See [tests/compact.nk](tests/compact.nk) for structural recursion and nested patterns.

```haskell
previous : Nat -> Nat
previous = \{ NatZero => 0; NatSucc n => n; }

first : List Nat -> Nat
first = \{ ListNil => 0; ListCons x _ => x; }

main = previous (first [8, 9])
```

Naktam detects self-calls in a top-level definition. Recursive functions need a signature and use the same `=` as any other definition. A local binding named `sum` shadows the function and does not count as a self-call.

After any leading lambdas, match on the decreasing argument. Recursive calls must pass a child reached through one or more recursive fields at that position. For example, in `Node (Node x _) _` a recursive call on `x` is allowed, but rebuilding the node and calling `sum` on it is not. The elaborator checks the calls including implicit arguments. Wildcards are `_`; use lowercase field binders.

[Lowering](crates/verify/src/lower.rs) compiles ordered patterns to eliminators where possible. A call on an immediate child uses the corresponding recursor hypothesis. For deeper calls the recursor can carry a record of results at the required paths. Each field can have a different type: for example, a function returning `D n` can use a grandchild's result at the grandchild's own index. See [nested calls with changing arguments](tests/descent.nk) and [dependent results](tests/dependent-descent.nk).

[Deep proofs](tests/proof-descent.nk) can use the same history while staying in `Prop`: the induction hypothesis passes its proof record to a consumer, rather than returning data. [Multiple indices](tests/offsets.nk) can be packaged together and transported one at a time.

[Vector](Std/Vec.nk) `head` and `tail` use the same source patterns as before. Lowering supplies a proof that the length is a successor, rules out `Nil` with a [checked contradiction](crates/verify/src/index.nk), and transports the tail to the requested length. These are ordinary checked terms, not new kernel rules. A match that cannot be lowered is rejected.

Coverage excludes only constructors with provably incompatible indices. The checker can recover an index from `n + 1` but will not infer `n = k` from `n - 1 = k - 1`: both `0` and `1` subtract to `0` here. During normalization, a nested match that cannot yet be decided stays unevaluated rather than falling through to a wildcard.

## Standard library

```haskell
!{ L = "Std/List.nk", Nat = "Std/Nat.nk", V = "Std/Vec.nk" }

xs : V.Vec Nat 3
xs = V.Cons 1 (V.Cons 2 (V.singleton 3))
ys = V.map Nat.succ xs
main = L.sum (L.filter Nat.even (V.toList ys))
-- 6
```

The import map binds `L` to the bundled `Std.List` module, so `L.map` is available and `List` remains the prelude type constructor. Only direct imports introduce aliases. Dependencies are linked once even if several modules import them. The [sources](Std/) are embedded in the CLI and language server. They use the same elaborator and core rechecker as your own modules. `Std/` never falls back to a workspace file. Rebuild after editing the bundled sources.

| Module | Examples |
|---|---|
| [Std.Bool](Std/Bool.nk) | `not`, `choose`, `and`, `or`, `xor`, `notNot` |
| [Std.Nat](Std/Nat.nk) | `succ`, `pred`, `even`, `odd`, `min`, `max`, `pow`, `factorial`, `succPositive` |
| [Std.List](Std/List.nk) | `map`, `filter`, `foldLeft`, `append`, `concat`, `reverse`, `sum`, `head` returning `Option` |
| [Std.Option](Std/Option.nk) | `getOr`, `isSome`, `map`, `bind`, `toList`, `mapIdentity` |
| [Std.Vec](Std/Vec.nk) | `Vec`, `Nil`, `Cons`, `singleton`, length-preserving `map`, `head`, `tail`, `toList`, `reindex` |
| [Std.Equality](Std/Equality.nk) | `refl`, `join`, `cong2`, `applyAt` |
| [Std.Record](Std/Record.nk) | `name`, `version`, `withField`, `withVersion` with schema evidence |
| [Std.Platform](Std/Platform.nk) | `Linux`, `X86_64`, `AArch64`, `system` |
| [Std.Bytes](Std/Bytes.nk) | `Bytes`, `empty`, `fromOctets`, `toOctets`, `length`, `append`, `slice`, `encodeUtf8`, `decodeUtf8`, `read`, `persist` |
| [Std.Codec](Std/Codec.nk) | `Codec`, `binary`, `text`, `natural`, `list`, `encode`, `decode` |
| [Std.Permission](Std/Permission.nk) | `Effects`, `none`, `build`, `join` |
| [Std.Scope](Std/Scope.nk) | `Environment`, `Step`, `plan` (workspace implementation) |
| [Std.Operation](Std/Operation.nk) | Inspectable software operations and their `build` interpretation |
| [Std.C](Std/C.nk) | `gcc`, `ccAt`, `source`, `sourceFile`, `generated`, `compileLocal`, `compileStored`, `compileStoredPIC`, `linkShared`, `compiler`, `cxxCompiler`, `Language`, `Translation`, `Binary`, `Unit`, `compile`, `compilePIC`, `library`, `link`, `objects`, `schedule`, `commands` |
| [Std.Config](Std/Config.nk) | `Feature`, `Requirement`, `Header`, `Function`, `SSE2`, `Neon`, `definitions`, `header`, `probe` |
| [Std.ELF](Std/ELF.nk) | `Product`, `Executable`, `Library`, `Static`, `install`, `strip`, `shrink`, `wrapperRpath` |
| [Std.Library](Std/Library.nk) | `Objects`, `Inputs`, `archiver`, `Archive`, `Dynamic`, `Dependent`, `Dual`, `Separate`, `useArchive`, `useShared`, `layout`, `schedule`, `commands` |
| [Std.Path](Std/Path.nk) | `Path root kind`, `store`, `storeFile`, `storeExecutable`, `work`, `output`, `tool`, `outputFile`, `dir`, `file`, `executable`, `bin` |
| [Std.Archive](Std/Archive.nk) | `Tar`, `Gzip`, `Xz`, `Bzip2`, `Lzip`, `suffix`, `needs`, `KeepRoot`, `SingleRoot`, `extract` |
| [Std.Machine](Std/Machine.nk) | `Word`, `Statement`, `Function`, `Program`, `function`, `call`, `sys`, `when`, `branch`, `loop`, `compile` |
| [Std.Memory](Std/Memory.nk) | `alloc`, `mark`, `reset`, `strlen`, `check`, `functions` |
| [Std.Buffer](Std/Buffer.nk) | `buffer`, `data`, `size`, `text`, `slice`, `replace`, `routines` |
| [Std.LinuxFile](Std/LinuxFile.nk) | `Descriptor`, `stdout`, `readInto`, `writeFrom`, `path`, `read`, `write`, `link`, `routines` |
| [Std.Directory](Std/Directory.nk) | `install`, `routines` |
| [Std.LinuxProcess](Std/LinuxProcess.nk) | `getenv`, `execute`, `parallel`, `routines` |
| [Std.IO](Std/IO.nk) | `Effects`, `none`, `build`, `IO`, `Unit`, `Bytes`, `pure`, `bind`, `bindWith`, `join`, `weaken`, `read`, `write`, `writeWork`, `replace`, `execute`, `serial`, `parallel`, `schedule`, `compile` |
| [Std.Action](Std/Action.nk) | `run`, `Execute`, `Set`, `Rewrite`, `Copy`, `Install`, `InstallLibrary`, `InstallScript`, `Publish`, `Write`, `WriteWork`, `Directory`, `Symlink`, `Alias`, `program` |
| [Std.Toolchain](Std/Toolchain.nk) | `Tool`, `Kit`, `kit`, `manifest`, `resolve`, `compiler`, `cxxCompiler`, `archiver`, `Hardening`, `hardened`, `nixHardening` |
| [Std.Task](Std/Task.nk) | `Plan`, `serial`, `parallelBy`, `map`, `interpret`, `flatten` |
| [Std.Process](Std/Process.nk) | `Command root`, `command`, `append`, `argv`, `Set`, `execute`, `capture` |
| [Std.File](Std/File.nk) | `readText`, `readBytes`, `writeText`, `writeBytes`, `mkdir`, `copy`, `install`, `Edit`, `MakeDir`, `Write`, `Replace`, `Rewrite`, `Template`, `InPlace`, `Change` for unpacked source trees |
| [Std.Build](Std/Build.nk) | `pure`, `bind`, `map`, `traverse`, `both`, `environment`, `construct`, `product`, `publish`, `select`, `provided`, `exportRef`, `Recipe`, `recipe`, `rename`, `appendArgs`, `withEnv`, `process`, `destination`, `capture`, `bash`, `runCommand`, `fetchurl` |

`V.head` and `V.tail` require a vector of length `n + 1`, so `V.head V.Nil` fails at check time. `V.reindex` takes an equality proof, not a new length. See [tests/stdlib.nk](tests/stdlib.nk) for a complete program and [the library tests](crates/cli/tests/stdlib.rs) for rejected examples.

### Typed paths and processes

`Path root kind` tracks the location (`Store`, `Work`, `Output`, `Search`) and the intended use (`Directory`, `File`, `Executable`). `bin` turns a directory into an executable path under `bin/` without changing the root. A command keeps the root of its executable. `P.tool "cc"` is a `Search` executable resolved on the build environment’s `PATH`, not an absolute Nix builder. `Build.process` requires a store executable, while `TestVersion` in the catalog requires an installed output executable.

For instance, [tests/copy.nk](tests/copy.nk) uses `cp` itself as the Nix builder. No Bash input is needed:

```haskell
!{ B = "Std/Build.nk", P = "Std/Path.nk", C = "Std/Process.nk" }
main = inputs => {
  tools = P.store inputs.coreutils;
  source = P.bin tools "true";
  cmd = C.command (P.bin tools "cp") ["--", P.render source, B.destination P.outputFile];
  { default = package (B.process "x86_64-linux" "copy-true" cmd) }
}
```

`B.destination` resolves an `Output` path using Nix's placeholder for `out`. Nix substitutes it in the argument vector before the builder starts. A literal `"$out"` would instead be passed unchanged. For programs that write to stdout, `B.capture` uses a fixed Bash launcher with separate arguments, as in [examples/Build.nk](examples/Build.nk).

`File.Replace (P.file P.work "Makefile") "old" "new"` describes an edit, not an immediate effect. The package interpreter applies edits in order after unpacking and patching. Store and output paths are not valid edit targets. The indices track declared intent, not file existence, permissions or symlink resolution. Path components are trusted text; the phase adapter rejects `..` components in edit and version-check paths, but the types are not a filesystem sandbox.

## Modules and packages

Each file is a module. A leading `!{ ... }` map names dependencies and a final record defines the public interface. Both are optional. For example, `Totals.nk` can expose a function under a different name, re-export a polymorphic function, and publish a computed value:

```haskell
!{ L = "Std/List.nk" }

offset = 2
adjust = xs => L.sum xs + offset

{ total = adjust, map = L.map, answer = 40 + offset }
```

Its sibling `Main.nk` can use all three fields, but cannot access `offset` or `adjust` directly:

```haskell
!{ T = "Totals.nk" }
main = T.total (T.map (n => n + 1) [1, 2]) + T.answer
```

- Paths are literal sibling filenames such as `"Totals.nk"` or bundled paths such as `"Std/List.nk"`. The stem must be an identifier. Imports are transitive and must be acyclic. The prelude is implicit.
- `!{ _ = "Totals.nk" }` brings the public names into scope without a prefix. Multiple `_` imports must have disjoint names and cannot conflict with local top-level declarations.
- Start the final record at column one on its own line. Indent a record argument when continuing an application on a new line. Export fields do not bind names for one another. A file without an export record is private by default.
- Direct references preserve declaration identity, including types, constructors, generated eliminators and proofs. List each public name explicitly, as in [Std/Vec.nk](Std/Vec.nk). Inline expressions are checked like ordinary definitions. The executable entry point is still a top-level `main`.

**Migrating older programs:** delete module headers, explicit prelude imports and `rec` prefixes. Replace `import Build as Recipe` with `!{ Recipe = "Build.nk" }`. Move `export` annotations to a final record, for example `{ greeting = greeting }`. The old declaration syntax is no longer accepted.

[examples/Build.nk](examples/Build.nk) exports a reusable recipe. Its client [examples/modular.nk](examples/modular.nk) uses the inferred record schema:

```haskell
!{ Recipe = "Build.nk" }

main = pkgs => {
  recipe = Recipe.greeting pkgs.bash pkgs.hello;
  result = package (override recipe { name = "modular-greeting" });
  { modular = result }
}
```

`main` may be a value or a function of construction inputs. The checker verifies a function entry against the **actual input names and kinds**, even for unused requirements. For `Packages keys`, `pkgs.name` requires membership evidence; `pkgs[key]` returns `Option Drv`. `override pkgs { hello = pkgs.other }` replaces an existing input with another derivation. On a record, `override` preserves existing fields and types. A literal replacement uses those field types to check lambdas, empty lists and indexed constructors. The [checked record policy](crates/verify/src/row-policy.nk) defines `merge` and `override` in terms of `overlay`, which transfers every binding of the right record and checks that its key list is complete. `merge` requires disjoint records. `insert` copies a single field under the requested label, requiring evidence that the label is absent.

`drv` and `package` accept a literal or computed record with `name`, `system`, `builder` and `args`, plus optional `env` (a record of text values, excluding reserved Nix attributes). Interpolating `${dep.out}` preserves the dependency in the builder, arguments or environment. Construction commands expect a record of `Drv` or `Store` exports. For input-addressed builds, `outputs : List Text` declares one or more distinct output names (default `["out"]`). Each gets its own environment variable, which must not be shadowed in `env`.

For a fixed-output file, add `sha256 : Text` to the specification (not `env`). `graph`, `emit`, `add` and `build` require a context-free, canonical SHA-256 SRI string. Nix checks the actual file contents. `Build.fetchurl name url sha256` uses `builtin:fetchurl` without any locked inputs; it hashes the downloaded bytes, not an unpacked directory. For example, a standalone `main.nk` with no lock:

```haskell
!{ Build = "Std/Build.nk" }
main = { default = Build.fetchurl "hello-2.12.3.tar.gz"
  "https://ftp.gnu.org/gnu/hello/hello-2.12.3.tar.gz"
  "sha256-DV9gFUOC/uELEUocNOeF2LH0kgc64tOm97FHaHs2aqA=" }
```

For a simple build, `Build.runCommand` checks that `bash` is among the inputs. For a customizable recipe, use `Build.bash`, then `Build.rename` or `Build.appendArgs`, optionally add `Build.withEnv`, and pass the result to `package`.

```haskell
!{ Build = "Std/Build.nk" }
main = pkgs => { default = Build.runCommand pkgs "x86_64-linux" "hello" "echo hello > $out" }
```

### Publishing a wrapper

Run the compiler on the entry file. It follows sibling imports and loads the bundled standard library itself. From the repository root:

```sh
naktam emit examples/main.nk > examples/main.nix
naktam emit examples/modular.nk > examples/modular.nix
nix build ./examples#modular
```

For example, [examples/flake.nix](examples/flake.nix) imports the generated functions like this:

```nix
let inputs = { inherit (pkgs) bash hello; };
in import ./main.nix inputs // import ./modular.nix inputs
```

Use the exact input names from the lock or passed to `emit`: package membership tests have already run. Paths are supplied later, so the wrapper does not hard-code the author's store paths. It preserves dependency references in builders, arguments and environment values. No compiler runs inside Nix evaluation, and no import-from-derivation is needed.

Commit the generated files alongside the flake. **Regenerate them after changing a source file, an imported module or the input names.** `nix build` uses the last generated version; `naktam build` always reads the sources. `make test` checks the example wrappers for drift.

## Diagnostics and editor

Save this as `proof.nk`:

```haskell
refl : (n : Nat) -> n === n
refl = n => ?
```

`naktam check proof.nk` reports:

```text
Error: proof.nk:2:13: unresolved expression or proof hole ?
n : Nat
⊢ n = n
  refl = n => ?
              ^
```

Replace `?` with `Refl`. Holes always block verification. The CLI reports the originating file and range, including imported files.

Run `naktam-lsp` over stdio with full-document sync. The server reads input names, types and selections from the sibling `naktam.lock` of each local document. Set `initializationOptions.inputs` to an array of package names to override lock discovery. It provides versioned UTF-16 diagnostics, expression types and hole goals on hover, completion, definition and references, full semantic tokens and quick fixes for holes. Suggestions include matching locals, `Refl` and `evidence` when applicable. Open buffers take precedence over disk. Editing a dependency invalidates importing roots through Salsa; the editor can also send `workspace/didChangeWatchedFiles` for external edits. The server never registers derivations.

Complete bundled filenames after `"Std/` in the import map and exported members after an alias such as `L.`. Definitions in the standard library use virtual URIs such as `naktam-std:///Std/List.nk`. Clients can fetch the read-only source string with the `naktam/stdlibSource` request and parameters `{"textDocument":{"uri":"naktam-std:///Std/List.nk"}}`.

## Development

Run `nix develop` then `make test` for the Rust suite and [integration tests](tests/integration.sh). These compare the CLI and generated `.drv` paths and build all three example outputs in pure mode with import-from-derivation disabled. For just the Rust workspace use `cargo build --locked --workspace` and `cargo test --locked --workspace`. For the release package run `nix build .` and use `result/bin`.

`bash tests/objects.sh` is a separate consumer suite using the debug CLI (or a binary passed as its first argument), Bash, standard shell utilities, Python 3, Nix-provisioned Rust and provisioned example objects. It restricts Nix calls to direct store operations. See [dynamic backend tests](BUILD.md#verification) for the separate nested, RPC and module-discovery suite.

For the optional [Lean reference checker and proofs](formal/README.md), run `nix develop .#formal -c make formal`. Use `make crosscheck` in that shell to compare selected Rust and Lean judgments, or `make verify` for all gates. Lean is not needed to build, check or execute Naktam programs.

The packaged CLI includes a compatible `nix` on its search path. A Cargo-built CLI needs `nix` on `PATH` with `nix-command` enabled and support for version 4 derivation JSON to use `lock`, `add` or `build`.

## Trust boundary and limits

Both backends lower the same verified core; `build` can request a single export. **No external proof assistant, generated verifier source or subprocess is used for checking.** `check`, `types`, `eval`, `graph`, `inspect` and `emit` do not call Nix. `add` registers derivations without building them.

[Verification](crates/verify/src/lib.rs) has two passes. The elaborator resolves names, infers arguments and discharges obligations. The [core rechecker](crates/kernel/src/lib.rs) starts again from the prelude and checks declarations in order, without the elaborator's inference solutions or local facts. It checks the actual [core terms](crates/core/src/term.rs), not the source expressions. Replay also records executable definition order and the input manifest. Neither backend needs source expressions to reconstruct those. Only replay exports `Code`, whose phase excludes unresolved metas, matches and evidence slots. Type annotations retained for lambdas and lists are checked, then ignored by the [evaluator](crates/eval/src/lib.rs).

Reduced replay checks the bundled prelude, including the proofs behind opaque signatures, and every linked user declaration without residual matches, recursive self-calls, certificate slots or theorem-driven arithmetic conversion. `naktam check --reduced` and `naktam_verify::verify_reduced` remain explicit spellings of the default. **There is no fallback.** The [integration suite](tests/integration.sh) checks every top-level `tests/*.nk` program and `pkgs/main.nk` in both spellings.

A replay failure can mean the elaborator could not construct the required term. For instance, arithmetic indices can use checked `transport` or `rewrite` applications in either direction, but this search is bounded and does not cross binders. The former `compat` feature, `--compat` option and `verify_compat` API have been removed.

The second pass checks inserted arguments even when a function ignores them. For example, `discard : {a : Type} -> a -> Nat` cannot take a proof `p : 0 === 0`: the inferred argument `0 === 0` has sort `Prop`, not `Type`. The rechecker also checks erased evidence in its local context, reconstructs recursor layouts, and validates the entry application against the supplied names and object kinds. Only the rechecked definitions and layouts reach `Verified`. A `core check failed` diagnostic points to the declaration that failed replay.

The elaborator's [evidence search](crates/verify/src/evidence.rs) proposes derivations. [Proof lowering](crates/verify/src/lower/proofs.rs) expands them before moving branch binders. Replay checks explicit proofs in signatures, constructors, bodies and entry arguments. It does not rerun search. [`All`, `Member` and their proofs](crates/verify/src/list-proofs.nk) are recursive Naktam definitions checked before their implementations are hidden. Long proofs use groups of up to 16 blocks of 16 elements so that one theorem application can cover 256 positions. Adjacent groups share tails through ordinary let bindings rather than copying each remaining suffix. The kernel checks ordinary applications against the actual list and requested key, without a membership-specific rule. Proof expansion is still bounded.

The [history library](crates/verify/src/history.nk) builds type selectors and sequences proof continuations for recursive calls on deeper descendants. The compiler chooses the paths; ordinary application checks the result and child types.

The [inductive rechecker](crates/kernel/src/data.rs) checks constructor positivity and uniform parameters, then checks the generated eliminator signatures against those constructors. For example, the second recursive hypothesis for `Node l r` must concern `r`. Using `l` twice would give a well-formed type but the wrong induction rule.

`drv` and `package` select a [checked Naktam adapter](crates/verify/src/build.nk) by its input field names. The adapter supplies an empty environment or absent hash when omitted. The call to the host requires evidence that every environment field contains text and that every key passes the [Naktam policy](crates/verify/src/build-policy.nk). The kernel checks those arguments like any other function application. The host still handles output references, concrete hash validation and store operations.

This is a separate typing pass, **not an independently audited proof kernel**. The primitive and host interfaces, conversion, inductive formation and elimination rules remain trusted. Index inversion, coverage and structural descent guide elaboration, not replay. The checker and evaluator have not been formally proved equivalent.

The [core mutation tests](crates/verify/src/kernel/tests.rs) change terms, types or runtime layouts after successful elaboration and require replay to reject them. Run `cargo test --locked -p naktam-verify kernel::tests`.

The [soundness regression suite](crates/cli/tests/soundness.rs) pairs invalid programs with accepted examples. Run it with `cargo test --locked -p naktam-cli --test soundness`. Equality retains the type of its operands even when proofs erase to the same runtime value. Inference does not guess a function or record from equal application results or projections alone.

- There is no general tactic engine, unbounded conversion or complete inference. Explicit signatures or motive annotations may be needed. Equality and evidence are deliberately distinct from runtime comparison.
- Inductives support direct, strictly positive recursive fields with uniform parameters. Mutual recursion, higher-order recursive fields, and general well-founded recursion are not supported. Index refinement is conservative. A match that binds a large field (such as an existential `Type`) must have a small result; a type index already determined by the scrutinee introduces no such binding. Naturals and lists retain `foldNat`, `foldList`, `inductNat` and `inductList`.
- Outside the bundled `Std.*` namespace, modules are sibling files, not a package registry. Incremental checks are cached per importing root, not per expression. References cover open projects and their imported files. Incomplete documents use best-effort completion.
- Interpolation does not support nested braces. The Nix backend targets `/nix/store`. Static builds support input-addressed and single flat SHA-256 fixed outputs. Generated graphs use content-addressed derivations and require [additional Nix features](BUILD.md#dynamic-exports-and-selectors). Treat fixed-output builders as trusted code: they can have network access.
