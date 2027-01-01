# Building a nixpkgs subset from source

Use `naktam build pkgs/main.nk --output tree` to request only tree and its
dependencies. `cargo xtask unified` exercises all 15 packages and the
manifest round trip without Nix expression evaluation.

[Catalog.nk](../pkgs/Catalog.nk) ports 15 recipes from the revision in [flake.lock](../flake.lock) to `x86_64-linux`. The [Build entry](../pkgs/main.nk) composes typed products without discarding program, library, linkage or header evidence. The graph has **15 package builds, 15 fixed-output downloads and one shared tool environment**. None of the catalog recipes runs `configure`, Make, CMake or `genericBuild`.

[pkgs/naktam.lock](../pkgs/naktam.lock) pins 11 bootstrap providers, including
the compiler and linker wrappers. These have their own transitive dependencies;
this is not a bootstrap from scratch. `cargo xtask catalog --verify` audits
the provider paths, builder images and direct package edges in Nix.

[Sources.nk](../pkgs/Sources.nk) pins versions, archive formats, URLs and flat SHA-256 hashes. [Stdenv.nk](../pkgs/Stdenv.nk) keeps the role and name on each source. `ProgramPlan name language` and `LibraryPlan name stem abi headers linkage` are ordinary records: inspect or override them before calling `S.program` or `S.library`.

[Product.nk](../pkgs/Product.nk) describes the result, not the recipe. A program exposes `drv` and a named `executable` reference. A library exposes `drv`, `headers` and exactly the `shared` and/or `static` references its linkage supports. The same ABI index determines the installed SONAME and the library’s type. [Catalog.construct](../pkgs/Catalog.nk) returns these records; [main.nk](../pkgs/main.nk) exports their derivations.

`Catalog.jobs` builds the shared bootstrap stage and returns a record of
individually selectable computations. The [tree entry](../pkgs/tree.nk)
binds only `jobs.tree`. For a subset, select the jobs first:

```haskell
!{ Object = "Std/Object.nk", Catalog = "Catalog.nk", Boot = "Bootstrap.nk", B = "Std/Build.nk",
   bash : Object.ProducerRef = "bash", compiler : Object.ProducerRef = "compiler", linker : Object.ProducerRef = "linker", libc : Object.ProducerRef = "libc",
   filesystem : Object.ProducerRef = "filesystem", archive : Object.ProducerRef = "archive", gzip : Object.ProducerRef = "gzip",
   xz : Object.ProducerRef = "xz", diffutils : Object.ProducerRef = "diffutils", gawk : Object.ProducerRef = "gawk",
   checkGrep : Object.ProducerRef = "checkGrep" }

main = {
  pins = { bash, compiler, linker, libc, filesystem, archive, gzip, xz, diffutils, gawk, checkGrep };
  jobs <- Catalog.jobs (Boot.fromDrvs pins);
  libs <- B.collect { libpng = jobs.libpng, zlib = jobs.zlib };
  pure { default = libs.libpng.drv, zlib = libs.zlib.drv }
}
```

`Catalog.construct` [collects](../BUILD.md#select-or-collect-named-jobs)
the whole record instead. In both cases the exported zlib is the one
libpng uses. `Catalog.exports` returns a record of producer identities.

## Use the catalog from another project

The [public client](../examples/downstream/public.nk) needs only
`Packages/Library.nk`. This [ordinary checked module](../pkgs/Library.nk)
exports the default plans, zlib options and constructor, provider conversion
and named jobs. It hides the layout of the zlib recipe from this client:

```haskell
options = override Packages.zlibOptions { flags = ["-O2", "-static-libgcc"] }
plans = override Packages.defaults { zlib = Packages.zlibWith options }
```

Compare it with the original client, or [freeze each entry](usage.md#freeze-a-project)
to detect edits to its source dependencies. The source closures differ but
the selected product and sharing are unchanged.

```sh
naktam diff examples/downstream/main.nk examples/downstream/public.nk \
  --library Packages=pkgs --inputs pkgs/naktam.lock --all
```

The [downstream client](../examples/downstream/main.nk) imports the catalog,
bootstrap providers and zlib recipe through `Packages/`. It changes the
zlib flags in its own source, passes the replacement to `Catalog.jobsWith`,
and selects only `jobs.libpng`. No upstream edit or copy is needed.

```sh
naktam check examples/downstream/main.nk --library Packages=pkgs --inputs pkgs/naktam.lock
naktam inspect examples/downstream/main.nk --library Packages=pkgs --inputs pkgs/naktam.lock
```

The source root and provider identities are separate arguments. The result
has nine producers: the tool environment, four downloads and the workspaces
for bzip2, patchelf, zlib and libpng. The client's `default` is the same
libpng derivation exported by `shared.nk`. To review a library update without
building, [compare the client against two roots](usage.md#compare-two-constructions).

## Choose the scope of a replacement

**Change a plan before composing to affect its consumers. Select a job
after composing to change just that export.** The jobs keep the dependencies
they were given. Replacing `jobs.zlib` cannot retroactively change the zlib
captured by `jobs.libpng`.

[Custom.nk](../pkgs/Custom.nk) changes the optimization flag for zlib's
library build from `-O3` to `-O2`. Its archive, shared library and headers
still have the types that both consumers require. This is a plan update,
not a new package name or a new source version:

```haskell
options = override Zlib.options { flags = ["-O2", "-static-libgcc"] }
zlib = override Zlib.plan { products = Zlib.productsWith options }
plans = override Catalog.defaults { zlib }
```

`Catalog.defaults` contains the 13 non-bootstrap recipes. The type of each
field comes from that recipe, including its dependency arguments. For example,
`override Catalog.defaults { zlib = Catalog.libogg }` fails during checking.
`Catalog.jobsWith plans tools` returns selectable jobs.
`Catalog.constructWith plans tools` collects them. Both take the tool
providers separately.

To use two configurations together, bind `compose <- Catalog.prepare tools`
once and apply `compose` to each plan record. This shares the bootstrap
stage. `Custom.variants` also uses `S.shareSource` to give both versions of
each library the same download producer. The compilation jobs stay distinct.
Here is the whole consumer selection in [local.nk](../pkgs/local.nk):

```haskell
products <- B.collect (override jobs.standard { libpng = jobs.custom.libpng });
```

| Entry | Symbolic nodes | Effect relative to the default catalog |
| --- | ---: | --- |
| [main.nk](../pkgs/main.nk) | 31 | Both consumers use the exported default zlib. |
| [local.nk](../pkgs/local.nk) | 32 | Only `libpng` changes among existing exports. `zlib-custom` is added; `libdeflate` still tests against `zlib`. |
| [shared.nk](../pkgs/shared.nk) | 31 | `zlib`, `libpng` and `libdeflate` change together. |
| [variants.nk](../pkgs/variants.nk) | 11 | Only the two pairs are exported: `zlib` and `libpng`, plus `zlib-custom` and `libpng-custom`. |

Inspect the graphs without store access, or explicitly register and realize
the examples with the provisioned pins:

```sh
naktam diff pkgs pkgs/local.nk
naktam diff pkgs pkgs/shared.nk --json
naktam why pkgs/local.nk libpng zlib-custom
naktam why pkgs/local.nk libdeflate zlib
naktam inspect pkgs/local.nk
naktam graph pkgs/variants.nk
nix develop --command cargo xtask unified
```

The acceptance test compares [`why` paths](usage.md#explain-a-dependency)
with the direct derivation inputs and selected outputs, forwards the
four-export manifest and checks actual runtime references. Changing the zlib
used by libdeflate's tests changes its derivation but does **not** introduce
a runtime reference to zlib. Each libpng output references its own zlib.

## Independent compression projects

[The multi-project example](../examples/projects/README.md) builds a C client
against libpng and zlib. Compression, graphics and application each have a
separate source root and communicate through named manifests. The consumer
imports typed product contracts, so it checks header and shared-library views
without loading either recipe. The same graphics construction accepts a native
producer, an external `dev`/`out` producer, preselected outputs or direct stores.

The offline regression runs with symbolic pins; `cargo xtask projects`
registers the products, inspects derivation edges and runtime references, and
runs the executable. It verifies interchange without Nix-language evaluation.

## Supply an external library

For example, with `Z` bound to [ZlibRecipe.nk](../pkgs/ZlibRecipe.nk) and `Png` to [PngRecipe.nk](../pkgs/PngRecipe.nk):

```haskell
build = stage => {
  z <- Z.build stage;
  png <- Png.build stage z;
  pure { default = png.drv, producer = z.drv,
         runtime = z.shared, headers = z.headers }
}
```

The native zlib exposes three typed views of one `out` selection. Libpng uses `headers` and `shared`; libdeflate uses `headers` and `static` for tests. Neither consumer chooses Nix output names. A foreign provider with separate outputs can declare the mapping explicitly:

```haskell
adapt = d => {
  api = S.interface "z" "1" ["zlib.h", "zconf.h"];
  Z.foreign api ["dev", "out", "static"] { headers = "dev", shared = "out", static = "static" } d
}
```

The checker requires the declared stem, ABI and headers and checks each mapping against the declared output list. Graph construction also checks selected names against locally defined producers. For external derivations the manifest is a provider assertion: the checker cannot inspect the actual outputs, files or ABI. A producer identity alone is not a library.

[The split adapter](../pkgs/png-split.nk) uses `Z.split` for a provider without an archive. [The direct adapter](../pkgs/png-stores.nk) uses `Z.fromStores` for independent roots with no common producer. Both pass just the two required fields to `Png.recipe`. With provisioned bootstrap and external zlib pins, `cargo xtask libraries` checks actual files, inspects dependency edges and builds libpng in all three configurations, including a native manifest round trip.

[Phases.nk](../pkgs/Phases.nk) remains available for generic configure/make, make-only and CMake experiments outside the catalog. Its `S.build` adapter takes a separate record with `bash` and `stdenv` paths, not the native runtime.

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

For optional upstream provisioning and comparison, run
`cargo xtask catalog --verify` with flake-enabled Nix. The task builds the
release CLI unless you supply `--cli PATH`. This uses
[inputs.nix](../pkgs/inputs.nix) outside the ordinary Naktam workflow.
`--verify` checks [naktam.lock](../pkgs/naktam.lock), cached/uncached parity and exact bootstrap output selection, upstream versions and the twelve matching flat source paths without building the packages. Repeat it after garbage collection to provision the bootstrap derivations. The full benchmark compares all 16 selected builds (including `default`) with the outputs of the full graph. It also checks `tree`, `libdeflate` and `xxhash`: upstream pins unpacked trees, so it extracts the three archives and compares their NAR hashes. On updates, review `Sources.nk` and `Catalog.nk`; `cargo xtask catalog --lock` changes only the bootstrap pins. The adapted recipes retain the [nixpkgs license](../pkgs/COPYING).

The port uses one `out` per recipe rather than splitting headers, manuals and libraries. It selects `libpng` without APNG on both sides. Cross compilation and other platforms are not covered.

## Native C and C++ builds without Make

[The `tree` recipe](../pkgs/Catalog.nk) lists 13 C translation units in link order. [Std.C](../Std/C.nk) models compilation and linking as pure operations. A `Unit` takes a working directory and a stem; `C.Unit P.work "main"` reads `./main.c` and produces `./main.o`. The plan stores the objects and libraries, not just a list of command lines. To inspect a small plan without a compiler or the Nix store, save this as `plan.nk` and run `naktam eval plan.nk`:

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

[Std.Toolchain](../Std/Toolchain.nk) checks both the tool role and the declared search path. In the example, `TC.Ar` is not a C driver and `TC.GCC` is not in the manifest. Either substitution fails before execution. The compiler requires `mkdir` because its PIC plans can create object directories. `TC.manifest kit` returns the very list used in membership proofs. The lower-level `C.compiler` is still available for custom drivers.

For C++, use `TC.cxxCompiler kit TC.CXX C.cxxDefaults` with `"c++"` and `"mkdir"` in the manifest. `C.compile` then selects `.cc` rather than `.c` and `C.link` uses the C++ driver. `Frontend target lang`, `Translation target lang mode` and `Binary target lang` keep the language through linking. The C aliases still work. C and C++ standards are distinct, and a link cannot mix object languages. The library plans and companion suites are still C-only.

[Native.nk](../pkgs/Native.nk) produces a plan of typed actions. A generated native executable runs the plan in a single package sandbox. Object files are not separately cached. [tree.nk](../pkgs/tree.nk) can build the same package as the catalog without assembling the full graph. After provisioning the pins above:

```sh
target/release/naktam graph pkgs/tree.nk
target/release/naktam build pkgs/tree.nk
result/bin/tree -J --noreport result/bin
```

The native `lzip` → `ed` chain uses neither configure nor Make. `ed` supplies the built `lzip` executable to tar by store path, not through `PATH`. Both packages run the release’s `testsuite/check.sh` with Bash after linking and before installation. `Native.check` verifies that the declared helpers are available. `Native.checkUsing` adds the ported `gnused` binary directory only to `ed`’s test `PATH`; the runtime doesn't pin another copy of sed. The `red` script is installed executable without ELF processing, alongside its relative manual-page link.

## Building GNU releases without Autoconf

[GNU.nk](../pkgs/GNU.nk) turns a `NativeSource Program key` and a `GNU.Release` into a `NativePlan key`. A release specifies its program name separately from the package key (`sed` vs. `gnused`), source directory, primary and additional units, config template, compatibility modules, languages and documents. For example, [GNURecipes.nk](../pkgs/GNURecipes.nk) builds `hello` with `GNU.properNames` while M4 also needs subprocess, file and formatted I/O support.

- A `GNU.Module` groups gnulib units with `C.Definition` values, target requirements, C declarations and generated files. `Config.checks` checks required declarations before compilation. `Config.header` renders the definitions, including the source version and the output-relative locale directory. The builder disables the template’s `#undef` placeholders but retains the release’s own attribute and inline macros. It never evaluates configure scripts or Makefile rules.
- These are **pinned Linux/glibc decisions**, not general feature detection. The plans use glibc wide-character functions, the release’s no-SELinux headers for sed, and a store-qualified Bash for M4’s `syscmd` and `esyscmd`. That last path is an intentional direct dependency of `gnum4`. Review module lists, declarations and templates on source or toolchain upgrades.
- The builder installs the release `.gmo` catalogs as `share/locale/<language>/LC_MESSAGES/<program>.mo` (46 for Hello, 42 for sed and 27 for M4). `GNU.documents` installs the real compressed manual and Info files, including both split M4 parts. `which`, `lzip` and `ed` reuse the same document installer.
- All three run `--version` after linking. Hello runs six upstream scripts, excluding the clock-dependent full-moon test. The full benchmark parses the catalogs, checks installed prefixes and documents, and exercises multibyte sed substitution and M4 macro and shell expansion. This is not the full sed or M4 upstream suite.

## Static and shared libraries

[Std.Library](../Std/Library.nk) models the product as `Plan target linkage`. An `Archive` can use ordinary or position-independent objects. `Dynamic`, `Dependent` and `Dual` require a nonempty `Objects target C.PIC` built with `C.compilePIC`. The archiver, compiler and objects must agree on the target. `Dual` compiles once and uses the same objects for both products.

[ZlibRecipe.nk](../pkgs/ZlibRecipe.nk) specifies 15 translation units, a linker version script, the Linux/glibc configuration and template substitutions. One layout derives `libz.a`, `libz.so`, the SONAME `libz.so.1` and the release filename `libz.so.1.4`. The declared headers also drive installation. `Product.header pkg.headers "zlib.h"` needs membership evidence; `Product.staticLibrary pkg.static` and `Product.sharedLibrary pkg.shared` select the corresponding files for a native C link.

The build compiles and runs upstream's `example` and `minigzip` against the installed library in three configurations: static, shared and static with 64-bit file offsets. Each also checks a compression round trip. As with `tree`, the [standalone zlib entry](../pkgs/zlib.nk) needs no CMake pin. `cargo xtask catalog --verify` checks that both standalone derivations match the catalog.

```sh
target/release/naktam build pkgs/zlib.nk
ls -l result/lib
```

[OggRecipe.nk](../pkgs/OggRecipe.nk) builds just the shared library and runs both upstream self-tests. It separates the source version (`1.3.6`) from the library filename (`libogg.so.0.8.6`) and SONAME (`libogg.so.0`). `ogg.static` is a type error because the installed linkage is `Lib.Shared`. `libvorbis` asks for evidence that the provider includes a shared library and all three Ogg headers. For a dual provider, pass its `drv`, `headers` and `shared` fields.

[Std.ELF](../Std/ELF.nk) pairs each product’s working and installed paths. `ELF.install` sets executable permissions for programs and shared libraries, but not archives. All three can be stripped; `ELF.shrink` requires a dynamic product and a kit with `patchelf`. `ELF.wrapperRpath` takes an output directory, not a file or an arbitrary string. These checks describe the plan, not the bytes of the files.

## Checking target features and linking dependent libraries

[Std.Config](../Std/Config.nk) turns a list of `Requirement target` records into a C probe and compiler definitions. A requirement pairs a header, function declaration or architecture-specific feature with a macro. For example, `Config.SSE2` is specific to Linux x86-64; using it with an AArch64 compiler fails verification. The build runs `-fsyntax-only` with the recipe’s actual compiler and include paths. It checks declarations, not linkability, and stops on missing features rather than guessing fallbacks. The evaluator never inspects the host headers or executes target binaries.

`Lib.Dependent` adds target-matched link inputs after the PIC objects. `Product.sharedLibrary` supplies the provider’s file and runtime directory. `S.noExtras` is the starting point for generated files, additional shared objects, versioned include directories, upstream scripts and propagated libraries. The installer writes `nix-support/propagated-build-inputs` directly from those typed dependencies.

- [PngRecipe.nk](../pkgs/PngRecipe.nk) uses the release’s AWK generators and the C preprocessor to derive `pnglibconf.h` and the `PNG16_0` symbol map against the selected zlib. It installs the shared library, `pngfix`, `png-fix-itxt`, config script, headers and manuals, then runs all 36 release test scripts, including the exhaustive image suite.
- [VorbisRecipe.nk](../pkgs/VorbisRecipe.nk) links `libvorbis` against Ogg, then builds the `vorbisfile` and `vorbisenc` companion libraries against the installed core. It runs the sharedbook self-test and the upstream encode/decode suite. The three libraries share one output; the typed primary linker stem is `vorbis`.

[Libtool.nk](../pkgs/Libtool.nk) derives names and installed `.la` metadata from the same ABI description. The `.la` files are data, not executables. The full benchmark compiles and runs a separate C client of both installed library chains and checks their SONAMEs, search paths and consumer metadata.

## Tools and tests built with a library

`Native.Suite kind` describes a group of C programs that use one of the package's installed libraries. `Lib.useArchive kind` requires evidence that the producer builds an archive; `Lib.useShared kind` requires a shared object. These selections are also used by the library targets in [CMakeExport.nk](../pkgs/CMakeExport.nk). For example, `Lib.useArchive Lib.Shared` fails before any derivation is registered.

- [XxhashRecipe.nk](../pkgs/XxhashRecipe.nk) uses `Lib.useShared Lib.Shared` to link `xxhsum`. The linker records the installed library directory as a runtime search path. The build then runs the installed executable's `--version` sanity checks.
- [DeflateRecipe.nk](../pkgs/DeflateRecipe.nk) uses `Lib.Separate` for ordinary and PIC object sets with different symbol visibility. It chooses the CPU feature source by target. `Lib.useArchive Lib.Both` selects the static library for the tools. The suite publishes `libdeflate-gzip` and its hard-link alias `libdeflate-gunzip`, compiles two uninstalled helpers and runs eight upstream tests. Common objects are compiled once. Test objects get the zlib include path and archive directly from the typed provider; the published tool does not link to zlib.

The full benchmark obtains CMake separately from the pinned nixpkgs revision **only for consumer testing**. It checks version selection, runs the exported `xxHash::xxhsum` target, and compiles and runs C clients of `Ogg::ogg`, `xxHash::xxhash` and both libdeflate targets. `--verify` skips this test and does not need a CMake pin.

## Delivering builders to Nix

[Bootstrap.nk](../pkgs/Bootstrap.nk) assigns distinct provider types to the compiler, linker, libc, filesystem utilities, tar, decoders and helpers. The same groups determine both the names used in membership proofs and the absolute paths symlinked into `tools` and `checks`. Bash is available to upstream scripts, not on the compiler search path. The decoder uses `output inputs.xz "bin"` directly, without a wrapper derivation.

[Runtime.nk](../pkgs/Runtime.nk) assembles these tools once without sourcing `stdenv/setup` or discovering commands on an inherited `PATH`. It checks that the compiler uses the selected linker and that both wrappers report the pinned libc before installing links. Native workspaces install the tools and run each recipe directly, without per-package materializer derivations. Upstream C/C++ sources such as `lzip` still need their own compilers.

[Seed.nk](../pkgs/Seed.nk) extends the build path in two steps. `S.initial` supplies only the pinned tools. `S.buildTool` checks the archive decoder against the current stage and returns both a named program product and a new stage with that executable’s directory prepended to `PATH`. The upstream check directory remains unchanged.

1. Build `bzip2` 1.0.8 from a gzip archive. Link the codec directly into the command and check all three release samples in both directions. This is the command and manual, not a separate libbz2 or recovery utility.
2. Use that decoder for the `.tar.bz2` release of `patchelf` 0.15.2. Build it with C++17. Neither seed tool needs a private output RPATH, so both are stripped without calling `patchelf`.
3. Use the completed stage for the other 13 builds. Their ELF installation steps shrink RPATHs with this `patchelf`, and GNU M4 uses this `bzip2` for extraction. The benchmark checks the actual paths and dependencies at each step.

[Linux.nk](../pkgs/Linux.nk) uses the build manifest to select the compiler and archiver, and lowers `TC.Hardening` into the Nix wrapper settings. `Fortify3` enables both the base and level-3 flags. Wrapper target markers, purity settings, seed, timestamp, timezone, RPATH and the stage-specific `PATH` are explicit in each native derivation; there is no sidecar configuration. This narrows what can be found by name, not what the tools themselves can access through absolute paths.

[Std.Archive](../Std/Archive.nk) derives the filename suffix, decoder requirements and GNU tar command from one `Tar a` value. `S.nativeSource Src.libogg` checks for `xz` in the native manifest, and `Src.gnum4` requires `bzip2`. For `.tar.lz`, the catalog supplies an `Product.Program "lzip"` rather than searching `PATH`. A `NativeSource role name` pairs the release with its checked extractor. Constructing a plan does not create a fetch derivation: the standalone `tree` and `zlib` graphs each have seven nodes (the initial tool environment and two nodes each for bzip2, patchelf and the requested package).

The permissions apply to operations constructed through this library. They are **not** a security boundary: an external process can use all the access provided by its sandbox. The filesystem primitives reject `..` and existing symlink components, but checks can race. Nix still provides isolation. See [tests/machine/actions.nk](../tests/machine/actions.nk) and [cargo xtask io](../crates/xtask/src/native.rs) for data separation, failure and concurrency tests.

## Scheduling independent work

[Std.Task](../Std/Task.nk) represents a `Plan a` as an ordered list of nonempty stages. `Task.serial` makes one stage per action; `Task.parallelBy key first rest` groups independent actions into one stage, falling back to serial order if two keys match. A stage must finish before the next can start. `Task.map` transforms actions without losing these boundaries. `Task.interpret` takes separate handlers for single actions and batches; `Task.flatten` gives a deterministic serial view.

`C.compilePlan` uses rendered object paths as keys while the actions are still typed `Translation target lang mode` values. `C.schedule` and `Lib.schedule` lower these plans to commands. Directory creation precedes compilation and linking follows the barrier, in source order rather than completion order. [Stdenv](../pkgs/Stdenv.nk) passes the plan to `Std.Operation.buildPlan` instead of flattening it. The [workspace builder](parallelism.md) runs eligible compile batches within `NIX_BUILD_CORES`, falling back to serial execution for other stages. Nix schedules independent producers. Distinct keys are not a proof of independence: callers must account for path aliases and side effects of custom compiler options. This is a staged schedule, not a general dependency solver.

## Measuring build speed

```sh
nix develop -c cargo xtask catalog            # build, smoke-test and measure warm operations
nix develop -c cargo xtask catalog --rebuild  # also recompile both sets, checking against stored outputs
```

The [smoke tests](../crates/xtask/src/catalog/smoke.rs) use the development shell's
`msgunfmt` to read installed translations. The external CMake consumer uses
Ninja. The runner supplies Ninja's `sh` from the pinned bootstrap shell for
that consumer only. Neither `msgunfmt` nor Ninja is a catalog build input.

The benchmark resolves the flake once, outside the timers. The warm measurements use fresh CLI processes and report medians of five runs. `naktam add` includes checking, graph evaluation, batched inspection of locked inputs and registration. It measures symbolic `graph` separately from registration with cold and warm image caches. None of these clears the Nix store. The upstream comparison imports the pinned nixpkgs expression and forces all 15 `.drvPath` values, without a flake evaluation cache. The `ed` test includes creating a result link in a temporary directory. It is a comparison of these workflows, not of two evaluators doing identical work.

For source timings the runner first realizes all outputs and build dependencies (potentially a substantial download). It then runs `nix build --offline --rebuild` by derivation path with four jobs and three cores per job, once per set. This excludes evaluation, registration and downloads, and does not delete any store paths. Both sets use the same Nix executor. A difference in compilation time can reflect recipe differences and scheduling; it does not measure the speed of the language.

The evaluator borrows closure bodies from the checked program and shares records and contextual text. The checker projects known fields before reducing whole records and reuses computed literal text lists within a pass. Neither the reduction cache nor proof assumptions cross from elaboration to core replay.

On an empty index the direct backend starts one `nix derivation add` process per node, up to four concurrently. `build --output` inspects and registers only the selected dependency closure. For example, `tree` needs the tool environment, bzip2, patchelf, tree and their three downloads. The other packages need not be realized or compiled into builders.

The [registration index](../crates/nix/src/hints.rs) stores only candidate `.drv` paths under `$XDG_CACHE_HOME/naktam` (default `~/.cache/naktam`). It is not a lockfile or a GC root. `add` and `build` still check and evaluate the graph, ask Nix for the candidate records in one batch, then compare every field with the newly rendered specifications in dependency order, accounting for output paths filled by Nix. Only exact matches skip registration. Even if a fixed-output download keeps its output path, a changed source URL changes its derivation and the downstream dependency edges. Missing, malformed or unavailable indexes fall back to normal registration. Removing the index is safe. `graph` and `emit` do not use it.
