# Automatic parallelism

There is no language switch or second build scheduler. Naktam checks and
constructs a symbolic graph. Nix still owns the store and schedules independent
derivations. Only a running builder sees its Nix core allocation.

## What can overlap?

* **Separate projects.** `package check` resolves packages once, then checks
  the public interface, distinct target files and any implicit `main.nk` in
  separate databases. `diff` can analyze its two sides at the same time.
  Results and errors are read in the old order: public before named targets
  before implicit main, and left before right. Workers may finish after an
  earlier error; they do not print results or apply a candidate pin.
* **Compiles in one workspace.** `Std.Operation.buildPlan` preserves the
  barriers of `Std.Task.Plan`. A static `batch`/`barrier` pair can run in
  waves of at most `min(NIX_BUILD_CORES, 64)` compiler processes. Missing,
  invalid or zero allocations mean one. A wave drains every started child
  and emits captured streams in plan order. Failure stops later waves and
  stages. Unpacking, directory creation, linking, archives, tests and
  installation remain ordered. There is no parallel interpretation of an
  arbitrary `bind` or a deferred workspace continuation.
* **Modules.** The [elaborator](../crates/verify/src/modules.rs) groups
  adjacent value modules in linked order. A dependency on an earlier member
  of the group, including an imported dictionary candidate, ends the group.
  Each sibling sees the same checked prefix. Successful closed proposals
  merge in order, relocating new binder IDs and retaining dictionary
  registrations. Errors, uncertain relocation or a changed normalization
  cache cause a retry at the original serial position. Data declarations,
  the entry module, editor information and resolution traces stay serial.
  Copying a large prefix to check tiny modules loses time, so the minimum
  module size is 32 declarations plus one per 32 preceding declarations.
  **The reduced kernel still rechecks the entire linked submission in order.**
  No worker certifies a module or supplies an executable interface.
* **Construction.** For strict `independent`/`B.both` operands and literal
  `B.collect` rows, [workers](../crates/eval/src/branches.rs) share immutable
  bindings and keep their own graph additions. Eligible jobs return pure
  numbers, text, or references, with at most one new ordinary producer per
  reference job. Only after all candidates succeed are nodes appended in
  checked operand order (canonical label order for rows) and new result
  handles rebased. Existing references, including
  named outputs in arguments and environment values, keep their indices.
  Collection still runs the checked dictionary over the original product
  layout. Shared pending thunks, failures, effects, deferred reads and more
  complex results use normal evaluation instead. Demand-driven graphs,
  including selected exports, do not speculate about unrequested siblings.

[Compiler workers](../crates/core/src/parallel.rs) share a nonblocking
process budget: at most three extra threads, fewer if the available CPU count
is below four. The caller also works. Nested requests cannot multiply this
allowance. The cap limits simultaneous checker copies, **not** total memory;
checking two large projects together can roughly double peak RSS. The budget
is separate from Nix's per-derivation allocation.

The [native builder](../crates/eval/src/residual/batch.rs) checks every
command in a batch before starting it. It recognizes only a restricted
`cc`/`gcc`/`c++` single-object compile shape with an existing local source,
recognized options and distinct, absent `.o` files under the working tree.
It resolves aliases of parent directories. Otherwise the whole batch runs
serially. This is not a proof about compiler wrappers, includes or arbitrary
side effects: the plan author still owns dependencies beyond the output keys.

## Reproduce

On Linux, use sibling checkouts and a release compiler. The default benchmark
uses only local source and symbolic inputs. It interleaves runs with one and
up to four CPUs allowed by process affinity, preferring different physical
cores. It checks byte-identical stdout, samples CLI thread counts and reports
median wall time, CPU seconds per wall second and peak RSS from `wait4`.

```sh
cargo build --locked --release -p naktam-cli
python3 tests/parallel.py --collection ../naktam-pkgs --runs 3
# With pins and the M4 output already provisioned, also register the graph
# and ask Nix to rebuild and compare the same output at both allocations:
python3 tests/parallel.py --collection ../naktam-pkgs --runs 3 --rebuild
```

The module fixture checks four independent files of 90 functions returning
28-field records. The evaluation fixtures use two or four pure 600,000-step
natural folds. All include CLI startup, elaboration and full replay. The real
collection compares `main.nk` with `examples/client/tuned.nk` for `diff`.
`add` uses warm registration hints. GNU M4 uses `nix build --offline --rebuild`
with one Nix job and explicit `--cores`; daemon CPU and memory are not
included in CLI resource measurements. Timings are observations, not gates.

## Local results

Three runs per allocation on a shared x86-64 Linux Ryzen 5 5600X, Rust
1.99.1, Nix 2.36.1. The baseline is the **same release binary** confined to
one CPU, not a different implementation. Other checks were using the machine;
small differences should not be read as wins. The paired columns show one
then four allowed CPUs, not a promise to occupy four cores.

| Work | Wall seconds, 1 → 4 | Speedup | CPU equivalents, 1 → 4 | Peak RSS MiB, 1 → 4 |
|---|---:|---:|---:|---:|
| Collection `package check` | 2.579 → 2.094 | 1.23× | 0.99 → 1.73 | 122 → 230 |
| Collection `diff` | 3.130 → 2.434 | 1.29× | 0.99 → 1.82 | 132 → 239 |
| GNU M4, 82 compiles plus other stages | 9.251 → 5.104 | 1.81× | — | — |
| Four independent modules, `types` | 0.695 → 0.490 | 1.42× | 0.99 → 1.16 | 116 → 143 |
| `independent` | 1.084 → 0.788 | 1.38× | 0.99 → 1.36 | 23 → 24 |
| `B.both` | 1.085 → 0.792 | 1.37× | 0.99 → 1.36 | 24 → 24 |
| `B.collect` | 1.781 → 0.805 | 2.21× | 0.99 → 2.16 | 24 → 24 |
| Collection `check main.nk` | 1.291 → 1.333 | 0.97× | 0.99 → 0.99 | 121 → 121 |
| Collection `graph main.nk` | 1.621 → 1.560 | 1.04× | 0.99 → 0.99 | 126 → 125 |
| Collection warm `add` | 2.710 → 3.042 | 0.89× | 0.91 → 0.93 | 128 → 127 |

The collection's public and default checks and the two `diff` sides each used
up to two threads. The independent-module and four-field fixtures reached
four; the pairs used two. **Checking or graphing the collection's one entry
still used one thread.** The small linked modules and demand-driven graph do
not benefit from the two synthetic optimizations. Registration was slower in
this sample; it has no new parallel path.

## Correctness checks

```sh
cargo test --workspace --release --locked --offline
bash tests/kernel.sh
cargo build --workspace --locked
bash tests/integration.sh
bash tests/objects.sh target/release/naktam
python3 tests/unified.py
export PATH="$PWD/target/release:$PATH"
cd ../naktam-pkgs
python3 tests/check.py --git --build --export --member-release
python3 tests/source_store.py
```

The [workspace tests](../crates/cli/tests/parallel.rs) use a rendezvous, not a
speed threshold, to prove two compilers overlap, a third waits, and failure
drains the running sibling without linking. Compiler tests cover a shared
nested budget, conflicting diagnostics, dependent modules, serial versus
merged terms and full replay, branch rollback and named output sharing.

For the 17-product collection, the full resolution diff, types, graph and
registered identities matched byte for byte at 1, 4 and 12 available CPUs.
The same graph and registration check covered a shared `dev` dependency and a
24-field collection of named outputs. Nix realized all 17 products with four
jobs and three cores per job. Runtime smoke checks passed, with no check-only
trees in the runtime closures. The new embedded builder and explicit stages
**do change derivation paths compared with the old compiler**. Against the
pre-change outputs, seven NARs matched exactly; the other ten matched after
substituting the changed store paths. Changing the CPU allocation alone did
not alter identities, and Nix accepted all six M4 comparison rebuilds.
