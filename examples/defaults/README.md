# Record completion at a package boundary

[`Package.nk`](Package.nk) exports a builder with a fixed result schema and
an abstract input. `name` and `source` are required. The caller can replace
`compiler` and `flags` independently. [`main.nk`](main.nk) calls it with two
different input types and reuses one result. This is a graph example, not a
buildable C toolchain. From the repository root:

```sh
naktam graph examples/defaults/main.nk \
  gcc=drv:/nix/store/gcc.drv^bin clang=drv:/nix/store/clang.drv^bin \
  source=store:/nix/store/source
```

The compiler needs no Nix installation to check or graph the example. The
paths above stand for external inputs. Look for the `bin` selections, `-O2`
on `x86_64-linux`, `-Os` on `aarch64-linux`, and two nodes for three exports.

## Scale

```sh
cargo test --release --locked -p naktam-cli --test defaults defaults_scale -- --ignored --nocapture
```

The [test](../../crates/cli/tests/defaults.rs) cycles through default-only,
input-only and overridden `Nat` fields. It reverses the input order and checks
every field in the result. The times below are sample medians in milliseconds
on x86-64 Linux, five runs per size after one warm-up. Parsing/linking is
outside the timers. Evaluation includes printing the whole result.

| Fields | Verify (including replay) | Evaluate and render | Adapter generation¹ | Reduced replay¹ |
|---:|---:|---:|---:|---:|
| 8 | 5.36 | 0.13 | 0.04 | 1.77 |
| 32 | 10.72 | 0.31 | 0.21 | 5.88 |
| 128 | 44.25 | 0.99 | 0.93 | 34.21 |
| 512 | 280.75 | 3.66 | 4.08 | 257.66 |
| 1024 | 694.84 | 8.08 | 8.38 | 619.75 |

¹ The last two columns are a separate profiling run of the same test with
local timers around `completion_function` and `kernel.recheck` including
submission. They are **parts** of verification, not extra costs. The test
itself reports only the first two columns and imposes no timing thresholds.

A naive projection copies the input layout into each field path. Instead,
completion shares each used fork with an ordinary let, scoped at the lowest
output branch containing its users. The wide-row measurements still show
that replay dominates; these are not linear-time guarantees. No change to
kernel rules or the replay path is required.
