# Independent compression projects

These three projects exchange Naktam manifests and typed interfaces without
importing each other's recipes. The source-composed application uses the same
checked graphics consumer as the producer and direct-artifact examples.

```sh
naktam graph examples/projects/application/source.nk \
  --library Packages=pkgs \
  --library Compression=examples/projects/compression \
  --library Graphics=examples/projects/graphics \
  --inputs pkgs/naktam.lock

# Register the producer, then let a separate graphics project forward it.
naktam add examples/projects/compression/main.nk --library Packages=pkgs \
  --manifest compression.lock
naktam add examples/projects/graphics/main.nk --library Packages=pkgs \
  --inputs compression.lock --manifest graphics.lock
naktam add examples/projects/application/main.nk --library Packages=pkgs \
  --inputs graphics.lock --manifest application.lock
```

`compression/select.nk` forwards `out` twice without building a recipe.
`graphics/split.nk` maps an external provider's `dev` headers and `out`
library. `graphics/stores.nk` accepts those selected outputs or independent
store paths. The application only imports product contracts and the manifest
interface. Its C program checks the versions declared by the PNG and zlib
headers against the functions in both linked shared libraries.

The offline regression checks producer sharing, output selections, an
optimization change, recipe independence and incompatible views. The
provisioned suite checks Nix derivation edges, built files and runtime
references, then runs the executable:

```sh
cargo xtask test-projects
nix develop --offline -c cargo xtask projects
```

The selected external zlib manifest declares its `dev` and `out` outputs.
Naktam can check that assertion and preserve those selectors; it cannot infer
an external provider's ABI or inspect its files during symbolic construction.
