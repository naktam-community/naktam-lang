#!/usr/bin/env bash
# Keep the production kernel independent of frontend and execution code.
set -euo pipefail
export LC_ALL=C
kernel=(cargo tree --locked -p naktam-kernel --no-default-features --edges normal,build --prefix none)
direct=$("${kernel[@]}" --depth 1 | awk 'NR>1 {print $1}' | sort -u)
diff -u <(printf '%s\n' anyhow naktam-core num-bigint) <(printf '%s\n' "$direct")
# Core shares syntax types, but neither may silently pull in another
# Naktam crate. Check transitive edges as well as the direct manifest.
local_deps=$("${kernel[@]}" | awk '/^naktam-/ {print $1}' | sort -u)
diff -u <(printf '%s\n' naktam-core naktam-kernel naktam-syntax) <(printf '%s\n' "$local_deps")
features=$(cargo tree --locked --workspace --edges normal,build --prefix none --format '{p}:{f}' | grep '^naktam-kernel ')
if [[ $features == *test-support* ]]; then
    echo 'kernel test probes selected in the production graph' >&2
    exit 1
fi
cargo test --locked -p naktam-kernel --no-default-features
