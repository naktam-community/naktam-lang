.PHONY: all test
all:
	cargo build --locked --workspace
test: all
	cargo test --locked --workspace
	bash tests/integration.sh
	bash tests/objects.sh

# Optional verification tools; neither the compiler nor make test needs Lean.
.PHONY: formal crosscheck kernel-boundary verify
kernel-boundary:
	bash tests/kernel.sh

formal:
	cd formal && lake build
	cd formal && lake env lean -DwarningAsError=true Audit.lean
	cd formal && lake env lean -DwarningAsError=true ../tests/formal/Regression.lean

crosscheck: formal
	@set -eu; cases=$$(mktemp); trap 'rm -f "$$cases"' EXIT; \
	NAKTAM_FORMAL_CASES="$$cases" cargo test --locked -p naktam-verify --lib \
		kernel::crosscheck::emit_formal_cases -- --ignored --exact; \
	NAKTAM_FORMAL_CASES="$$cases" cargo test --locked -p naktam-cli --test core \
		formal_ -- --test-threads=1; \
	cd formal && lake env lean -DwarningAsError=true --run ../tests/formal/Crosscheck.lean "$$cases"

verify: test kernel-boundary crosscheck
	cargo fmt --all -- --check
	rustfmt --edition 2024 --check crates/eval/src/residual/*.rs

# Required on a provisioned Linux x86-64 Nix >= 2.36 runner.
.PHONY: test-dynamic
test-dynamic: all
	python3 tests/dynamic.py
	python3 tests/dynamic.py --rpc
	python3 tests/modules.py
	python3 tests/documents.py

.PHONY: native-independence compiler-equivalence
native-independence: all
	python3 tests/native-independence.py

compiler-equivalence:
	NAKTAM_IMAGE_CACHE=0 cargo test --locked -p naktam-cli --test build -- --test-threads=1

# Offline: the CLI fixtures use an empty PATH, symbolic pins and no realization.
.PHONY: test-staging test-composition test-review test-frozen test-projects
test-projects:
	cargo test --locked -p naktam-cli --test projects --test packages --test package_check --test package_workspace --test package_system --test package_diff

test-frozen:
	cargo test --locked -p naktam-cli --test frozen

test-staging:
	cargo test --locked -p naktam-cli --test staging
	cargo test --locked -p naktam-cli --test build -- known_persistence_ persistence_keeps_captures_ versioned_data_

test-composition:
	cargo test --locked -p naktam-cli --test composition
	cargo test --locked -p naktam-cli --test build -- named_collection_ named_selection_
	cargo test --locked -p naktam-cli --test backends -- catalog_graph_ catalog_substitutions_

test-review:
	cargo test --locked -p naktam-cli --test review
	python3 tests/review_scope.py --test
	python3 tests/review_scale.py --size 32 --runs 1

.PHONY: bench-review
bench-review:
	cargo build --locked -p naktam-cli
	python3 tests/review_scale.py --size 2048

# Optional independent mathematics repository. The compiler suite needs only Std.
MATHLIB ?= ../naktam-mathlib
MATHLIB_JOBS ?= 2
.PHONY: test-mathlib
test-mathlib:
	cargo build --locked --release -p naktam-cli
	@set -eu; tmp=$$(mktemp -d); trap 'rm -rf "$$tmp"' EXIT; \
	XDG_CACHE_HOME="$$tmp/cache" XDG_STATE_HOME="$$tmp/state" \
	python3 "$(MATHLIB)/tests/check.py" --naktam "$(CURDIR)/target/release/naktam" \
		--batch --cache --jobs "$(MATHLIB_JOBS)"
