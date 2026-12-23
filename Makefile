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
