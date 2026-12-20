.PHONY: all test
all:
	cargo build --locked --workspace
test: all
	cargo test --locked --workspace
	bash tests/integration.sh
	bash tests/objects.sh

# Optional verification tools; neither the compiler nor make test needs Lean.
.PHONY: formal crosscheck verify
formal:
	cd formal && lake build
	cd formal && lake env lean -DwarningAsError=true Audit.lean
	cd formal && lake env lean -DwarningAsError=true ../tests/formal/Regression.lean

crosscheck: formal
	@set -eu; cases=$$(mktemp); trap 'rm -f "$$cases"' EXIT; \
	NAKTAM_FORMAL_CASES="$$cases" cargo test --locked -p naktam-verify --lib \
		kernel::crosscheck::emit_formal_cases -- --ignored --exact; \
	cd formal && lake env lean -DwarningAsError=true --run ../tests/formal/Crosscheck.lean "$$cases"

verify: test crosscheck
	cargo fmt --all -- --check
