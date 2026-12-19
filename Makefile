.PHONY: all test
all:
	cargo build --locked --workspace
test: all
	cargo test --locked --workspace
	bash tests/integration.sh
