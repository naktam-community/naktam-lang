.PHONY: all plugin test
all: plugin
plugin:
	pkg-config --exact-version=2.35.6 nix-expr
	cargo build --locked --workspace
	$(CXX) -fPIC -shared crates/plugin/shim.cc -o target/debug/naktam.so $$(pkg-config --cflags --libs nix-expr) -Ltarget/debug -lnaktam_plugin -Wl,-rpath,'$$ORIGIN'
test: plugin
	cargo test --locked --workspace
	bash tests/integration.sh
