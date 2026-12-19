{
  description = "Naktam compiler, Rust verifier and Nix 2.35.6 evaluator plugin";
  inputs.nixpkgs.url = "nixpkgs";
  outputs = { nixpkgs, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      nix = pkgs.nixVersions.nix_2_35;
      tools = [ pkgs.pkg-config nix nix.dev ];
    in assert nix.version == "2.35.6"; {
      devShells.${system}.default = pkgs.mkShell {
        packages = tools ++ (with pkgs; [ cargo rustc rustfmt python3 ]);
      };
      packages.${system}.default = pkgs.rustPlatform.buildRustPackage {
        pname = "naktam";
        version = "0.1.0";
        src = pkgs.lib.fileset.toSource {
          root = ./.;
          fileset = pkgs.lib.fileset.unions [ ./Cargo.toml ./Cargo.lock ./crates ./Std ./examples ./tests ];
        };
        cargoLock.lockFile = ./Cargo.lock;
        nativeBuildInputs = [ pkgs.pkg-config pkgs.makeWrapper ];
        buildInputs = [ nix nix.dev ];
        postInstall = ''
          mkdir -p "$out/lib"
          cp target/${pkgs.stdenv.hostPlatform.rust.rustcTarget}/release/libnaktam_plugin.so "$out/lib/"
          $CXX -fPIC -shared crates/plugin/shim.cc -o "$out/lib/naktam.so" \
            $(pkg-config --cflags --libs nix-expr) -L"$out/lib" -lnaktam_plugin
          wrapProgram "$out/bin/naktam" --prefix PATH : ${pkgs.lib.makeBinPath [ nix ]}
        '';
      };
    };
}
