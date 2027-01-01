{
  description = "Naktam compiler, verifier and language server";
  inputs.nixpkgs.url = "nixpkgs";
  outputs = { self, nixpkgs, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
    in {
      devShells.${system} = {
        formal = pkgs.mkShell {
          NK_STATIC = "${pkgs.glibc.static}/lib";
          inputsFrom = [ self.devShells.${system}.default ];
          packages = [ pkgs.lean4 ];
        };
        default = pkgs.mkShell {
          NK_STATIC = "${pkgs.glibc.static}/lib";
          packages = with pkgs; [ cargo rustc rustfmt nix gitMinimal gettext ninja ];
        };
        rpc = pkgs.mkShell {
          NAKTAM_TEST_BASH = "${pkgs.bash}";
          NK_STATIC = "${pkgs.glibc.static}/lib";
          packages = with pkgs; [ cargo rustc rustfmt nixVersions.nix_2_36.out ];
        };
        # Supply the real input derivation for the CLI walkthrough.
        demo = pkgs.mkShellNoCC {
          packages = [ self.packages.${system}.default ];
          helloDrv = builtins.unsafeDiscardOutputDependency pkgs.hello.drvPath;
        };
      };
      packages.${system}.default = pkgs.rustPlatform.buildRustPackage {
        pname = "naktam";
        version = "0.1.0";
        meta = {
          description = "Compiler and language server for the Naktam build language";
          mainProgram = "naktam";
          platforms = [ system ];
        };
        src = pkgs.lib.fileset.toSource {
          root = ./.;
          fileset = pkgs.lib.fileset.unions [ ./Cargo.toml ./Cargo.lock ./crates ./Std ./examples ./tests ./pkgs ];
        };
        cargoLock.lockFile = ./Cargo.lock;
        cargoBuildFlags = [ "-p" "naktam-cli" "-p" "naktam-lsp" ];
        NK_STATIC = "${pkgs.glibc.static}/lib";
        nativeBuildInputs = [ pkgs.makeBinaryWrapper ];
        nativeCheckInputs = [ pkgs.gitMinimal ];
        postInstall = ''
          wrapProgram "$out/bin/naktam" --prefix PATH : ${pkgs.lib.makeBinPath [ pkgs.nix pkgs.gitMinimal ]}
        '';
      };
    };
}
