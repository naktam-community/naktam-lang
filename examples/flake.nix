{
  inputs.nixpkgs.url = "nixpkgs";

  outputs = { self, nixpkgs }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      inputs = { inherit (pkgs) bash hello; };
    in {
      packages.${system} = builtins.naktam {
        src = ./main.nk;
        inherit inputs;
      } // builtins.naktam {
        src = ./modular.nk;
        modules.Build = ./Build.nk;
        inherit inputs;
      };
    };
}
