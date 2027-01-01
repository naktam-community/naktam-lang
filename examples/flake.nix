{
  inputs.nixpkgs.url = "nixpkgs";

  outputs = { nixpkgs, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      inputs = { inherit (pkgs) bash hello; };
    in {
      packages.${system} = import ./compat/main.nix inputs // import ./compat/modular.nix inputs;
    };
}
