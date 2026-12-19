{
  inputs.nixpkgs.url = "nixpkgs";

  outputs = { nixpkgs, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      inputs = { inherit (pkgs) bash hello; };
    in {
      packages.${system} = import ./main.nix inputs // import ./modular.nix inputs;
    };
}
