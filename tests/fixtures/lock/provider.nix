{
  outputs = { self }:
    let
      system = "x86_64-linux";
      pkg = name: derivation { inherit name system; builder = "/unused"; };
    in {
      packages.${system} = {
        editor = pkg "first";
        plugins.rust-extra = throw "discovery forced a package";
      };
      legacyPackages.${system} = {
        editor = pkg "second";
        plugins.some-name = pkg "nested";
      };
      editor = pkg "root";
      plugins.some-name = pkg "shadowed";
      plugins.root-only = throw "discovery forced a root member";
      plugins."not a member" = false;
      outPath = pkg "root-only";
      unused = throw "must not evaluate unrelated packages";
    };
}
