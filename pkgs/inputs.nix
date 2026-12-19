# Bootstrap only. No source fetchers, patches, hooks or package recipes.
pkgs: {
  inherit (pkgs) stdenv cmake;
  bash = pkgs.bashNonInteractive;
}
