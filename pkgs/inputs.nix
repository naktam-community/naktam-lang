# Bootstrap providers only. No setup hooks, source fetchers or build phases.
pkgs:
let
  # Naktam pins the out output. Expose the split xz bin output with a
  # symlink, without mkDerivation, a shell or a setup hook.
  decoder = pkg: builtins.derivation {
    name = "${pkg.pname}-decoder";
    system = "x86_64-linux";
    builder = "${pkgs.coreutils}/bin/ln";
    args = [ "-s" "${pkg.bin}" (builtins.placeholder "out") ];
  };
in {
  bash = pkgs.bashNonInteractive;
  compiler = pkgs.stdenv.cc;
  linker = pkgs.stdenv.cc.bintools;
  libc = pkgs.stdenv.cc.libc;
  filesystem = pkgs.coreutils;
  archive = pkgs.gnutar;
  xz = decoder pkgs.xz;
  inherit (pkgs) gzip diffutils gawk;
  checkGrep = pkgs.gnugrep;
}
