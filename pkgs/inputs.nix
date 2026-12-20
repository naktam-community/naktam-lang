# Bootstrap providers only. No setup hooks, source fetchers or build phases.
pkgs:
{
  bash = pkgs.bashNonInteractive;
  compiler = pkgs.stdenv.cc;
  linker = pkgs.stdenv.cc.bintools;
  libc = pkgs.stdenv.cc.libc;
  filesystem = pkgs.coreutils;
  archive = pkgs.gnutar;
  inherit (pkgs) xz gzip diffutils gawk;
  checkGrep = pkgs.gnugrep;
}
