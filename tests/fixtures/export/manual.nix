{
  outputs = { self }:
    let
      lib = (import ./naktam.generated.nix {}).lib;
      call = a: (import ./manual.nix { inherit a; b = throw "not requested"; }).headers;
    in {
      correct = (call lib).outPath == lib.dev.outPath;
      invalid = (call (lib // { outPath = "/nix/store/forged"; })).outPath;
    };
}
