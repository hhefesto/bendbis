{
  description = "Bend, from its laws: bendbis";

  # The nixpkgs bendbis master builds with: the same Lean v4.34.0, so
  # nix/lean4.nix is a store path this machine has.
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/0bb7ec54c8483066ec9d7720e780a5caa71f8612";
  # Upstream Bend, pinned (bendlang/bend 0e2f38f7, 2026-11-18, 2.0.40): the
  # laws are checked with this one, and the judge compares against it. Its
  # sources run under bun, with the kernel `--verdict` needs built from
  # this commit's bend2/bendtt.lean.
  inputs.bend-src = {
    url = "github:bendlang/bend/0e2f38f759cc830849e489307f3d256a7d148288";
    flake = false;
  };

  outputs =
    {
      self,
      nixpkgs,
      bend-src,
    }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
      ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f (import nixpkgs { inherit system; }));
      # Lean v4.34.0, the one release `bend --verdict` accepts
      leanFor = pkgs: pkgs.callPackage ./nix/lean4.nix { };
      # BendTT, the kernel `bend --verdict` rechecks a book with
      bendttFor =
        pkgs:
        pkgs.runCommandCC "bendtt" { nativeBuildInputs = [ (leanFor pkgs) ]; } ''
          export HOME=$TMPDIR LEAN_CC=${pkgs.stdenv.cc}/bin/cc
          cp ${bend-src}/bend2/bendtt.lean .
          lean -c bendtt.c bendtt.lean
          leanc -O3 -DNDEBUG bendtt.c -o bendtt
          install -Dm755 bendtt $out/bin/bendtt
        '';
      # upstream bend at the pinned commit: clang on PATH (bend -o needs
      # it), telemetry off, and $BENDTT unless set
      bendFor =
        pkgs:
        pkgs.writeShellScriptBin "bend" ''
          export BEND_NO_TELEMETRY=1 BUN_JSC_maxPerThreadStackUsage=33554432
          export BENDTT="''${BENDTT:-${bendttFor pkgs}/bin/bendtt}"
          export PATH=${pkgs.clang}/bin:$PATH
          exec ${pkgs.bun}/bin/bun ${bend-src}/bend2/main.ts "$@"
        '';
    in
    {
      packages = forAllSystems (pkgs: {
        bend = bendFor pkgs;
        bendtt = bendttFor pkgs;
        default = bendFor pkgs;
      });

      # `nix develop`: bend with its kernel, and clang for what bendbis
      # builds
      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          packages = [
            (bendFor pkgs)
            pkgs.clang
          ];
          BENDTT = "${bendttFor pkgs}/bin/bendtt";
        };
      });
    };
}
