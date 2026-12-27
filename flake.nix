{
  description = "bendbis: Bend implemented in Bend, a port of upstream Bend's bend2 checked against upstream bend";

  # ana's nixpkgs (its flake.lock, 2026-11): the same nixpkgs builds the same
  # Lean v4.34.0, so nix/lean4.nix is a store path delfos and olimpo have.
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/0bb7ec54c8483066ec9d7720e780a5caa71f8612";
  # Upstream Bend, the oracle, at the commit bendbis is gated against
  # (bendlang/bend 0e2f38f7, 2026-11-18). Its own flake packages a release
  # archive (2.0.40 at this commit), whose bendtt.lean is not this commit's,
  # so bendbis takes the sources and runs bend2/main.ts under bun, as the
  # gates' bend-head does.
  inputs.bend-src = {
    url = "github:bendlang/bend/0e2f38f759cc830849e489307f3d256a7d148288";
    flake = false;
  };

  # bend 2.0.39, the release ana pins (ana's flake.lock: bendlang/bend
  # 0ba4e5ec): ana-fit's pin answers --verdict with it, and checks and runs
  # read its base.bend (DESIGN.md, "ana-fit")
  inputs.bend39 = {
    url = "github:bendlang/bend/0ba4e5ec0d3c9e93d653883b9184488468040001";
    inputs.nixpkgs.follows = "nixpkgs";
  };

  outputs =
    { self, nixpkgs, bend-src, bend39 }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
      ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f (import nixpkgs { inherit system; }));
      # Lean v4.34.0, the one release `bend --verdict` accepts (bend2/safe.ts
      # LEAN_VERSION); nixpkgs never shipped it, so it builds from source
      leanFor = pkgs: pkgs.callPackage ./nix/lean4.nix { };
      # BendTT, the kernel `bend --verdict` checks a book with: the pinned
      # commit's bend2/bendtt.lean, built as bend2/safe.ts kernel_bin builds
      # it (lean -c, then leanc -O3 -DNDEBUG), once, in the store. bend takes
      # it from $BENDTT and builds nothing in ~/.bend.
      bendttFor =
        pkgs:
        pkgs.runCommandCC "bendtt" { nativeBuildInputs = [ (leanFor pkgs) ]; } ''
          export HOME=$TMPDIR LEAN_CC=${pkgs.stdenv.cc}/bin/cc
          cp ${bend-src}/bend2/bendtt.lean .
          lean -c bendtt.c bendtt.lean
          leanc -O3 -DNDEBUG bendtt.c -o bendtt
          install -Dm755 bendtt $out/bin/bendtt
        '';
      # upstream bend at the pinned commit, from its sources: clang on PATH
      # (bend -o needs clang 14+), telemetry off (main.ts's daily version
      # check), bun's stack as the gates run it, and $BENDTT unless set
      bendFor =
        pkgs:
        pkgs.writeShellScriptBin "bend" ''
          export BEND_NO_TELEMETRY=1 BUN_JSC_maxPerThreadStackUsage=33554432
          export BENDTT="''${BENDTT:-${bendttFor pkgs}/bin/bendtt}"
          export PATH=${pkgs.clang}/bin:$PATH
          exec ${pkgs.bun}/bin/bun ${bend-src}/bend2/main.ts "$@"
        '';
      # comp.ts's C runtime with its four holes a NUL each (lib/runtime_c.txt
      # is this file; gate/runtime_c.sh checks they agree)
      # bendbis itself: src/Main.bend built by upstream bend at the pin, as
      # `bend FILE -o BIN` builds a binary (upstream's comp.ts emits the C,
      # clang 21 -O3 builds it; the clang step peaks at several GB)
      bendbisFor =
        pkgs:
        pkgs.runCommand "bendbis" { nativeBuildInputs = [ (bendFor pkgs) ]; } ''
          export HOME=$TMPDIR
          cp -r ${./src} src
          cp -r ${./lib} lib
          chmod -R u+w src lib
          mkdir -p $out/bin
          bend src/Main.bend -o $out/bin/bendbis
        '';
      # bend-native: a `bend` for native builds (`bend FILE -o BIN`), bendbis's
      # C lane with the natives on (src/Native.bend: the machine's double for
      # the float libraries bendbis knows), clang -O3 for the binary. Base is
      # the pinned commit's (the C lane's oracle). BENDBIS_NATIVE=show (the
      # default here) says on stderr which libraries matched, so a build can
      # refuse to go on when one it counts on did not (a library whose bytes
      # changed gets no natives: slower, never wrong). Everything that is
      # not a build (--check-only, a run) is bendbis's own lane too; a
      # program's flake keeps upstream bend for those.
      bendNativeFor =
        pkgs:
        pkgs.writeShellScriptBin "bend-native" ''
          export BENDBIS_BASE="''${BENDBIS_BASE:-${bend-src}/bend2/base.bend}"
          export BENDBIS_NATIVE="''${BENDBIS_NATIVE:-show}"
          export PATH=${pkgs.clang}/bin:$PATH
          exec ${bendbisFor pkgs}/bin/bendbis "$@"
        '';
      # bendbis-check, the check lane's binary: the same tree with Io.bend
      # importing ConnOff.bend (no TCP.connect in a run) and Gate2.bend
      # CompOff.bend (no C emission) in Conn.bend's and Comp.bend's places.
      # A check runs and emits nothing, so its answers are bendbis's; and
      # with no channel kept, comp.ts's type facts read every type, so far
      # fewer are counted as shared (Conn.bend, DESIGN.md "ana-fit")
      bendbisCheckFor =
        pkgs:
        pkgs.runCommand "bendbis-check" { nativeBuildInputs = [ (bendFor pkgs) ]; } ''
          export HOME=$TMPDIR
          cp -r ${./src} src
          cp -r ${./lib} lib
          chmod -R u+w src lib
          sed -i 's|^import ./Conn.bend as Cn$|import ./ConnOff.bend as Cn|' src/Io.bend
          sed -i 's|^import ./Comp.bend as Cp$|import ./CompOff.bend as Cp|' src/Gate2.bend
          grep -q '^import ./ConnOff.bend as Cn$' src/Io.bend
          grep -q '^import ./CompOff.bend as Cp$' src/Gate2.bend
          mkdir -p $out/bin
          bend src/Main.bend -o $out/bin/bendbis-check
        '';
      # ana's pin (DESIGN.md, "ana-fit"): a `bend` laid out as bend's own
      # package (bin/bend; libexec/bend/bend2 with 2.0.39's bendtt.lean and
      # base.bend), so ana takes it with `--override-input bend2 THIS`.
      # bendbis answers checks, runs and -o, each with the reference's Base
      # (2.0.39's for checks and runs, 0e2f38f7's for -o, the C lane's
      # oracle); --verdict, which bendbis does not have yet, is 2.0.39's own
      anaPinFor =
        pkgs:
        let
          b39 = bend39.packages.${pkgs.stdenv.hostPlatform.system}.default;
          bb = bendbisFor pkgs;
          bc = bendbisCheckFor pkgs;
          # The lanes (DESIGN.md, "ana-fit", the lanes): each goes to bendbis
          # only once bendbis dominates it on ana (the same answers, faster,
          # no higher memory peak; the user, 12-08). The check lane is
          # bendbis-check's (12-10: faster on all of ana's 264 files, one
          # at a time, median of 3, 16 threads, 0.14-0.88 of 2.0.39's time,
          # every output byte for byte, memory lower on all 264; the user:
          # "switch ana checks once all faster"). The others stay
          # 2.0.39's: verdict (bendbis has none), -o (bendbis's emission
          # about 5 times slower, and its C is 0e2f38f7's), runs (bendbis
          # interprets: hours where 2.0.39 takes seconds). Set a lane to
          # "bb" here when it dominates (the check lane's "bb" is
          # bendbis-check).
          wrap = pkgs.writeShellScript "bend" ''
            export BEND_NO_TELEMETRY=1 PATH=${pkgs.clang}/bin:$PATH
            check=bb verdict=39 emit=39 run=39
            lane=$run
            for a in "$@"; do
              case "$a" in
                --check-only) lane=$check ;;
                --verdict) lane=$verdict ;;
                -o) lane=$emit ;;
              esac
            done
            [ "$lane" = 39 ] && exec ${b39}/bin/bend "$@"
            base=${b39}/libexec/bend/bend2/base.bend
            for a in "$@"; do [ "$a" = -o ] && base=${bend-src}/bend2/base.bend; done
            [ "$lane" = bb ] && [ "$lane" = "$check" ] && for a in "$@"; do
              [ "$a" = --check-only ] && BENDBIS_BASE=$base exec ${bc}/bin/bendbis-check "$@"
            done
            BENDBIS_BASE=$base exec ${bb}/bin/bendbis "$@"
          '';
        in
        pkgs.runCommand "bend-ana-fit" { } ''
          mkdir -p $out/bin $out/libexec/bend/bend2
          cp ${wrap} $out/bin/bend
          ln -s ${b39}/libexec/bend/bend2/bendtt.lean $out/libexec/bend/bend2/bendtt.lean
          ln -s ${b39}/libexec/bend/bend2/base.bend $out/libexec/bend/bend2/base.bend
        '';
      runtimeCFor =
        pkgs:
        pkgs.runCommand "runtime-c" { nativeBuildInputs = [ pkgs.bun ]; } ''
          export HOME=$TMPDIR
          mkdir src
          cp -r ${bend-src}/bend2 src/bend2
          chmod -R u+w src
          printf '\nexport const RUNTIME_C_HOLES = runtime_c("\\0", "\\0", "\\0", "\\0");\n' >> src/bend2/comp.ts
          cp ${./nix/runtime_c.ts} src/runtime_c.ts
          BEND_NO_TELEMETRY=1 bun src/runtime_c.ts $out
        '';
    in
    {
      packages = forAllSystems (pkgs: {
        runtime-c = runtimeCFor pkgs;
        bend = bendFor pkgs;
        lean4 = leanFor pkgs;
        bendtt = bendttFor pkgs;
        bendbis = bendbisFor pkgs;
        bend-native = bendNativeFor pkgs;
        bendbis-check = bendbisCheckFor pkgs;
        ana-pin = anaPinFor pkgs;
        # the ana-fit branch: the pin is the default, so ana takes it with
        # `nix ... --override-input bend2 PATH-OF-THIS-TREE`
        default = anaPinFor pkgs;
      });

      # `nix develop`: bend (upstream, the pinned commit) with $BENDTT, so
      # `bend FILE --verdict` works, and Lean v4.34.0 itself (lean, lake,
      # leanc). Nothing goes in ~/.elan or ~/.bend/bendtt.
      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          packages = [
            (bendFor pkgs)
            (leanFor pkgs)
          ];
          BENDTT = "${bendttFor pkgs}/bin/bendtt";
        };
      });
    };
}
