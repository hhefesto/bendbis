// bendbis: lib/runtime_c.txt, comp.ts's C runtime as upstream's
// compile_book reads it: runtime_c("\0", "\0", "\0", "\0"), its four holes
// (tables, spins, segments, effect sources) a NUL each, before c_ids
// resolves its CID(k)/FID(k) names. Run by the flake's runtime-c package
// on a copy of the pinned bend2 sources, with a line exporting the text
// appended to comp.ts (nothing else of comp.ts runs).
import * as fs from "node:fs";
import { RUNTIME_C_HOLES } from "./bend2/comp.ts";

fs.writeFileSync(process.argv[2], RUNTIME_C_HOLES);
