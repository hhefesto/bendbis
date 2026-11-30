  if (process.env.BEND_DUMP) {
    const out: string[] = [];
    for (const [k, d] of FL.srcs) out.push("src " + k + (d === null ? " -" : " [" + [...d].join(",") + "]"));
    for (const k of FL.bangs) out.push("bang " + k);
    for (const [k, n] of FL.sites) out.push("site " + k + " " + n);
    fs.writeFileSync(process.env.BEND_DUMP, out.join("\n") + "\n");
    if (process.env.BEND_DUMP2) {
      const ks = (l: Lay) => l.ks.map((k) => k === "w32" ? "w" : k === "w64" ? "W" : "b").join("");
      const ls = (l: Lay): string => ks(l) + (l.arms ? "{" + Object.entries(l.arms).map(([k, xs]) =>
        k + ":" + xs.map(ls).join("|")).join(";") + "}" : "");
      const o2: string[] = [];
      for (const k of [...FL.srcs.keys()]) {
        const tld = tld_of(k);
        if (tld?.$ === "ADT") for (const c of tld.c) o2.push("node " + c.k + " " + ls(lay_node(c.k)));
      }
      for (const [k] of done_defs()) {
        const f = fun_of(k);
        o2.push("fun " + k + " " + f.n + " " + f.lays.map(ls).join("|") + " -> " + ls(f.ret));
      }
      fs.writeFileSync(process.env.BEND_DUMP2, o2.join("\n") + "\n");
    }
    if (process.env.BEND_DUMP_STOP) process.exit(0);
  }
