  if (process.env.BEND_DUMP) {
    const out: string[] = [];
    for (const [k, d] of FL.srcs) out.push("src " + k + (d === null ? " -" : " [" + [...d].join(",") + "]"));
    for (const k of FL.bangs) out.push("bang " + k);
    for (const [k, n] of FL.sites) out.push("site " + k + " " + n);
    fs.writeFileSync(process.env.BEND_DUMP, out.join("\n") + "\n");
    if (process.env.BEND_DUMP_STOP) process.exit(0);
  }
