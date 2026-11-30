  if (process.env.BEND_DUMP3) {
    fs.writeFileSync(process.env.BEND_DUMP3, [...src, "def main() -> IO(Unit):\n  "
      + (whole ? `IO.write(${top})` : top)].join("\n\n"));
  }
