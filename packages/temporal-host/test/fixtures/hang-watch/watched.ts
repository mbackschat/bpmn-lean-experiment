/** A process that is watched as an engine's Worker is, does what its argument names once it is told to go on, and ends by itself. */
const { endWhenHung } = await import(new URL("../../../dist/hang-watch.js", import.meta.url).href) as typeof import("../../../src/hang-watch.ts");
const { HelperProcess } = await import(new URL("../../../dist/helper-process.js", import.meta.url).href) as typeof import("../../../src/helper-process.ts");

const [does, tickMs, ticks] = [process.argv[2], Number(process.argv[3]), Number(process.argv[4])];
/** Holds the thread. A limit of its own ends it where nothing else does. */
const stand = (ms: number): void => { for (const end = performance.now() + ms; performance.now() < end;); };

const helper = does === "hangsWithHelper" ? new HelperProcess(new URL("../../../dist/script-process.js", import.meta.url), 64) : null;
if (helper !== null) await new Promise((resolve) => helper.child.once("message", resolve));
const other = process.argv[5];
endWhenHung({ name: "A watched Worker", repeated: "Somebody repeats what it had taken." }, { tickMs, ticks }, ...other === undefined ? [] : [new URL(other)]);
setTimeout(() => process.exit(0), 20_000);
process.on("message", (forMs: number) => {
  if (does === "busy") {
    // A hundred pieces of work one after another, together far longer than the limit, each of which lets the loop turn once.
    let left = 100;
    const piece = (): void => {
      stand(tickMs / 2);
      left -= 1;
      if (left > 0) setImmediate(piece);
      else process.send!("done");
    };
    return piece();
  }
  // As a log driver that stands makes it: nobody takes what this process writes, and each write waits for that.
  if (does === "unheard") for (;;) process.stderr.write("x".repeat(65_536));
  if (does !== "idle") stand(forMs);
  process.send!("done");
});
process.send!({ helper: helper?.child.pid ?? null });
