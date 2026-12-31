/**
 * A process that owns a Script process as a Worker does. With a time limit it has a Script that never ends by itself, and says when
 * that one runs. Without one it tells the number of an idle process that hears nothing any more, and ends.
 */
import type { ScriptRequest } from "../../../src/host-machine.ts";

const { ScriptProcesses } = await import(new URL("../../../dist/script-processes.js", import.meta.url).href) as typeof import("../../../src/script-processes.ts");

const never = new AbortController().signal;
const limit = process.argv[2];
const processes = limit === undefined ? new ScriptProcesses(undefined, new URL("./stand-in.ts", import.meta.url)) : new ScriptProcesses();
const run = (source: string, timeoutMs: number) => processes.evaluate({ key: "k", occurrence: { processInstanceId: "I", elementId: "S", activation: 1 }, context: [],
  script: { format: "javascript", source, resultVariable: null, resultBounds: { textBytes: 1, canonicalBytes: 1 } } } as ScriptRequest,
{ timeoutMs, beginWithinMs: 30_000, overrunMs: 30_000, signal: never, waitSignal: never });
if (limit === undefined) {
  console.log(JSON.stringify(await run("lingers", 1_000)));
} else {
  await run("1", 1_000);
  const endless = run("for (;;);", Number(limit));
  console.log("running");
  await endless;
}
