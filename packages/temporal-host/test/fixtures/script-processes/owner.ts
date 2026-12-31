/** A process that owns a Script process as a Worker does, with a Script that never ends by itself. It says when that one runs. */
import type { ScriptRequest } from "../../../src/host-machine.ts";

const { ScriptProcesses } = await import(new URL("../../../dist/script-processes.js", import.meta.url).href) as typeof import("../../../src/script-processes.ts");

const never = new AbortController().signal;
const processes = new ScriptProcesses();
const run = (source: string, timeoutMs: number) => processes.evaluate({ key: "k", occurrence: { processInstanceId: "I", elementId: "S", activation: 1 }, context: [],
  script: { format: "javascript", source, resultVariable: null, resultBounds: { textBytes: 1, canonicalBytes: 1 } } } as ScriptRequest,
{ timeoutMs, beginWithinMs: 30_000, overrunMs: 30_000, signal: never, waitSignal: never });
await run("1", 1_000);
const endless = run("for (;;);", Number(process.argv[2]));
console.log("running");
await endless;
