/**
 * The process a Worker evaluates Scripts in (`script-processes.ts`), one after the other: whatever a Script does to it
 * reaches no Workflow and no other instance's Script.
 */
import { writeFileSync } from "node:fs";

import { evaluateScript } from "./script-handler.js";
import type { ScriptRequest } from "./host-machine.js";
import type { EffectResult } from "./port.js";

export interface ScriptOrder {
  readonly request: ScriptRequest;
  readonly timeoutMs: number;
}

/** `ready` once, before the first order; then one answer to each. `fault` is an evaluation that was not possible at all. */
export type ScriptReply =
  | { readonly ready: true }
  | { readonly result: EffectResult }
  | { readonly fault: { readonly name: string; readonly message: string } };

// Where the machine runs short of memory, Linux is to end this process before the Worker: typed arrays count toward no heap limit.
if (process.platform === "linux") {
  try {
    writeFileSync("/proc/self/oom_score_adj", "1000");
  } catch {
    // A container may keep this file from its processes, and Scripts are to run there as well.
  }
}

// As in GraalJS, whose `js.unhandled-rejections` is `none` by default: the completion value counts.
process.on("unhandledRejection", () => undefined);
// Sent to the whole group of a Worker that is told to stop, which gives the Script under way its time.
for (const signal of ["SIGINT", "SIGTERM"] as const) process.on(signal, () => undefined);
// The Worker let this process go or is gone itself. A busy process hears it once its Script has ended, at its limit at the latest.
process.on("disconnect", () => { process.exit(); });

const send = (reply: ScriptReply): void => { process.send?.(reply, undefined, undefined, (error) => { if (error !== null) process.exit(); }); };

process.on("message", ({ request, timeoutMs }: ScriptOrder) => {
  try {
    send({ result: evaluateScript(request, { timeoutMs }) });
  } catch (error) {
    const { name, message } = error instanceof Error ? error : new Error(String(error));
    send({ fault: { name, message } });
  }
});
send({ ready: true });
