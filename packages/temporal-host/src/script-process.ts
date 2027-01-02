/**
 * The process a Worker evaluates Scripts in (`script-processes.ts`), one after the other: whatever a Script does to it
 * reaches no Workflow and no other instance's Script.
 */
import { beginHelper, tellOwner } from "./helper-entry.js";
import { evaluateScript } from "./script-handler.js";
import type { ScriptRequest } from "./host-machine.js";
import type { ScriptResult } from "./port.js";

export interface ScriptOrder {
  readonly request: ScriptRequest;
  readonly timeoutMs: number;
}

/** `ready` once, before the first order; then one answer to each. `fault` is an evaluation that was not possible at all. */
export type ScriptReply =
  | { readonly ready: true }
  | { readonly result: ScriptResult }
  | { readonly fault: { readonly name: string; readonly message: string } };

beginHelper();
// As in GraalJS, whose `js.unhandled-rejections` is `none` by default: the completion value counts.
process.on("unhandledRejection", () => undefined);

const send = (reply: ScriptReply): void => { tellOwner(reply); };

process.on("message", ({ request, timeoutMs }: ScriptOrder) => {
  try {
    send({ result: evaluateScript(request, { timeoutMs }) });
  } catch (error) {
    const { name, message } = error instanceof Error ? error : new Error(String(error));
    send({ fault: { name, message } });
  }
});
send({ ready: true });
