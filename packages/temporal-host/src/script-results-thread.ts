/** Evaluates the Scripts of `script-results.ts` in a thread, whose rejections that nobody handles are no error of the process around it. */
import { parentPort, type MessagePort } from "node:worker_threads";

import { evaluateScript, type ScriptOptions } from "./script-handler.js";
import type { ScriptRequest } from "./host-machine.js";

export interface RecordedOrder {
  readonly request: ScriptRequest;
  readonly options: ScriptOptions;
  readonly answer: MessagePort;
  /** Counts up once the answer is sent. */
  readonly sent: Int32Array<SharedArrayBuffer>;
}

process.on("unhandledRejection", () => undefined);
parentPort?.on("message", ({ request, options, answer, sent }: RecordedOrder) => {
  try {
    answer.postMessage({ result: evaluateScript(request, options) });
  } catch (fault) {
    answer.postMessage({ fault });
  }
  Atomics.store(sent, 0, 1);
  Atomics.notify(sent, 0);
});
