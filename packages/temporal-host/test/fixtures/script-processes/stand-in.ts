/** Stands in for `script-process.ts`: it does what the source of its Script says, and `tell` says what it was given. */
import { appendFileSync, readFileSync } from "node:fs";
import { getHeapStatistics } from "node:v8";

import { failOtherwise, failV8Check, fillHeap, words } from "../v8-check-failure.ts";

process.on("disconnect", () => { process.exit(); });
process.on("message", ({ request }: { readonly request: { readonly script: { readonly source: string } } }) => {
  const { source } = request.script;
  const [, times, log, then] = /^after (\d) processes noted in (\S+) failed: (.+)$/u.exec(source) ?? [];
  if (log !== undefined) {
    appendFileSync(log, "x");
    if (readFileSync(log, "utf8").length <= Number(times)) return failV8Check();
  }
  switch (then ?? source) {
    case "killed": process.kill(process.pid, "SIGKILL"); break;
    case "exits": process.exit(3); break;
    case "fails a V8 check": failV8Check(); break;
    case "fails a V8 check, its heap full": failV8Check({ memory: true }); break;
    case "fills its heap and stays": fillHeap({ stays: "silent" }); break;
    case "fails a V8 check and stays": failV8Check({ stays: "silent" }); break;
    case "fails otherwise and stays": failOtherwise({ stays: "silent" }); break;
    case "throws V8's words": setImmediate(() => { throw new Error(words); }); break;
    case "silent": break;
    case "lingers": process.send?.({ result: { kind: "success", outputs: [{ name: "pid", value: { kind: "integer", value: process.pid } }] } }, () => { for (;;); }); break;
    default: process.send?.({ result: { kind: "success", outputs: [{ name: "told", value: { kind: "string", value: JSON.stringify({
      pid: process.pid, heapLimit: getHeapStatistics().heap_size_limit, flags: process.execArgv, given: process.argv.slice(2), env: process.env,
    }) } }] } });
  }
});
process.send?.({ ready: true });
