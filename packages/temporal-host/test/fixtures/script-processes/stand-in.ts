/** Stands in for `script-process.ts`: it does what the source of its Script says, and `tell` says what it was given. */
import { getHeapStatistics } from "node:v8";

process.on("disconnect", () => { process.exit(); });
process.on("message", ({ request }: { readonly request: { readonly script: { readonly source: string } } }) => {
  switch (request.script.source) {
    case "killed": process.kill(process.pid, "SIGKILL"); break;
    case "exits": process.exit(3); break;
    case "silent": break;
    case "lingers": process.send?.({ result: { kind: "success", outputs: [{ name: "pid", value: { kind: "integer", value: process.pid } }] } }, () => { for (;;); }); break;
    default: process.send?.({ result: { kind: "success", outputs: [{ name: "told", value: { kind: "string", value: JSON.stringify({
      pid: process.pid, heapLimit: getHeapStatistics().heap_size_limit, flags: process.execArgv, given: process.argv.slice(2), env: process.env,
    }) } }] } });
  }
});
process.send?.({ ready: true });
