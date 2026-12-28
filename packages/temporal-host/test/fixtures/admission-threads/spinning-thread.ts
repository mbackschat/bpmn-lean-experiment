import { parentPort } from "node:worker_threads";

/** Never ends the admission of a program with `spin`, and admits every other one at once. */
parentPort?.on("message", (program: string) => {
  if ((JSON.parse(program) as { readonly spin?: number }).spin !== undefined) for (;;);
  parentPort?.postMessage({ refusals: [], skipped: [] });
});
