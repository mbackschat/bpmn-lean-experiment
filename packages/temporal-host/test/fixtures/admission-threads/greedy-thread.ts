import { parentPort, resourceLimits } from "node:worker_threads";

/**
 * Ends as Node ends a thread at its heap limit, if its owner gave it one of 32 MB. It does not fill a heap, because
 * `--max-old-space-size`, which the project's test wrapper sets, overrides every thread's limit in the process;
 * `filled-heap.ts` does so in a process without it.
 */
parentPort?.on("message", () => {
  if (resourceLimits.maxOldGenerationSizeMb !== 32) throw new Error("the thread has no heap limit");
  throw Object.assign(new Error("Worker terminated due to reaching memory limit: JS heap out of memory"), { code: "ERR_WORKER_OUT_OF_MEMORY" });
});
