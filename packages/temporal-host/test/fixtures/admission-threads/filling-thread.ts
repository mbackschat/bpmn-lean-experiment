import { parentPort } from "node:worker_threads";

/** Fills its heap until Node ends the thread. */
parentPort?.on("message", () => {
  const kept: object[] = [];
  for (;;) kept.push({ kept: kept.length });
});
