import { endWhenHung } from "@bpmn-lean/platform-engine-gateway";
import { writeStartLine } from "@bpmn-lean/platform-failure-log";

import { createRecoveryWorker } from "./composition.js";
import { readRecoveryWorkerConfig } from "./config.js";
import { reportRecoveryWorkerFailure } from "./runtime.js";

async function run(): Promise<void> {
  const config = readRecoveryWorkerConfig();
  writeStartLine("recoveryWorker", process.env);
  const runtime = await createRecoveryWorker(config);
  // At the shipped 30 s its leases have run out by the time it ends, so whoever comes next takes their items at once.
  endWhenHung({ name: "Recovery Worker", repeated: "What it had taken is taken again." });
  let shutdown: Promise<void> | null = null;
  const stop = (): void => {
    shutdown ??= runtime.close();
    void shutdown.catch(() => undefined);
  };
  process.once("SIGINT", stop);
  process.once("SIGTERM", stop);
  try {
    await runtime.run();
  } finally {
    process.off("SIGINT", stop);
    process.off("SIGTERM", stop);
    shutdown ??= runtime.close();
    await shutdown;
  }
}

/** Runs one recovery Worker until a termination signal, and reports what ends it otherwise. */
export async function runRecoveryWorkerProgram(): Promise<void> {
  try {
    await run();
  } catch (error: unknown) {
    process.exitCode = 1;
    reportRecoveryWorkerFailure(error);
  }
}
