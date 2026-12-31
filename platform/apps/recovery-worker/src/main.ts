#!/usr/bin/env node

import { endWhenHung } from "@bpmn-lean/platform-engine-gateway";

import { createRecoveryWorker } from "./composition.js";
import { readRecoveryWorkerConfig } from "./config.js";
import { reportRecoveryWorkerFailure } from "./runtime.js";

async function main(): Promise<void> {
  const runtime = await createRecoveryWorker(readRecoveryWorkerConfig());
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

void main().catch((error: unknown) => {
  process.exitCode = 1;
  reportRecoveryWorkerFailure(error);
});
