#!/usr/bin/env node

import { rmSync } from "node:fs";

// A container that is started again keeps its files, and the health file of the program that ended would say that this one's start
// has succeeded. Loading the rest takes longer than a health check may wait, so the file goes before anything else is imported.
const healthFile = process.env["PLATFORM_RECOVERY_WORKER_HEALTH_FILE"];
if (healthFile !== undefined) {
  try {
    rmSync(healthFile, { force: true });
  } catch {
    // The start tries it again and tells why it cannot.
  }
}

const { runRecoveryWorkerProgram } = await import("./program.js");
await runRecoveryWorkerProgram();
