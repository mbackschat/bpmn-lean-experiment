import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import {
  createPlatformServer,
  readPlatformServerConfig,
} from "@bpmn-lean/platform-server";

import { showcaseEngineDeploymentEnvironment } from "../../engine-deployment.ts";
import {
  ShowcaseWorker,
  createCachedLocalEnvironment,
  environmentNamespace,
  noEffects,
  withDeadline,
} from "./host-worker.ts";

const operationDeadlineMs = 10_000;
const environmentStartupDeadlineMs = 40_000;
const temporalCacheDirectory = fileURLToPath(
  new URL("../../../.cache/temporal-cli/", import.meta.url),
);

async function runShowcaseHost(): Promise<void> {
  const configured = readPlatformServerConfig({ ...process.env, ...showcaseEngineDeploymentEnvironment() });
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-m2-process-search-"));
  const identity = `bpmn-m2-process-search-${process.pid}`;
  let environment: Awaited<ReturnType<typeof createCachedLocalEnvironment>> | undefined;
  let worker: ShowcaseWorker | undefined;
  let platform: Awaited<ReturnType<typeof createPlatformServer>> | undefined;
  try {
    environment = await withDeadline(
      createCachedLocalEnvironment({
        identity: `${identity}-server`,
        downloadDirectory: temporalCacheDirectory,
      }),
      environmentStartupDeadlineMs,
      "M2 Process-instance search browser Temporal environment startup",
    );
    worker = await withDeadline(
      ShowcaseWorker.start(environment, {
        taskQueue: configured.temporalTaskQueue,
        identity: `${identity}-worker`,
        effects: noEffects,
      }),
      operationDeadlineMs,
      "M2 Process-instance search browser Worker startup",
    );
    platform = await createPlatformServer({
      ...configured,
      dataDirectory,
      temporalAddress: environment.address,
      temporalTls: null,
      temporalNamespace: environmentNamespace(environment),
    });
    const origin = await withDeadline(
      platform.listen(),
      operationDeadlineMs,
      "M2 Process-instance search platform listen",
    );
    process.stdout.write(`M2 Process-instance search showcase ready at ${origin}\n`);
    await terminationSignal();
  } finally {
    try {
      await closeShowcase(platform, worker, environment);
    } finally {
      await rm(dataDirectory, { recursive: true, force: true });
    }
  }
}

function terminationSignal(): Promise<void> {
  return new Promise((resolve) => {
    process.once("SIGINT", () => resolve());
    process.once("SIGTERM", () => resolve());
  });
}

async function closeShowcase(
  platform: Awaited<ReturnType<typeof createPlatformServer>> | undefined,
  worker: ShowcaseWorker | undefined,
  environment: Awaited<ReturnType<typeof createCachedLocalEnvironment>> | undefined,
): Promise<void> {
  let firstFailure: unknown;
  for (const close of [
    platform === undefined ? undefined : () => platform.close(),
    worker === undefined ? undefined : () => worker.shutdown(),
    environment === undefined ? undefined : () => environment.teardown(),
  ]) {
    try {
      await close?.();
    } catch (error: unknown) {
      firstFailure ??= error;
    }
  }
  if (firstFailure !== undefined) {
    throw firstFailure;
  }
}

await runShowcaseHost().catch((error: unknown) => {
  console.error(error);
  process.exitCode = 1;
});
