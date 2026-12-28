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
  withDeadline,
} from "./host-worker.ts";
import type { EffectRegistration } from "./host-worker.ts";

const operationDeadlineMs = 10_000;
const environmentStartupDeadlineMs = 40_000;
const temporalCacheDirectory = fileURLToPath(
  new URL("../../../.cache/temporal-cli/", import.meta.url),
);

export async function runShowcaseHost(effects: readonly EffectRegistration[]): Promise<void> {
  const configured = readPlatformServerConfig({ ...process.env, ...showcaseEngineDeploymentEnvironment() });
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-m3-human-work-"));
  const identity = `bpmn-m3-human-work-${process.pid}`;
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
      "M3 Human Work browser Temporal environment startup",
    );
    worker = await withDeadline(
      ShowcaseWorker.start(environment, {
        taskQueue: configured.temporalTaskQueue,
        identity: `${identity}-worker`,
        effects,
      }),
      operationDeadlineMs,
      "M3 Human Work browser Worker startup",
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
      "M3 Human Work platform listen",
    );
    process.stdout.write(`M3 Human Work showcase ready at ${origin}\n`);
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
  if (firstFailure !== undefined) throw firstFailure;
}
