/**
 * Hosted witness that an instance evaluates the decision table of its own version in every Run over a Temporal server, also
 * once a new version with another table is deployed.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { createEngineHostRuntime, engineProcessLocatorForCanonicalProcess } from "@bpmn-lean/engine-api";
import { servesEverything } from "@bpmn-lean/engine-api/testing";
import { setUpEnginePopulation } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

import { changedTableJourney } from "./decision-journey.ts";
import { cibProfile, rolling } from "./support.ts";

test("an instance keeps its version's table through its Runs while a new version brings another", async () => {
  const taskQueue = `bpmn-lean-engine-api-decisions-${randomUUID()}`;
  const environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-engine-api-decisions",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)),
  });
  try {
    const worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue, scriptTimeoutMs: 1_000, effects: [] });
    const running = worker.run();
    try {
      await setUpEnginePopulation(environment.client, taskQueue);
      const runtime = createEngineHostRuntime({
        address: environment.address, tls: null, namespace: environment.namespace ?? "default", connectTimeoutMs: 10_000,
        served: servesEverything, taskQueue, reportFailure: () => undefined,
      });
      try {
        const suffix = randomUUID();
        assert.deepEqual(await changedTableJourney(rolling(runtime.host), await cibProfile(), suffix), { earlier: [5, 5], later: [7] });
        const locator = engineProcessLocatorForCanonicalProcess(taskQueue, `earlier-${suffix}`);
        const runs = await chainHistories(environment.client, decodeURIComponent(locator.slice("bpmn-process:".length)));
        assert.ok(runs.length >= 2, `${String(runs.length)} Runs`);
      } finally {
        await runtime.close();
      }
    } finally {
      worker.shutdown();
      await running;
    }
  } finally {
    await environment.teardown();
  }
});
