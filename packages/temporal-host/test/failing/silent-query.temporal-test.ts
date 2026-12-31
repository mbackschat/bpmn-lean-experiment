/**
 * How soon the pinned server and Worker answer a Query of an instance that no Worker can replay. A Signal that an instance
 * throws waits for each silent receiver two rounds of the look at least (`population-silent.ts`): seconds where the Query
 * fails at once, a minute where it only runs out of its time.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { instanceId } from "../fixtures/capacity-journey.ts";
import { hasUserTask, servedBy, until } from "../fixtures/live-instance.ts";
import { bundleOfRelease } from "../fixtures/other-release.ts";
import { flows, model, timer, user } from "../fixtures/service-tasks.ts";

const { EngineWorker } = await import(new URL("../../dist/engine-worker.js", import.meta.url).href) as typeof import("../../src/engine-worker.ts");
const { publicationQuery } = await import(new URL("../../dist/protocol.js", import.meta.url).href) as typeof import("../../src/protocol.ts");

let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "silent-query",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

/** A call that nobody answers ends after 30 s (`OTHER_CALL_TIMEOUT`, Core of SDK 1.27.0): a failure within a third of it came by itself. */
const atOnceMs = 10_000;

test("a Query of an instance no Worker can replay fails at once, each time and beside others, and an instance that can be replayed answers among them", { timeout: 170_000 }, async (context) => {
  const queue = `silent-query-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  // Core compares what a Workflow does with its history once a later Task follows, as the Timer's here (`unreplayable-workflows.ts`).
  const program = await model(`<bpmn:intermediateCatchEvent id="Tick">${timer("PT1S")}</bpmn:intermediateCatchEvent>`, user("U"),
    flows(["Start", "Tick"], ["Tick", "U"], ["U", "End"]));
  // The fixture's Workflows cannot replay an instance of such a name.
  const broken = Array.from({ length: 15 }, () => `query-silent-${randomUUID()}`);
  const whole = `query-whole-${randomUUID()}`;
  await servedBy(environment.nativeConnection, queue, [], async () => {
    for (const workflowId of [...broken, whole]) {
      const { outcome } = await processes.start({ workflowId, program, config: { scheduling: Scheduling.Durable, historyEventBudget: null },
        start: { kind: "start", commandId: "start", instanceId, variables: [] } });
      assert.equal(outcome, "committed");
    }
    for (const workflowId of [...broken, whole]) await until("the User Task", () => processes.hostView(workflowId), hasUserTask("U"));
  });

  const other = await EngineWorker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await bundleOfRelease("unreplayable-workflows") });
  const over = other.run();
  /** How the Query of `workflowId` ends, sent once as the look sends it, and after how many milliseconds. */
  const asked = async (workflowId: string): Promise<readonly [failure: string | null, tookMs: number]> => {
    const began = performance.now();
    const failure = await environment.client.workflow.getHandle(workflowId).query(publicationQuery, 0, 1).then(() => null,
      (error: unknown) => `${(error as Error).name}: ${(error as Error).message}`);
    return [failure, Math.round(performance.now() - began)];
  };
  try {
    for (const [what, those] of [["alone", broken.slice(0, 1)], ["alone again", broken.slice(0, 1)], ["fifteen beside a whole one", [...broken, whole]], ["the same again", [...broken, whole]]] as const) {
      const ends = await Promise.all(those.map(asked));
      context.diagnostic(`${what}: ${ends.map(([failure, tookMs]) => `${failure === null ? "answered" : "failed"} ${String(tookMs)} ms`).join(", ")}`);
      context.diagnostic(`${what}: ${(ends[0]![0] ?? "").slice(0, 300)}`);
      for (const [index, [failure, tookMs]] of ends.entries()) {
        assert.equal(failure === null, those[index] === whole, `${what}: ${those[index]!} ${failure ?? "answered"}`);
        assert.ok(tookMs < atOnceMs, `${what}: ${String(tookMs)} ms`);
      }
    }
  } finally {
    other.shutdown();
    await over;
  }
});
