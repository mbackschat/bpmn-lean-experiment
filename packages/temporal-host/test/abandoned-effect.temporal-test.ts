/**
 * Hosted witness of an effect handler that never returns, run in hosted CI only: a real Worker cancels the attempt once
 * its time is over, 5 s after its start-to-close time (`EffectHandler`), and what the attempt held serves the next effect.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { ProcessClient, Scheduling, type HostConfig } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { EffectResultKind, createHostActivities, loadWorkflowBundle, type EffectResult } from "@bpmn-lean/temporal-host/worker";
import { Worker } from "@temporalio/worker";

import { flows, model, service, user } from "./fixtures/service-tasks.ts";

const taskQueue = "bpmn-lean-abandoned-effect-test";
const deadlineMs = 20_000;
const config: HostConfig = { scheduling: Scheduling.Durable, effectStartToCloseMs: 1_000, historyEventBudget: null };

async function until(label: string, holds: () => Promise<boolean>): Promise<void> {
  for (const stop = Date.now() + deadlineMs; !await holds();) {
    if (Date.now() > stop) throw new Error(`${label} not reached within ${String(deadlineMs)} ms`);
    await new Promise((resolve) => setTimeout(resolve, 50));
  }
}

test("abandoned effect: the one Activity slot of a handler that never returns serves another instance's effect once the attempt's time is over", async () => {
  const environment = await createCachedLocalEnvironment({
    identity: taskQueue, downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)),
  });
  const answer: EffectResult = { kind: EffectResultKind.Success, outputs: [] };
  let release!: () => void;
  const released = new Promise<EffectResult>((resolve) => { release = () => { resolve(answer); }; });
  const calls: string[] = [];
  try {
    const worker = await Worker.create({
      connection: environment.nativeConnection, taskQueue, workflowBundle: await loadWorkflowBundle(), maxConcurrentActivityTaskExecutions: 1,
      activities: createHostActivities({ scriptTimeoutMs: 1_000, effects: async ({ occurrence }) => {
        calls.push(occurrence.processInstanceId);
        return calls.length === 1 ? released : answer;
      } }),
    });
    await worker.runUntil(async () => {
      try {
        const client = new ProcessClient(environment.client, taskQueue);
        const program = await model(service("Effect"), user("Done"), flows(["Start", "Effect"], ["Effect", "Done"], ["Done", "End"]));
        const start = async (instanceId: string) => {
          const id = `abandoned-effect-${instanceId}-${randomUUID()}`;
          const { outcome } = await client.start({ workflowId: id, program, config,
            start: { kind: "start", commandId: "start", instanceId, variables: [] } });
          assert.equal(outcome, "committed");
          return async () => (await client.hostView(id)).view?.openWaits.some((wait) => wait.id.elementId === "Done") ?? false;
        };
        const stuck = await start("stuck");
        await until("the first handler's call", async () => calls.length === 1);
        const other = await start("other");
        await until("the other instance's effect", other);
        // Temporal's next attempt calls the handler again, beside the call that still has not returned.
        await until("the stuck instance's effect", stuck);
        assert.deepEqual([calls[0], calls.slice(1).sort()], ["stuck", ["other", "stuck"]]);
      } finally {
        // A stopping Worker waits for its handlers, so a failure above must not leave one that never returns.
        release();
      }
    });
  } finally {
    await environment.teardown();
  }
});
