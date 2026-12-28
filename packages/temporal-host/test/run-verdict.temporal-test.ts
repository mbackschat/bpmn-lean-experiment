/**
 * What the pinned server makes of the verdict that the Worker gives before it builds a Workflow (`run-verdict.ts`): a running
 * instance whose program a stricter release refuses is held and not ended, a closed one is still read, and a Worker that
 * stops while it waits for a verdict leaves its Run to the next one.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Worker, bundleWorkflowCode } from "@temporalio/worker";

import { ProcessClient, ResultKind, Scheduling, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, replayClosedRuns } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

import { completeTask, instanceId } from "./fixtures/capacity-journey.ts";
import { hasUserTask, servedBy, until } from "./fixtures/live-instance.ts";
import { meshed } from "./fixtures/programs.ts";
import { flows, model, user } from "./fixtures/service-tasks.ts";

const { recordedAnswerQuery } = await import(new URL("../dist/protocol.js", import.meta.url).href) as typeof import("../src/protocol.ts");

let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "run-verdict",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const start = { kind: "start", commandId: "start", instanceId, variables: [] };

/** Two User Tasks in a row, with a flow that the reader never writes and admission refuses, while the kernel runs it like any other. */
async function refusedProgram(): Promise<JsonValue> {
  const program = await model(user("T"), user("U"), flows(["Start", "T"], ["T", "U"], ["U", "End"])) as unknown as { flows: { immediate: boolean }[] };
  program.flows[1]!.immediate = false;
  return program as unknown as JsonValue;
}

/** What the failed attempts of the instance's Workflow Task said, one that is still being repeated included. */
async function taskFailures(id: string): Promise<readonly string[]> {
  const { events } = await environment.client.workflow.getHandle(id).fetchHistory();
  return (events ?? []).flatMap(({ workflowTaskFailedEventAttributes: failed }) => failed == null ? [] : [failed.failure?.message ?? ""]);
}

test("a release that refuses the program of a running instance holds it until one that admits it is back, and reads it once it is over", { timeout: 120_000 }, async () => {
  const queue = `refused-${randomUUID()}`;
  const id = `refused-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const chain = environment.client.workflow.getHandle(id);
  const status = async (): Promise<string> => (await chain.describe()).status.name;
  const workflowBundle = await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("fixtures/admitting-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR") });
  const admitting = () => Worker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle });
  const program = await refusedProgram();

  await servedBy(environment.nativeConnection, queue, [], async () => {
    const refused = await processes.start({ workflowId: `${id}-new`, program, config, start });
    assert.deepEqual([refused.outcome, "code" in refused ? refused.code : null], ["unsupported", "flow.notImmediate"], "a start is refused as ever");
  });
  await (await admitting()).runUntil(async () => {
    assert.equal((await processes.start({ workflowId: id, program, config, start })).outcome, "committed");
  });
  let completed: ReturnType<ProcessClient["command"]> | undefined;
  await servedBy(environment.nativeConnection, queue, [], async () => {
    completed = processes.command(id, completeTask("complete-T", "T", 1));
    completed.catch(() => undefined);
    const said = await until("a failed Workflow Task", () => taskFailures(id), (failures) => failures.length > 0);
    assert.match(said[0]!, /refuses the program of a running instance: flow\.notImmediate/u);
    await new Promise((resolve) => setTimeout(resolve, 3_000));
    assert.equal(await status(), "RUNNING");
  });
  await (await admitting()).runUntil(async () => {
    // The waiting call itself, or the same one again where its caller's time ran out meanwhile.
    const { outcome } = await completed!.catch(() => processes.command(id, completeTask("complete-T", "T", 1)));
    assert.equal(outcome, "committed");
    await until("the second User Task", () => processes.hostView(id), hasUserTask("U"));
    assert.equal((await processes.command(id, completeTask("complete-U", "U", 1))).outcome, "committed");
    assert.equal((await processes.result(id)).kind, ResultKind.Ended);
  });
  assert.equal(await status(), "COMPLETED");
  await servedBy(environment.nativeConnection, queue, [], async () => {
    assert.equal(typeof await chain.query(recordedAnswerQuery, "nobody", 0), "object", "a closed one answers a Query");
  });
});

test("a Worker told to stop while it waits for a verdict stops at once, and the next one commits the start of a program whose check does not finish", { timeout: 120_000 }, async (context) => {
  const queue = `stopped-${randomUUID()}`;
  const id = `stopped-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const program = await meshed(28, "Dense");
  const open = () => createHostWorker({ connection: environment.nativeConnection, taskQueue: queue, scriptTimeoutMs: 1_000, effects: [] });

  const first = await open();
  const firstOver = first.run();
  const began = Date.now();
  const seconds = (): string => ((Date.now() - began) / 1_000).toFixed(1);
  const started = processes.start({ workflowId: id, program, config, start });
  started.catch(() => undefined);
  // The Worker has the Task once the server counts it as started; the check then takes the 10 s an admission may run.
  await until("the Workflow Task under way", async () => (await environment.client.workflow.getHandle(id).describe().catch(() => null))?.raw.pendingWorkflowTask?.startedTime ?? null,
    (at) => at !== null);
  await new Promise((resolve) => setTimeout(resolve, 1_000));
  const told = Date.now();
  first.shutdown();
  await firstOver;
  const stoppedMs = Date.now() - told;
  context.diagnostic(`the first Worker stopped after ${String(stoppedMs)} ms, ${seconds()} s after the start`);
  assert.ok(stoppedMs < 6_000, "it did not wait for the verdict");

  // A second Worker of one process on the same queue is refused while the first is open.
  const second = await open();
  const secondOver = second.run();
  try {
    assert.equal((await started).outcome, "committed");
    context.diagnostic(`committed ${seconds()} s after the start`);
    context.diagnostic(`failed Workflow Tasks: ${JSON.stringify(await taskFailures(id))}`);
    await until("the User Task", () => processes.hostView(id), hasUserTask("Task"));
    assert.equal((await processes.command(id, completeTask("complete", "Task", 1))).outcome, "committed");
    assert.equal((await processes.result(id)).kind, ResultKind.Ended);
  } finally {
    second.shutdown();
    await secondOver;
  }
  await replayClosedRuns(id, await chainHistories(environment.client, id));
});
