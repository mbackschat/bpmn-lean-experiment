/**
 * What a server answers for an instance that is running and that no Worker can replay, beside a healthy one on the same
 * Worker. Run in hosted CI only. Each test prints every answer before it judges any, so that one run tells what the server
 * does also where it differs from what is expected here.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import { QueryNotRegisteredError, ServiceError, isGrpcServiceError, type WorkflowHandle } from "@temporalio/client";
import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { ProcessClient, Scheduling } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostActivities, loadWorkflowBundle } from "@bpmn-lean/temporal-host/worker";

import { instanceId } from "./fixtures/capacity-journey.ts";
import * as closing from "./fixtures/closed-receiver.ts";

/** `temporal.api.enums.v1.WorkflowTaskFailedCause`, what a Worker reports whose code does not replay a history. */
const nonDeterministicError = 24;
/** gRPC's FAILED_PRECONDITION. */
const failedPrecondition = 9;
/** Far above the second a refusal should take, so that a server that keeps the caller waiting shows as a deadline. */
const queryDeadlineMs = 20_000;

let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-idle-unreplayable",
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)),
  });
});

after(async () => { await environment.teardown(); });

/** A Worker of `queue` that reads every payload but those of the Workflow `unreadable`; `contexts` names what it was asked for. */
async function workerOf(queue: string, unreadable: string | null, contexts = new Set<string>()): Promise<Worker> {
  return Worker.create({
    connection: environment.nativeConnection, taskQueue: queue, workflowBundle: await loadWorkflowBundle(),
    activities: createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }),
    dataConverter: { payloadCodecs: [{
      encode: async (payloads) => payloads,
      decode: async (payloads, context) => {
        const asked = context !== undefined && "workflowId" in context ? context.workflowId ?? "none" : "none";
        contexts.add(asked);
        if (asked === unreadable) throw new Error("this Workflow's payloads cannot be read");
        return payloads;
      },
    }] },
  });
}

type Answer = Readonly<{ answered: boolean; elapsedMs: number; error: unknown }>;

const print = (what: string, seen: unknown): void => { console.log(`IDLE-UNREPLAYABLE ${what}: ${JSON.stringify(seen)}`); };

/** Asks `chain` for its host view as the population's scans do, and prints the answer. */
async function ask(what: string, queue: string, chain: WorkflowHandle): Promise<Answer> {
  const asked = Date.now();
  const { client } = environment;
  const error: unknown = await client.withDeadline(asked + queryDeadlineMs, () =>
    new ProcessClient(client, queue).hostView(chain.workflowId)).then(() => null, (thrown: unknown) => thrown ?? "nothing thrown");
  const answer = { answered: error === null, elapsedMs: Date.now() - asked, error };
  const cause: unknown = error instanceof Error ? error.cause : undefined;
  print(what, {
    answered: answer.answered, elapsedMs: answer.elapsedMs,
    ...(error instanceof Error ? { name: error.name, message: error.message } : { error }),
    ...(isGrpcServiceError(cause) ? { code: cause.code, details: cause.details } : {}),
  });
  return answer;
}

/** The server's own view of `chain`, printed: its status, its pending Workflow Task and how each task so far ended. */
async function standing(what: string, chain: WorkflowHandle) {
  const { status, raw } = await chain.describe();
  const events = (await chain.fetchHistory()).events ?? [];
  const seen = {
    status: status.name,
    pending: raw.pendingWorkflowTask == null ? null : { state: raw.pendingWorkflowTask.state, attempt: raw.pendingWorkflowTask.attempt },
    events: events.length,
    failedTasks: events.filter((event) => event.workflowTaskFailedEventAttributes).length,
  };
  print(what, seen);
  return seen;
}

/** Two idle instances of one Process on a queue of their own, whose Worker is gone. */
async function pair() {
  const queue = `bpmn-lean-idle-unreplayable-${randomUUID()}`;
  const start = async (role: string): Promise<WorkflowHandle> => {
    const workflowId = `${role}-${randomUUID()}`;
    const answer = await new ProcessClient(environment.client, queue).start({ workflowId, program: closing.receiver,
      config: { scheduling: Scheduling.Durable, effectStartToCloseMs: 10_000, historyEventBudget: null },
      start: { kind: "start", commandId: "start", instanceId, variables: [] } });
    assert.equal(answer.outcome, "committed");
    return environment.client.workflow.getHandle(workflowId);
  };
  return await (await workerOf(queue, null)).runUntil(async () => ({ queue, broken: await start("broken"), healthy: await start("healthy") }));
}

/** Fails `times` Workflow Tasks of `queue`, which no Worker polls, as one that cannot replay their chain does. */
async function failTasks(queue: string, times: number): Promise<void> {
  const { client } = environment;
  const { options: { namespace }, workflowService } = client;
  const identity = "a Worker that cannot run the chain";
  for (let failed = 0; failed < times; failed += 1) {
    // The server refuses a poll without a deadline, and answers one that found no task with an empty token.
    const { taskToken, attempt } = await client.withDeadline(Date.now() + 30_000, () =>
      workflowService.pollWorkflowTaskQueue({ namespace, taskQueue: { name: queue }, identity }));
    print("polled task", { attempt, found: taskToken.length > 0 });
    assert.ok(taskToken.length > 0, `no Workflow Task to fail after ${failed}`);
    await workflowService.respondWorkflowTaskFailed({ namespace, taskToken, identity, cause: nonDeterministicError });
  }
}

const refusedForFailedTask = ({ error }: Answer): boolean => error instanceof ServiceError && isGrpcServiceError(error.cause) &&
  error.cause.code === failedPrecondition && error.cause.details === "Unable to query workflow due to Workflow Task in failed state.";

test("a running, idle instance that cannot be replayed refuses its Query at once, and a healthy one beside it answers", async () => {
  const { queue, broken, healthy } = await pair();
  const before = await standing("idle, before", broken);
  const contexts = new Set<string>();
  const answers = await (await workerOf(queue, broken.workflowId, contexts)).runUntil(async () => ({
    // The first may wait for the Worker that is gone and still holds the chain's sticky queue.
    first: await ask("idle, broken, first", queue, broken),
    healthy: await ask("idle, healthy", queue, healthy),
    second: await ask("idle, broken, second", queue, broken),
    healthyAgain: await ask("idle, healthy again", queue, healthy),
  }));
  print("idle, codec contexts", { broken: contexts.has(broken.workflowId), healthy: contexts.has(healthy.workflowId), none: contexts.has("none") });
  const afterwards = await standing("idle, after", broken);
  // What shows that nothing but the reading was broken.
  const restored = await (await workerOf(queue, null)).runUntil(() => ask("idle, broken, read again", queue, broken));

  assert.deepEqual([before.status, before.pending], ["RUNNING", null]);
  assert.deepEqual(afterwards, before, "a Query leaves no task and no Event behind");
  for (const [name, { error }] of [["first", answers.first], ["second", answers.second]] as const) {
    assert.ok(error instanceof QueryNotRegisteredError, `${name}: ${String(error)}`);
  }
  assert.ok(answers.second.elapsedMs < 5_000, `the refusal took ${answers.second.elapsedMs} ms`);
  assert.deepEqual([answers.healthy.answered, answers.healthyAgain.answered, restored.answered], [true, true, true]);
});

test("a running instance whose Workflow Task failed three times refuses its Query with a Worker and without one, and a healthy one beside it answers", async () => {
  const { queue, broken, healthy } = await pair();
  // An attempt that fails on the sticky queue of the Worker that is gone is not counted.
  await environment.client.workflowService.resetStickyTaskQueue({
    namespace: environment.client.options.namespace, execution: { workflowId: broken.workflowId } });
  await broken.signal("anything");
  await failTasks(queue, 3);
  const before = await standing("failed, before", broken);
  const unserved = await ask("failed, broken, no Worker", queue, broken);
  const answers = await (await workerOf(queue, broken.workflowId)).runUntil(async () => ({
    first: await ask("failed, broken, first", queue, broken),
    healthy: await ask("failed, healthy", queue, healthy),
    second: await ask("failed, broken, second", queue, broken),
  }));
  const afterwards = await standing("failed, after", broken);

  assert.deepEqual([before.status, afterwards.status], ["RUNNING", "RUNNING"]);
  for (const [name, answer] of [["no Worker", unserved], ["first", answers.first], ["second", answers.second]] as const) {
    assert.ok(refusedForFailedTask(answer), `${name}: ${String(answer.error)}`);
    assert.ok(answer.elapsedMs < 5_000, `${name}: the refusal took ${answer.elapsedMs} ms`);
  }
  assert.equal(answers.healthy.answered, true);
});
