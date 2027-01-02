/** Live Product 2 evidence for durable Human Work. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import type {
  PublicProcessInstanceIdentity,
  PublicWorkTask,
  WorkCompletionRequest,
} from "@bpmn-lean/platform-contracts";
import type { PlatformServerRuntime } from "@bpmn-lean/platform-server";
import { engineDefinitionMessageStartWorkflowId } from "@bpmn-lean/engine-api";
import { observationOf, ResultKind } from "@bpmn-lean/temporal-host/client";

import {
  ShowcaseWorker,
  createCachedLocalEnvironment,
  environmentNamespace,
  noEffects,
  withDeadline,
} from "../src/host-worker.ts";

import {
  claimTask,
  completeTask,
  discardCompletionResponse,
  deployDefinition,
  firstScheduleOccurrence,
  listWorkTasks,
  putDefinitionSchedule,
  putMessageStartPublication,
  readTaskDetail,
  readWorkAudit,
  startDefinition,
} from "./http-support.ts";
import type { CapturedJson } from "./http-support.ts";
import {
  humanWorkSources,
  messageProfile,
  metadataProfile,
  timerProfile,
} from "./fixture.ts";
import {
  allocatePort,
  listWorkflowExecutions,
  operationDeadlineMs,
  replayHistory,
  startPlatform,
  startWorker,
  taskQueue,
  temporalCacheDirectory,
  waitForAcceptedPublication,
  waitForOneOpenTask,
  waitForOnlyNewWorkflow,
  waitForStartedSchedule,
  waitForWorkflow,
} from "./runtime-support.ts";

/**
 * The host Workflow ID engine-api gives a directly or Message-started instance: engine-api exports its instance-address
 * rule only under the Message Start name, and both starts derive the address from the population and the instance.
 */
const processWorkflowId = (processInstanceId: string): string =>
  engineDefinitionMessageStartWorkflowId(taskQueue, processInstanceId);

test("runs the complete durable Human Work slice", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-m3-human-work-"));
  const environment = await withDeadline(
    createCachedLocalEnvironment({
      identity: `bpmn-m3-human-work-service-${process.pid}`,
      downloadDirectory: temporalCacheDirectory,
    }),
    40_000,
    "M3 Human Work Temporal environment startup",
  );
  // Taken after Temporal's start, which picks free ports of its own.
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const namespace = environmentNamespace(environment);
  const client = environment.client;
  let platform: PlatformServerRuntime | undefined;
  let worker: ShowcaseWorker | undefined;
  const publicCaptures: CapturedJson<unknown>[] = [];

  try {
    worker = await withDeadline(
      ShowcaseWorker.start(environment, {
        taskQueue,
        identity: `bpmn-m3-human-work-worker-${process.pid}`,
        effects: noEffects,
      }),
      20_000, "M3 Human Work Worker startup",
    );
    platform = await startPlatform(
      origin,
      port,
      dataDirectory,
      environment.address,
      namespace,
    );
    const token = `${Date.now()}_${process.pid}`;
    const sources = await humanWorkSources(token);

    const metadataDefinition = capture(publicCaptures, await deployDefinition(origin, {
      bytes: sources.metadata,
      sourceId: `human-work-${token}.bpmn`,
      semanticProfile: metadataProfile,
    })).value;
    const beforeDirect = await listWorkflowExecutions(client);
    const direct = capture(publicCaptures,
      await startDefinition(origin, metadataDefinition)).value.instance;
    const directExecution = await waitForOnlyNewWorkflow(
      client,
      beforeDirect,
      "direct Human Work start",
    );
    assert.equal(directExecution.workflowId, processWorkflowId(direct.processInstanceId));

    const timerDefinition = capture(publicCaptures, await deployDefinition(origin, {
      bytes: sources.timer,
      sourceId: `human-work-timer-${token}.bpmn`,
      semanticProfile: timerProfile,
    })).value;
    const scheduleId = `human-work-schedule-${token}`;
    capture(publicCaptures, await putDefinitionSchedule(
      origin,
      timerDefinition,
      scheduleId,
      await firstScheduleOccurrence(origin, timerDefinition),
    ));
    const scheduled = await waitForStartedSchedule(origin, timerDefinition, scheduleId);
    assert.match(scheduled.instance.processInstanceId, /^timer:/u, "the engine names the instance an occurrence starts");
    // The Schedule's action starts a firing Workflow, which submits the occurrence to the population; the Process
    // chain it starts has the same address as any other engine start of the instance.
    const scheduleExecution = await waitForWorkflow(
      client,
      processWorkflowId(scheduled.instance.processInstanceId),
      "Timer Schedule Human Work start",
    );

    const messageDefinition = capture(publicCaptures, await deployDefinition(origin, {
      bytes: sources.message,
      sourceId: `human-work-message-${token}.bpmn`,
      semanticProfile: messageProfile,
    })).value;
    const messageStart = messageDefinition.startCapabilities.messageStarts[0];
    assert.ok(messageStart !== undefined);
    const publicationId = `human-work-publication-${token}`;
    const beforeMessage = await listWorkflowExecutions(client);
    capture(publicCaptures, await putMessageStartPublication(
      origin,
      publicationId,
      messageDefinition,
      messageStart,
    ));
    const published = await waitForAcceptedPublication(origin, publicationId);
    const messageExecution = await waitForOnlyNewWorkflow(
      client,
      beforeMessage,
      "Message Start Human Work start",
    );
    assert.equal(
      messageExecution.workflowId,
      processWorkflowId(published.instance.processInstanceId),
    );
    assertDistinctInstances([direct, scheduled.instance, published.instance]);

    const [metadataTask, timerTask, messageTask] = await Promise.all([
      waitForOneOpenTask(client, directExecution, `Review request ${token}`),
      waitForOneOpenTask(client, scheduleExecution, `Hidden timer task ${token}`),
      waitForOneOpenTask(client, messageExecution, `Hidden message task ${token}`),
    ]);
    assert.ok(Object.hasOwn(metadataTask, "metadata"));
    assert.equal(Object.hasOwn(timerTask, "metadata"), false);
    assert.equal(Object.hasOwn(messageTask, "metadata"), false);

    await platform.close();
    platform = undefined;
    platform = await startPlatform(
      origin,
      port,
      dataDirectory,
      environment.address,
      namespace,
      // The operations group alone deploys and plans; what is checked from here on is what the others see.
      ["reviewers"],
    );
    const initialTasks = capture(publicCaptures, await listWorkTasks(origin));
    assert.equal(initialTasks.value.tasks.length, 1);
    assertConfirmedRegistrationAgreement(dataDirectory, [
      direct,
      scheduled.instance,
      published.instance,
    ]);
    const task = requireMetadataTask(initialTasks.value.tasks[0], direct);
    const detail = capture(publicCaptures, await readTaskDetail(origin, task.task.id));
    const valueVersions = detail.value.form?.valueVersions;
    assert.equal(valueVersions?.length, 1);
    assert.deepEqual(detail.value.form, {
      valueVersions,
      fields: [{
        key: "approved",
        type: "boolean",
        currentValue: { kind: "absent" },
        compatibility: "compatible",
      }],
    });

    const claimActionId = `claim-${token}`;
    const claimed = capture(publicCaptures, await claimTask(origin, task.task.id, {
      actionId: claimActionId,
      expectedGeneration: task.claimGeneration,
    }));
    assert.deepEqual(claimed.value.claim, { actorId: "demo-user", generation: 1 });

    await platform.close();
    platform = undefined;
    await worker.shutdown();
    worker = undefined;
    worker = await startWorker(
      environment,
      `bpmn-m3-human-work-replacement-${process.pid}`,
    );
    platform = await startPlatform(
      origin,
      port,
      dataDirectory,
      environment.address,
      namespace,
      ["reviewers"],
    );
    const afterRestart = capture(publicCaptures, await listWorkTasks(origin));
    assert.deepEqual(afterRestart.value.tasks[0]?.claim, claimed.value.claim);

    const completionActionId = `complete-${token}`;
    const completionRequest: WorkCompletionRequest = {
      taskId: task.task.id,
      expectedClaimGeneration: claimed.value.claim.generation,
      submittedValues: [{
        key: "approved",
        value: { kind: "boolean", value: true },
      }],
    };
    const handle = client.workflow.getHandle(
      processWorkflowId(direct.processInstanceId),
    );
    await discardCompletionResponse(
      origin,
      completionActionId,
      completionRequest,
    );
    const terminal = await withDeadline(
      handle.result(),
      operationDeadlineMs,
      "M3 Human Work completed Process result",
    );
    assert.equal(terminal.kind, ResultKind.Ended);
    assert.equal(terminal.kind === ResultKind.Ended ? terminal.status : null, "completed");
    const finalState = await withDeadline(
      observationOf(handle) as Promise<Readonly<{ variables: readonly Readonly<{ name: string; value: unknown }>[] }>>,
      operationDeadlineMs,
      "M3 Human Work completed Process observation",
    );
    assert.deepEqual(
      finalState.variables.find(({ name }) => name === "approved"),
      { name: "approved", value: { kind: "boolean", value: true } },
    );
    await platform.close();
    platform = undefined;
    platform = await startPlatform(
      origin,
      port,
      dataDirectory,
      environment.address,
      namespace,
      ["reviewers"],
    );
    const retained = capture(publicCaptures, await completeTask(
      origin,
      completionActionId,
      completionRequest,
    ));
    assert.deepEqual(retained.value, {
      state: "committed",
      actionId: completionActionId,
      taskId: task.task.id,
    });
    assert.deepEqual(
      capture(publicCaptures, await listWorkTasks(origin)).value.tasks,
      [],
      "metadata-free Timer and Message tasks must remain policy-hidden",
    );

    const audit = capture(publicCaptures, await readWorkAudit(origin, {
      hostingProcessInstanceId: direct.processInstanceId,
    }));
    assert.deepEqual(
      audit.value.events.map(({ action }) => [action.kind, action.outcome]),
      [
        ["claim", "claimed"],
        ["completion", "reserved"],
        ["completion", "committed"],
      ],
    );
    assert.equal(audit.value.nextCursor, null);
    assertPublicCaptures(publicCaptures, [
      processWorkflowId(direct.processInstanceId),
      taskQueue,
    ]);

    const history = await withDeadline(
      handle.fetchHistory(),
      operationDeadlineMs,
      "M3 Human Work completed history",
    );
    const historyEvents = (attribute: keyof NonNullable<typeof history.events>[number]) =>
      (history.events ?? []).filter((event) => event[attribute] != null);
    assert.equal(historyEvents("workflowExecutionStartedEventAttributes").length, 1);
    // The start's `settle` Update, sent with it, then the one completion command.
    assert.deepEqual(
      historyEvents("workflowExecutionUpdateAcceptedEventAttributes")
        .map((event) => event.workflowExecutionUpdateAcceptedEventAttributes?.acceptedRequest?.input?.name),
      ["settle", "command"],
    );
    assert.equal(historyEvents("workflowExecutionUpdateCompletedEventAttributes").length, 2);
    assert.equal(historyEvents("workflowExecutionCompletedEventAttributes").length, 1);
    assert.equal(historyEvents("activityTaskScheduledEventAttributes").length, 0);
    await worker.shutdown();
    worker = undefined;
    await replayHistory(history, handle.workflowId);
  } finally {
    const cleanupFailures: unknown[] = [];
    for (const cleanup of [
      platform === undefined ? undefined : () => platform?.close(),
      worker === undefined ? undefined : () => worker?.shutdown(),
      () => environment.teardown(),
      () => rm(dataDirectory, { recursive: true, force: true }),
    ]) {
      try {
        await cleanup?.();
      } catch (error: unknown) {
        cleanupFailures.push(error);
      }
    }
    if (cleanupFailures.length > 0) {
      throw new AggregateError(cleanupFailures, "M3 Human Work cleanup failed");
    }
  }
});

function requireMetadataTask(
  task: PublicWorkTask | undefined,
  direct: PublicProcessInstanceIdentity,
): PublicWorkTask {
  assert.ok(task !== undefined);
  assert.equal(task.hostingInstance.processInstanceId, direct.processInstanceId);
  assert.deepEqual(task.task.metadata, {
    assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
    form: { fields: [{ key: "approved", type: "boolean" }] },
  });
  assert.equal(task.claim, null);
  assert.equal(task.claimableByCurrentActor, true);
  return task;
}

function assertDistinctInstances(
  instances: readonly PublicProcessInstanceIdentity[],
): void {
  assert.equal(instances.length, 3);
  assert.equal(new Set(instances.map(({ processInstanceId }) => processInstanceId)).size, 3);
  assert.equal(new Set(instances.map(({ definition }) => definition.source.sha256)).size, 3);
}

function assertConfirmedRegistrationAgreement(
  dataDirectory: string,
  expected: readonly PublicProcessInstanceIdentity[],
): void {
  const definitions = readRows(
    join(dataDirectory, "definitions.sqlite"),
    `SELECT process_instance_id, public_instance_json, state,
      operate_pending, work_pending
    FROM confirmed_process_instances ORDER BY process_instance_id COLLATE BINARY`,
  );
  const operate = readRows(
    join(dataDirectory, "process-instances.sqlite"),
    `SELECT process_instance_id, public_identity_json
    FROM process_instances ORDER BY process_instance_id COLLATE BINARY`,
  );
  const work = readRows(
    join(dataDirectory, "work.sqlite"),
    `SELECT process_instance_id, public_instance_json, observation
    FROM work_processes ORDER BY process_instance_id COLLATE BINARY`,
  );
  const expectedById = new Map(expected.map((instance) => [
    instance.processInstanceId,
    instance,
  ]));
  assert.equal(expectedById.size, 3);
  assert.deepEqual(
    definitions.map(({ process_instance_id }) => process_instance_id),
    [...expectedById.keys()].sort(),
  );
  assert.deepEqual(
    operate.map(({ process_instance_id }) => process_instance_id),
    definitions.map(({ process_instance_id }) => process_instance_id),
  );
  assert.deepEqual(
    work.map(({ process_instance_id }) => process_instance_id),
    definitions.map(({ process_instance_id }) => process_instance_id),
  );
  for (let index = 0; index < definitions.length; index += 1) {
    const confirmed = definitions[index]!;
    const indexed = operate[index]!;
    const registered = work[index]!;
    assert.equal(confirmed.state, "confirmed");
    assert.equal(confirmed.operate_pending, 0);
    assert.equal(confirmed.work_pending, 0);
    assert.equal(registered.observation, "active");
    assert.deepEqual(
      JSON.parse(String(confirmed.public_instance_json)),
      expectedById.get(String(confirmed.process_instance_id)),
    );
    assert.deepEqual(
      JSON.parse(String(indexed.public_identity_json)),
      JSON.parse(String(confirmed.public_instance_json)),
    );
    assert.deepEqual(
      JSON.parse(String(registered.public_instance_json)),
      JSON.parse(String(confirmed.public_instance_json)),
    );
  }
}

function readRows(
  databaseFile: string,
  sql: string,
): ReadonlyArray<Record<string, unknown>> {
  const database = new DatabaseSync(databaseFile, { readOnly: true });
  try {
    return database.prepare(sql).all();
  } finally {
    database.close();
  }
}

function capture<Result>(
  captures: CapturedJson<unknown>[],
  captured: CapturedJson<Result>,
): CapturedJson<Result> {
  captures.push(captured);
  return captured;
}

function assertPublicCaptures(
  captures: readonly CapturedJson<unknown>[],
  privateValues: readonly string[],
): void {
  const forbidden = new Set([
    "locator",
    "workflowid",
    "runid",
    "taskqueue",
    "history",
    "memo",
    "intent",
    "intentsha256",
    "executionworkflowid",
  ]);
  for (const [index, captured] of captures.entries()) {
    assertNoForbiddenKeys(captured.value, forbidden, `$capture[${index}]`);
    for (const privateValue of privateValues) {
      assert.equal(
        captured.text.includes(privateValue),
        false,
        `public response disclosed private value ${privateValue}`,
      );
    }
  }
}

function assertNoForbiddenKeys(
  value: unknown,
  forbidden: ReadonlySet<string>,
  path: string,
): void {
  if (Array.isArray(value)) {
    value.forEach((candidate, index) =>
      assertNoForbiddenKeys(candidate, forbidden, `${path}[${index}]`));
    return;
  }
  if (typeof value !== "object" || value === null) return;
  for (const [key, candidate] of Object.entries(value)) {
    assert.equal(forbidden.has(key.toLowerCase()), false, `${path}.${key} is private`);
    assertNoForbiddenKeys(candidate, forbidden, `${path}.${key}`);
  }
}
