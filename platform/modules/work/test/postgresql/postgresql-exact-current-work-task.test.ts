import { withoutPerson } from "@bpmn-lean/platform-contracts";
import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import type {
  PublicWorkTask,
  WorkAuditEvent,
} from "@bpmn-lean/platform-contracts";
import {
  FakeActorResolver,
  OperationsAuthorizationPolicy,
  TaskAuthorizationPolicy,
} from "@bpmn-lean/platform-identity-policy";
import {
  createPostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import type {
  PostgresqlQuery,
  PostgresqlQueryResult,
  PostgresqlRow,
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";

import { ExactCurrentWorkTaskReader } from "@bpmn-lean/platform-work";
import { PostgresqlWorkRepository } from "@bpmn-lean/platform-work";
import { PostgresqlWorkSnapshotReader } from "@bpmn-lean/platform-work";
import { PostgresqlWorkSnapshotService } from "@bpmn-lean/platform-work";
import { WorkAuditOutboxService } from "@bpmn-lean/platform-work";
import { PostgresqlWorkTaskLookup, WorkMutationService, WorkTaskNotFoundError, WorkTaskNotRecordedYetError } from "@bpmn-lean/platform-work";
import { WorkTaskDetailService } from "@bpmn-lean/platform-work";

import { emptyWork, storeOpenTasks } from "../support/stored-open-tasks.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL exact current Work task requires the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createRuntime(baseUrl);

  before(async () => {
    await runPostgresqlMigrations({
      connectionString: baseUrl,
      migrationDirectories: migrationDirectories(),
    });
  });

  after(async () => {
    await runtime.close();
  });

  test("targets one locator, blocks stale unseen mutations, and skips current reads for retained actions", async () => {
    await runtime.query({ text: emptyWork });
    const repository = new PostgresqlWorkRepository(runtime);
    for (const processInstanceId of ["other-host", "own\u0000host"]) {
      await repository.recordConfirmedProcessInstance(publication(processInstanceId));
    }
    for (const id of ["other-host", "own\u0000host"]) await storeOpenTasks(runtime, id, [openTask(id)]);

    const askedWithoutRecord: string[] = [];
    let toldWithoutRecord: "none" | "running" | "unknown" | null = null;
    const counted = countingRuntime(runtime);
    const actors = new FakeActorResolver({ id: "demo-user", groups: ["reviewers"] });
    const authorization = new TaskAuthorizationPolicy("operators");
    const snapshot = new PostgresqlWorkSnapshotService({
      shownTasks: 10,
      reader: new PostgresqlWorkSnapshotReader({
        runtime: counted.runtime,
        maxAgeMs: 30_000,
        reportUnread: () => assert.fail("no stored row is damaged"),
      }),
      lookup: new PostgresqlWorkTaskLookup(counted.runtime),
      registrations: repository,
      callersOf: () => [],
      withoutRecord: async (processInstanceId) => {
        askedWithoutRecord.push(processInstanceId);
        return toldWithoutRecord ?? assert.fail(`${processInstanceId} has a record`);
      },
      actors,
      authorization,
      operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
    });
    const currentTasks = new Map<string, PublicWorkTask["task"]>([
      ["other-host", openTask("other-host")],
      ["own\u0000host", openTask("own\u0000host")],
    ]);
    const detailCalls: Array<Readonly<{
      locator: string;
      hostingProcessInstanceId: string;
      inputVariableNames: readonly string[];
    }>> = [];
    let completionCalls = 0;
    const gateway = {
      readWorkDetail: async (request: Readonly<{
        locator: string;
        hostingProcessInstanceId: string;
        taskId: PublicWorkTask["task"]["id"];
        inputVariableNames: readonly string[];
      }>) => {
        detailCalls.push({
          locator: request.locator,
          hostingProcessInstanceId: request.hostingProcessInstanceId,
          inputVariableNames: [...request.inputVariableNames],
        });
        const current = currentTasks.get(request.hostingProcessInstanceId);
        return current === undefined
          ? { status: "notFound" as const }
          : {
              status: "found" as const,
              detail: {
                task: structuredClone(current),
                inputVariables: request.inputVariableNames.length === 0
                  ? []
                  : [{ name: "approved", value: { kind: "boolean" as const, value: false } }],
              },
            };
      },
      completeWork: async (request: Readonly<{
        stimulus: Readonly<{ commandId: string }>;
      }>) => {
        completionCalls += 1;
        return {
          kind: "semantic" as const,
          commandId: request.stimulus.commandId,
          outcome: "committed" as const,
        };
      },
    };
    const exact = new ExactCurrentWorkTaskReader({
      candidates: snapshot,
      gateway,
      actors,
      authorization,
      catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null },
    });
    const ownTask = openTask("own\u0000host");

    assert.equal(
      (await exact.findVisibleTask(ownTask.id))?.registration.instance.processInstanceId,
      "own\u0000host",
    );
    assert.equal(counted.queries(), 1);
    assert.deepEqual(detailCalls, [{
      locator: "private:own\u0000host",
      hostingProcessInstanceId: "own\u0000host",
      inputVariableNames: [],
    }]);

    // An instance registered since is missing from the list from here on, so the engine is asked, and nothing below may depend on that.
    await repository.recordConfirmedProcessInstance(publication("new-host"));
    assert.equal(await exact.findVisibleTask(openTask("new-host").id), null);
    currentTasks.set("new-host", openTask("new-host"));
    assert.deepEqual((await exact.findVisibleTask(openTask("new-host").id))?.publicTask.task, openTask("new-host"));
    // Nor is an instance without a record told as gone, unless the engine tells that it is.
    toldWithoutRecord = "running";
    await assert.rejects(exact.findVisibleTask(openTask("called").id), WorkTaskNotRecordedYetError);
    toldWithoutRecord = "unknown";
    await assert.rejects(exact.findVisibleTask(openTask("called").id), WorkTaskNotFoundError);
    toldWithoutRecord = "none";
    assert.equal(await exact.findVisibleTask(openTask("called").id), null);
    toldWithoutRecord = null;
    assert.deepEqual(askedWithoutRecord, ["called", "called", "called"]);

    const outbox = new WorkAuditOutboxService(repository, {
      record: async () => 1,
    });
    let eventOrdinal = 0;
    const details = new WorkTaskDetailService({ work: exact, gateway });
    const mutations = new WorkMutationService({
      inPersonsTime: withoutPerson,
      work: exact,
      details,
      actors,
      operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
      repository,
      gateway,
      outbox,
      reportFailure: () => undefined,
      auditEvents: {
        create: (
          input: Omit<WorkAuditEvent, "eventId" | "recordedAt">,
        ): WorkAuditEvent => ({
          ...structuredClone(input),
          eventId: `event-${++eventOrdinal}`,
          recordedAt: "2026-08-17T10:00:00.000Z",
        }),
      },
    });

    currentTasks.delete("own\u0000host");
    const readsBeforeStaleMutations = detailCalls.length;
    assert.deepEqual(await mutations.claimTask(ownTask.id, {
      actionId: "stale-claim",
      expectedGeneration: 0,
    }), { kind: "notFound" });
    assert.deepEqual(await mutations.completeTask("stale-completion", {
      taskId: ownTask.id,
      expectedClaimGeneration: 0,
      submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }],
    }), { kind: "notFound" });
    assert.equal(await scalar(runtime, "SELECT count(*)::text AS value FROM bpmn_platform.work_claims"), "0");
    assert.equal(await scalar(runtime, "SELECT count(*)::text AS value FROM bpmn_platform.work_completions"), "0");
    assert.equal(await scalar(runtime, "SELECT count(*)::text AS value FROM bpmn_platform.work_audit_outbox"), "0");
    assert.equal(completionCalls, 0);
    assert.equal(detailCalls.length, readsBeforeStaleMutations + 2);

    currentTasks.set("own\u0000host", ownTask);
    const readsBeforeClaim = detailCalls.length;
    const claimed = await mutations.claimTask(ownTask.id, {
      actionId: "claim-1",
      expectedGeneration: 0,
    });
    assert.equal(claimed.kind, "claimed");
    assert.equal(detailCalls.length, readsBeforeClaim + 1);
    const readsAfterClaim = detailCalls.length;
    assert.equal(
      (await mutations.claimTask(ownTask.id, {
        actionId: "claim-1",
        expectedGeneration: 0,
      })).kind,
      "idempotent",
    );
    assert.equal(detailCalls.length, readsAfterClaim);

    const completionRequest = {
      taskId: ownTask.id,
      expectedClaimGeneration: 1,
      submittedValues: [{
        key: "approved",
        value: { kind: "boolean" as const, value: true },
      }],
    } as const;
    const readsBeforeCompletion = detailCalls.length;
    const completed = await mutations.completeTask("complete-1", completionRequest);
    assert.equal(
      completed.kind === "result" ? completed.result.state : completed.kind,
      "committed",
    );
    assert.equal(detailCalls.length, readsBeforeCompletion + 1);
    assert.deepEqual(detailCalls.at(-1)?.inputVariableNames, ["approved"]);
    const readsAfterCompletion = detailCalls.length;
    assert.deepEqual(await mutations.completeTask("complete-1", completionRequest), completed);
    assert.equal(detailCalls.length, readsAfterCompletion);
    assert.equal(completionCalls, 1);

    const otherTask = openTask("other-host");
    assert.equal((await mutations.claimTask(otherTask.id, { actionId: "claim-2", expectedGeneration: 0 })).kind, "claimed");
    assert.equal((await details.getTaskDetail(otherTask.id))?.workTask.task.id.processInstanceId, "other-host");
    assert.equal((await mutations.releaseTask(otherTask.id, { actionId: "release-2", generation: 1 })).kind, "released");
  });

  test("a stored task is found by its own key, whichever instance called the one that has it", async () => {
    await runtime.query({ text: emptyWork });
    const repository = new PostgresqlWorkRepository(runtime);
    const ids = ["caller", ...Array.from({ length: 100 }, (_, index) => `host-${String(index)}`)];
    const lookup = new PostgresqlWorkTaskLookup(runtime);
    const hosting = async (id: string) => (await lookup.find(openTask(id).id))?.registration.instance.processInstanceId ?? null;
    for (const id of ids) {
      await repository.recordConfirmedProcessInstance(publication(id));
      await storeOpenTasks(runtime, id, [openTask(id === "caller" ? "called" : id)]);
    }
    assert.deepEqual([await hosting("host-50"), await hosting("called"), await hosting("caller"), await hosting("absent")], ["host-50", "caller", null, null]);
  });
}

function publication(processInstanceId: string) {
  return {
    instance: {
      processInstanceId,
      definition: {
        processId: "Review_Process",
        version: 1,
        source: {
          kind: "bpmnSource" as const,
          id: "review.bpmn",
          sha256: "a".repeat(64),
          byteLength: 42,
          declaredEncoding: null,
          decodedAs: "UTF-8" as const,
        },
        semanticProfile: "profile-1",
        startCapabilities: { messageStarts: [], timerStarts: [] },
        sourceOverlay: null,
      },
    },
    locator: `private:${processInstanceId}`,
  };
}

function openTask(processInstanceId: string): PublicWorkTask["task"] {
  return {
    id: { processInstanceId, elementId: "Review\u0000task", activation: 1 },
    name: "Review",
    state: "active",
    metadata: {
      assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
      form: { fields: [{ key: "approved", type: "boolean" }] },
    },
  };
}

function countingRuntime(runtime: PostgresqlRuntime) {
  let queryCount = 0;
  return {
    runtime: {
      query: async <Row extends PostgresqlRow = PostgresqlRow>(
        query: PostgresqlQuery,
      ): Promise<PostgresqlQueryResult<Row>> => {
        queryCount += 1;
        return await runtime.query<Row>(query);
      },
      transaction: async <Result>(
        run: (session: PostgresqlSession) => Promise<Result>,
      ): Promise<Result> => await runtime.transaction(run),
      withDedicatedSession: async <Result>(
        run: (session: PostgresqlSession) => Promise<Result>,
      ): Promise<Result> => await runtime.withDedicatedSession(run),
      databaseClockEpochMs: async () => await runtime.databaseClockEpochMs(),
      close: async () => undefined,
    } satisfies PostgresqlRuntime,
    queries: () => queryCount,
  };
}

async function scalar(runtime: PostgresqlRuntime, text: string): Promise<string> {
  const result = await runtime.query({ text });
  return String(result.rows[0]?.value);
}

function migrationDirectories(): readonly string[] {
  return [
    fileURLToPath(new URL("../../../../foundation/artifact-store/migrations", import.meta.url)),
    fileURLToPath(new URL("../../../definitions/migrations", import.meta.url)),
    fileURLToPath(new URL("../../../operate/migrations", import.meta.url)),
    fileURLToPath(new URL("../../migrations", import.meta.url)),
    fileURLToPath(new URL("../../../../foundation/audit/migrations", import.meta.url)),
    fileURLToPath(new URL("../../../../foundation/recovery-runtime/migrations", import.meta.url)),
  ];
}

function createRuntime(connectionString: string): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString,
    applicationName: "exact-current-work-task-test",
    maxConnections: 16,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000,
    lockTimeoutMs: 2_000,
    idleInTransactionSessionTimeoutMs: 5_000,
  });
}
