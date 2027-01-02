import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import {
  ConfirmedProcessInstancePublicationService,
  ConfirmedProcessInstanceState,
  DefinitionsRecoveryFamily,
  MessageStartPublicationState,
  PostgresqlConfirmedProcessInstanceRepository,
  PostgresqlDefinitionRepository,
  PostgresqlDefinitionScheduleRepository,
  PostgresqlDefinitionsRecoveryCandidateSource,
  PostgresqlMessageStartPublicationRepository,
  decodeDefinitionsRecoveryCandidateKey,
} from "@bpmn-lean/platform-definitions";
import type {
  DefinitionMetadata,
  DefinitionScheduleReference,
  NewDefinitionScheduleRecord,
  NewMessageStartPublicationRecord,
} from "@bpmn-lean/platform-definitions";
import {
  createPostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";
import { readyStart } from "../support/direct-start-host.ts";
import { judgedIn } from "../support/judged-row.ts";
import { workflowIdQuery } from "../support/open-start-guide.ts";

test("PostgreSQL recovery candidate discovery has a bounded typed source", async () => {
  const queries: string[] = [];
  const runtime = {
    query: async ({ text }: Readonly<{ text: string }>) => {
      queries.push(text);
      return { rows: [], rowCount: 0 };
    },
  } as unknown as PostgresqlRuntime;
  const source = new PostgresqlDefinitionsRecoveryCandidateSource(runtime);

  for (const family of Object.values(DefinitionsRecoveryFamily)) {
    assert.deepEqual(await source.listCandidateKeys(family, 1), []);
  }
  assert.equal(queries.length, Object.values(DefinitionsRecoveryFamily).length);
  for (const query of queries) assert.match(query, /LIMIT \$1/u);
  await assert.rejects(
    source.listCandidateKeys(DefinitionsRecoveryFamily.DirectStart, 0),
    /limit must be 1\.\.10000/u,
  );
  assert.equal(queries.length, Object.values(DefinitionsRecoveryFamily).length);
});

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL Definitions recovery candidates require the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createTestRuntime(baseUrl);
  const artifacts = new PostgresqlExactArtifactStore(runtime);

  before(async () => {
    await runPostgresqlMigrations({
      connectionString: baseUrl,
      // The whole platform catalog, not just the packages this test reads. Migration ordinals are
      // global and the loader requires them contiguous, so a partial list breaks as soon as any
      // package gains a migration numbered above the gap this subset leaves.
      migrationDirectories: [
        fileURLToPath(
          new URL("../../../../foundation/artifact-store/migrations", import.meta.url),
        ),
        fileURLToPath(new URL("../../migrations", import.meta.url)),
        fileURLToPath(new URL("../../../operate/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../work/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../foundation/audit/migrations", import.meta.url)),
        fileURLToPath(
          new URL("../../../../foundation/recovery-runtime/migrations", import.meta.url),
        ),
      ],
    });
  });

  after(async () => {
    await runtime.close();
  });

  test("discovers four bounded families in bytewise identity order and suppresses published terminals", async () => {
    await resetDatabase(runtime);
    const stored = await seedDefinition(runtime, artifacts);
    const confirmed = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const schedules = new PostgresqlDefinitionScheduleRepository(runtime);
    const messages = new PostgresqlMessageStartPublicationRepository(runtime);
    const source = new PostgresqlDefinitionsRecoveryCandidateSource(runtime);

    await confirmed.confirm(confirmedPublication("confirmed\u0000😀", stored));
    const directIds = ["direct\u0000😀", "direct-A"];
    for (const processInstanceId of directIds) {
      await confirmed.reserveDirect(directReservation(processInstanceId, stored));
    }

    const activeSchedule = scheduleRecord(stored, "schedule\u0000😀", "active-instance");
    await schedules.reserve(activeSchedule);
    const unpublishedSchedule = scheduleRecord(
      stored,
      "schedule-terminal",
      "schedule-unpublished",
    );
    await storeStartedSchedule(schedules, unpublishedSchedule);
    const publishedSchedule = scheduleRecord(
      stored,
      "schedule-published",
      "schedule-published-instance",
    );
    await storeStartedSchedule(schedules, publishedSchedule);
    await confirmed.confirm(confirmedPublication(
      publishedSchedule.identity.processInstanceId,
      stored,
    ));

    const activeMessage = messageRecord(stored, "message\u0000😀", "message-active");
    await messages.reserve(activeMessage);
    const unpublishedMessage = messageRecord(
      stored,
      "message-terminal",
      "message-unpublished",
    );
    await messages.reserve(unpublishedMessage);
    await storeAcceptedMessage(messages, unpublishedMessage.publicationId);
    const publishedMessage = messageRecord(
      stored,
      "message-published",
      "message-published-instance",
    );
    await messages.reserve(publishedMessage);
    await storeAcceptedMessage(messages, publishedMessage.publicationId);
    await confirmed.confirm(confirmedPublication(
      publishedMessage.identity.processInstanceId,
      stored,
    ));

    assert.deepEqual(
      await decoded(source, DefinitionsRecoveryFamily.ConfirmedRegistration),
      [
        "confirmed\u0000😀",
        "message-published-instance",
        "schedule-published-instance",
      ],
    );
    assert.deepEqual(
      await decoded(source, DefinitionsRecoveryFamily.DirectStart),
      directIds.sort(compareUtf8),
    );
    assert.deepEqual(
      await decoded(source, DefinitionsRecoveryFamily.Schedule),
      [
        activeSchedule.reference,
        unpublishedSchedule.reference,
      ].sort(compareSchedule),
    );
    assert.deepEqual(
      await decoded(source, DefinitionsRecoveryFamily.MessageStart),
      [activeMessage.publicationId, unpublishedMessage.publicationId, publishedMessage.publicationId].sort(compareUtf8),
      "an accepted one stays until recovery has seen its confirmation",
    );
    assert.equal(
      (await source.listCandidateKeys(DefinitionsRecoveryFamily.DirectStart, 1)).length,
      1,
    );

    await confirmed.compareAndSetState(
      await judgedIn(ConfirmedProcessInstanceState.Reserved, confirmed.get("direct-A")),
      ConfirmedProcessInstanceState.Starting,
    );
    await confirmed.compareAndSetState(
      await judgedIn(ConfirmedProcessInstanceState.Starting, confirmed.get("direct-A")),
      ConfirmedProcessInstanceState.Confirmed,
    );
    let staleHostCalls = 0;
    await new ConfirmedProcessInstancePublicationService({
      reportFailure: () => undefined,
      repository: confirmed,
      operate: { recordConfirmedProcessInstance: async () => undefined },
      work: { recordConfirmedProcessInstance: async () => undefined },
    }).reconcileDirectProcessInstance("direct-A", {
      ready: readyStart(async () => {
        staleHostCalls += 1;
        return { status: "started" };
      }),
      describe: async () => {
        staleHostCalls += 1;
        return { status: "matching" };
      },
    });
    assert.equal(staleHostCalls, 0);
    assert.equal((await runtime.query({ text: "SELECT 1" })).rowCount, 1);
  });

  test("a page smaller than the pending items reaches each of them in turn", async () => {
    await resetDatabase(runtime);
    const stored = await seedDefinition(runtime, artifacts);
    const confirmed = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const schedules = new PostgresqlDefinitionScheduleRepository(runtime);
    for (const id of ["a", "b", "c"]) {
      await confirmed.reserveDirect(directReservation(id, stored));
      await schedules.reserve(scheduleRecord(stored, id, `scheduled-${id}`));
    }
    const source = new PostgresqlDefinitionsRecoveryCandidateSource(runtime);
    const starts = [];
    const planned = [];
    for (let round = 0; round < 3; round += 1) {
      starts.push(await decoded(source, DefinitionsRecoveryFamily.DirectStart, 2));
      planned.push((await decoded(source, DefinitionsRecoveryFamily.Schedule, 2)).map((reference) =>
        typeof reference === "object" && "scheduleId" in reference ? reference.scheduleId : assert.fail("no planned start")));
    }
    assert.deepEqual(starts, [["a", "b"], ["a", "c"], ["b", "c"]]);
    assert.deepEqual(planned, starts);
  });

  test("leaves a waiting schedule alone until shortly before it is due and a cancelled one until after, but no other open one", async () => {
    await resetDatabase(runtime);
    const stored = await seedDefinition(runtime, artifacts);
    const schedules = new PostgresqlDefinitionScheduleRepository(runtime);
    const reserve = async (scheduleId: string, dueInMs: number, ...states: ReadonlyArray<"creatingHost" | "scheduled">) => {
      const record = {
        ...scheduleRecord(stored, scheduleId, `instance-${scheduleId}`),
        dueAt: new Date(Date.now() + dueInMs).toISOString(),
      };
      await schedules.reserve(record);
      let current: "creating" | "creatingHost" | "scheduled" = "creating";
      for (const state of states) {
        await schedules.compareAndSet(await judgedIn(current, schedules.get(record.reference)), { state });
        current = state;
      }
      return record.reference;
    };
    const hour = 3_600_000;
    await reserve("waiting", hour, "creatingHost", "scheduled");
    const cancel = async (reference: Awaited<ReturnType<typeof reserve>>) => {
      await schedules.requestCancellation(reference);
      await schedules.compareAndSet(await judgedIn("cancelling", schedules.get(reference)), { state: "cancelled" });
      return reference;
    };
    await cancel(await reserve("cancelled-before-due", -60_000, "creatingHost", "scheduled"));
    const open = [
      await cancel(await reserve("cancelled-long-ago", -hour, "creatingHost", "scheduled")),
      await reserve("cancelled-while-waiting", hour, "creatingHost", "scheduled"),
      await reserve("not-yet-created", hour, "creatingHost"),
      await reserve("overdue", -hour, "creatingHost", "scheduled"),
      await reserve("reserved", hour),
      await reserve("soon-due", 5_000, "creatingHost", "scheduled"),
    ];
    assert.equal((await schedules.requestCancellation(open[1]!))?.state, "cancelling");
    assert.deepEqual(
      await decoded(new PostgresqlDefinitionsRecoveryCandidateSource(runtime), DefinitionsRecoveryFamily.Schedule),
      open,
    );
  });

  test("the query in the server's README tells the state and the Workflow of a start", async () => {
    await resetDatabase(runtime);
    const stored = await seedDefinition(runtime, artifacts);
    const processInstanceId = "0f8c1c52-7a0e-8b1d-9c3e-2f5a6b7c8d9e";
    const workflowId = `bpmn-process-sha256:${"a".repeat(64)}`;
    await new PostgresqlConfirmedProcessInstanceRepository(runtime)
      .reserveDirect({ ...directReservation(processInstanceId, stored), locator: `bpmn-process:${encodeURIComponent(workflowId)}` });
    const { rows } = await runtime.query({ text: workflowIdQuery(processInstanceId), values: [] });
    assert.deepEqual(rows.map((row) => ({ ...row })), [{ state: "reserved", workflow_id: workflowId }]);
  });

  test("the notes of deleted instances keep their starts from being confirmed, listed or taken up again", async () => {
    await resetDatabase(runtime);
    const stored = await seedDefinition(runtime, artifacts);
    const confirmed = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const messages = new PostgresqlMessageStartPublicationRepository(runtime);
    const source = new PostgresqlDefinitionsRecoveryCandidateSource(runtime);
    const planned = scheduleRecord(stored, "schedule-deleted", "planned");
    await storeStartedSchedule(new PostgresqlDefinitionScheduleRepository(runtime), planned);
    const published = messageRecord(stored, "message-deleted", "published");
    await messages.reserve(published);
    await storeAcceptedMessage(messages, published.publicationId);
    for (const id of ["planned", "published"]) await confirmed.confirm(confirmedPublication(id, stored), null, { person: "anna" });
    await confirmed.reserveDirect(directReservation("direct", stored));
    const note = async (id: string, set: string) =>
      await runtime.query({ text: `UPDATE bpmn_platform.confirmed_process_instances SET ${set} WHERE process_instance_id = $1`, values: [Buffer.from(id)] });
    const deletion = { deletedAtEpochMs: Date.UTC(2027, 4, 3), days: 90 };
    const deleted = `state = 'deleted', operate_pending = false, work_pending = false, deleted_at_epoch_ms = ${String(deletion.deletedAtEpochMs)}, deleted_after_days = 90`;
    for (const refused of [
      "state = 'deleted', operate_pending = false, work_pending = false", "deleted_at_epoch_ms = 1, deleted_after_days = 90",
      "state = 'deleted', deleted_at_epoch_ms = 1, deleted_after_days = 90",
    ]) await assert.rejects(note("planned", refused), { code: "23514" });
    await assert.rejects(note("direct", "direct_intent_json = NULL, direct_start_command = NULL"), { code: "23514" });
    for (const id of ["planned", "published", "direct"]) await note(id, deleted);
    await note("direct", "direct_intent_json = NULL, direct_start_command = NULL");
    await note("published", "starter_kind = NULL, started_by = NULL");

    for (const family of [DefinitionsRecoveryFamily.ConfirmedRegistration, DefinitionsRecoveryFamily.DirectStart, DefinitionsRecoveryFamily.Schedule]) {
      assert.deepEqual(await decoded(source, family), [], family);
    }
    const ids = ["planned", "published", "direct", "unknown"];
    assert.deepEqual(await confirmed.recordedInstances(ids), { recorded: new Set(ids.slice(0, 3)), open: new Set() });
    assert.deepEqual(await confirmed.startersOf(ids, (error) => { throw error; }), new Map());
    for (const list of [confirmed.listConfirmed.bind(confirmed), confirmed.listForReconciliation.bind(confirmed)]) assert.deepEqual(await list((error) => { throw error; }), []);
    for (const id of ids.slice(0, 3)) assert.deepEqual([(await confirmed.get(id))?.state, (await confirmed.get(id))?.deletion], ["deleted", deletion]);
    const again = async (id: string) => await confirmed.confirm(confirmedPublication(id, stored));
    for (const id of ids.slice(0, 3)) assert.deepEqual([(await again(id)).inserted, (await again(id)).record.state], [false, "deleted"]);
    const { rows } = await runtime.query({ text: "SELECT process_instance_id, deleted_at_epoch_ms::text, deleted_after_days FROM bpmn_platform.confirmed_process_instances WHERE state = 'deleted' ORDER BY process_instance_id" });
    assert.deepEqual(rows.map((row) => [Buffer.from(row.process_instance_id as Uint8Array).toString(), row.deleted_at_epoch_ms, row.deleted_after_days]),
      ["direct", "planned", "published"].map((id) => [id, String(deletion.deletedAtEpochMs), 90]));
  });

  test("discovers a process once while any of its versions has no recorded engine answer", async () => {
    await resetDatabase(runtime);
    const first = await seedDefinition(runtime, artifacts);
    const second = await seedDefinition(runtime, artifacts);
    assert.deepEqual([first.version, second.version], [1, 2]);
    const definitions = new PostgresqlDefinitionRepository(runtime);
    const source = new PostgresqlDefinitionsRecoveryCandidateSource(runtime);

    assert.deepEqual(await decoded(source, DefinitionsRecoveryFamily.EngineRegistration), [first.processId]);
    await definitions.recordEngineRegistration(first, { state: "registered" });
    assert.deepEqual(await decoded(source, DefinitionsRecoveryFamily.EngineRegistration), [first.processId]);
    await definitions.recordEngineRegistration(second, { state: "refused", code: "definition-host-unsupported" });
    assert.deepEqual(await decoded(source, DefinitionsRecoveryFamily.EngineRegistration), []);
  });
}

async function decoded(
  source: PostgresqlDefinitionsRecoveryCandidateSource,
  family: typeof DefinitionsRecoveryFamily[keyof typeof DefinitionsRecoveryFamily],
  limit = 100,
) {
  return (await source.listCandidateKeys(family, limit)).map((key) => {
    const candidate = decodeDefinitionsRecoveryCandidateKey(family, key);
    switch (candidate.family) {
      case DefinitionsRecoveryFamily.EngineRegistration:
      case DefinitionsRecoveryFamily.TimerStart:
        return candidate.processId;
      case DefinitionsRecoveryFamily.ConfirmedRegistration:
      case DefinitionsRecoveryFamily.DirectStart:
        return candidate.processInstanceId;
      case DefinitionsRecoveryFamily.Schedule:
        return candidate.reference;
      case DefinitionsRecoveryFamily.MessageStart:
        return candidate.publicationId;
      case DefinitionsRecoveryFamily.HistoryDays:
        return candidate.reference;
      default:
        return assertNever(candidate);
    }
  });
}

async function seedDefinition(
  runtime: PostgresqlRuntime,
  artifacts: PostgresqlExactArtifactStore,
): Promise<DefinitionMetadata> {
  const bytes = new TextEncoder().encode("recovery candidate definition");
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  await artifacts.put({ sha256, bytes });
  return await new PostgresqlDefinitionRepository(runtime).allocateNext({
    processId: "Process\u0000Recovery",
    source: {
      kind: "bpmnSource",
      id: "recovery\u0000definition.bpmn",
      sha256,
      byteLength: bytes.byteLength,
      declaredEncoding: null,
      decodedAs: "UTF-8",
    },
    semanticProfile: "recovery-profile",
    startCapabilities: {
      timerStarts: [{ startEventId: "TimerStart", durationMs: 1_000 }],
      messageStarts: [{
        startEventId: "MessageStart",
        channel: {
          kind: "operationMessage",
          interfaceId: "Orders",
          interfaceOperationId: "Submit",
          messageId: "Order",
        },
      }],
    },
    sourceOverlay: null,
  }, null, []);
}

function confirmedPublication(processInstanceId: string, definition: DefinitionMetadata) {
  return {
    instance: {
      processInstanceId,
      definition: structuredClone(definition),
    },
    locator: `locator:${processInstanceId}`,
  };
}

function directReservation(processInstanceId: string, definition: DefinitionMetadata) {
  return {
    ...confirmedPublication(processInstanceId, definition),
    intent: {
      protocol: "bpmn-direct-start-v1",
      intentSha256: "d".repeat(64),
    },
    startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
  };
}

function scheduleRecord(
  definition: DefinitionMetadata,
  scheduleId: string,
  processInstanceId: string,
): NewDefinitionScheduleRecord {
  return {
    reference: { processId: definition.processId, version: definition.version, scheduleId },
    definition: structuredClone(definition),
    timerStart: { startEventId: "TimerStart", durationMs: 1_000 },
    dueAt: "2026-08-17T10:00:01.000Z",
    identity: {
      processInstanceId,
      hostScheduleId: `host:${scheduleId}`,
    },
  };
}

async function storeStartedSchedule(
  repository: PostgresqlDefinitionScheduleRepository,
  record: NewDefinitionScheduleRecord,
): Promise<void> {
  await repository.reserve(record);
  await repository.compareAndSet(await judgedIn("creating", repository.get(record.reference)), { state: "creatingHost" });
  await repository.compareAndSet(
    await judgedIn("creatingHost", repository.get(record.reference)),
    { state: "started", processLocator: `bpmn-process-work-v1:execution%3A${record.reference.scheduleId}` },
  );
  await repository.compareAndSet(
    await judgedIn("started", repository.get(record.reference)),
    { state: "started", cleanupComplete: true },
  );
}

function messageRecord(
  definition: DefinitionMetadata,
  publicationId: string,
  processInstanceId: string,
): NewMessageStartPublicationRecord {
  const messageStart = definition.startCapabilities.messageStarts[0];
  assert(messageStart !== undefined);
  return {
    publicationId,
    definition: structuredClone(definition),
    messageStart: structuredClone(messageStart),
    identity: {
      processInstanceId,
      commandId: `command:${publicationId}`,
      workflowId: `workflow:${publicationId}`,
    },
    intent: { protocol: "message-start-v1", intentSha256: "c".repeat(64) },
  };
}

async function storeAcceptedMessage(
  repository: PostgresqlMessageStartPublicationRepository,
  publicationId: string,
): Promise<void> {
  await repository.compareAndSet(
    await judgedIn(MessageStartPublicationState.Reserved, repository.get(publicationId)),
    MessageStartPublicationState.Starting,
  );
  await repository.compareAndSet(
    await judgedIn(MessageStartPublicationState.Starting, repository.get(publicationId)),
    MessageStartPublicationState.Accepted,
  );
}

async function resetDatabase(runtime: PostgresqlRuntime): Promise<void> {
  await runtime.query({
    text: `
      TRUNCATE
        bpmn_platform.message_start_publications,
        bpmn_platform.definition_schedules,
        bpmn_platform.confirmed_process_instances,
        bpmn_platform.definition_diagram_presentations,
        bpmn_platform.definition_engine_registrations,
        bpmn_platform.definition_engine_deployments,
        bpmn_platform.definition_decision_files,
        bpmn_platform.definition_history_days,
        bpmn_platform.definition_reached_processes,
        bpmn_platform.definition_newest_processes,
        bpmn_platform.definition_processes,
        bpmn_platform.definition_timer_start_marks,
        bpmn_platform.definition_starts_by_hand,
        bpmn_platform.definition_timer_starts,
        bpmn_platform.definition_versions,
        bpmn_platform.definition_version_heads,
        bpmn_platform.exact_artifacts
    `,
  });
}

function createTestRuntime(connectionString: string): PostgresqlRuntime {
  return createPostgresqlRuntime({
    connectionString,
    applicationName: "definitions-recovery-candidates",
    maxConnections: 4,
    connectionTimeoutMs: 2_000,
    idleTimeoutMs: 2_000,
    queryTimeoutMs: 4_000,
    statementTimeoutMs: 4_000,
    lockTimeoutMs: 2_000,
    idleInTransactionSessionTimeoutMs: 4_000,
  });
}

function compareUtf8(left: string, right: string): number {
  return Buffer.compare(Buffer.from(left, "utf8"), Buffer.from(right, "utf8"));
}

function compareSchedule(
  left: DefinitionScheduleReference,
  right: DefinitionScheduleReference,
): number {
  return compareUtf8(left.processId, right.processId) ||
    left.version - right.version ||
    compareUtf8(left.scheduleId, right.scheduleId);
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported test recovery candidate: ${String(value)}`);
}
