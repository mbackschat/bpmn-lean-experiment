import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis, withoutPerson } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { LeaseMutationResult, RecoveryHandlerOutcomeKind, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";
import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstancePublicationService,
  ConfirmedProcessInstanceState,
  decodeDefinitionsRecoveryCandidateKey,
  DefinitionScheduleIntegrityError,
  DefinitionScheduleService,
  DefinitionScheduleState,
  DefinitionsRecoveryFamily,
  encodeDefinitionsRecoveryCandidateKey,
  MessageStartPublicationService,
  MessageStartPublicationState,
  PostgresqlConfirmedProcessInstanceRepository,
  PostgresqlDefinitionScheduleRecoveryStep,
  PostgresqlDefinitionScheduleRepository,
  PostgresqlDefinitionsRecoveryCandidateSource,
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlMessageStartPublicationRepository,
  PostgresqlMessageStartRecoveryStep,
  SqliteConfirmedProcessInstanceRepository,
  SqliteDefinitionScheduleRepository,
  SqliteMessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";
import type {
  ConfirmedProcessInstanceRepository,
  DefinitionMetadata,
  DefinitionScheduleRepository,
  MessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";

import { ByteKeyedPostgresql } from "./support/byte-keyed-postgresql.ts";
import { judgedIn } from "./support/judged-row.ts";

const mark = "\uFEFF";
/** Each beside `x`, which is what is left of the first when a decoder takes U+FEFF for a byte order mark. */
const identities = [["first", `${mark}x`], ["in the middle", `x${mark}y`], ["alone", mark]] as const;

const messageStart = {
  startEventId: "MessageStart",
  channel: { kind: "operationMessage", interfaceId: "Orders", interfaceOperationId: "SubmitOrder", messageId: "OrderSubmitted" },
} as const;

const definition = (starts: Partial<DefinitionMetadata["startCapabilities"]> = {}): DefinitionMetadata => ({
  processId: "Process", version: 1,
  source: { kind: "bpmnSource", id: "source", sha256: "a".repeat(64), byteLength: 22, declaredEncoding: null, decodedAs: "UTF-8" },
  semanticProfile: "profile",
  startCapabilities: { messageStarts: [], timerStarts: [], ...starts },
  sourceOverlay: null,
});
const messageDefinition = definition({ messageStarts: [messageStart] });
const timerStart = { startEventId: "TimerStart", durationMs: 1_000 };

const publicationIdentities = {
  processInstanceId: (id: string) => `instance:${id}`,
  commandId: (id: string) => `command:${id}`,
  workflowId: (id: string) => `workflow:${id}`,
};
const publication = (publicationId: string) => ({
  publicationId, definition: messageDefinition, messageStart,
  identity: {
    processInstanceId: `instance:${publicationId}`,
    commandId: `command:${publicationId}`,
    workflowId: `workflow:instance:${publicationId}`,
  },
  intent: { protocol: "message-start-v1", intentSha256: "1".repeat(64) },
});
const scheduleReference = (scheduleId: string) => ({ processId: "Process", version: 1, scheduleId });
const schedule = (scheduleId: string) => ({
  reference: scheduleReference(scheduleId),
  definition: definition({ timerStarts: [timerStart] }), timerStart, dueAt: "2026-08-17T12:00:01.000Z",
  identity: { processInstanceId: `instance:${scheduleId}`, hostScheduleId: `host:${scheduleId}` },
});
const instance = (processInstanceId: string) => ({
  instance: { processInstanceId, definition: messageDefinition },
  locator: `locator:${processInstanceId}`,
  intent: { protocol: "direct-start-v1", intentSha256: "2".repeat(64) },
  startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
});

type Stores = Readonly<{
  publications: MessageStartPublicationRepository;
  schedules: DefinitionScheduleRepository;
  instances: ConfirmedProcessInstanceRepository;
}>;

const overPostgresql = (runtime: PostgresqlRuntime): Stores => ({
  publications: new PostgresqlMessageStartPublicationRepository(runtime),
  schedules: new PostgresqlDefinitionScheduleRepository(runtime),
  instances: new PostgresqlConfirmedProcessInstanceRepository(runtime),
});

const stores: ReadonlyArray<readonly [string, () => Stores]> = [
  ["PostgreSQL", () => overPostgresql(new ByteKeyedPostgresql().runtime)],
  ["SQLite", () => ({
    publications: new SqliteMessageStartPublicationRepository(":memory:"),
    schedules: new SqliteDefinitionScheduleRepository(":memory:"),
    instances: new SqliteConfirmedProcessInstanceRepository(":memory:"),
  })],
];

for (const [store, open] of stores) {
  for (const [place, id] of identities) {
    test(`${store} keeps an identity with U+FEFF ${place} apart from its neighbour`, async () => {
      const { publications, schedules, instances } = open();
      for (const each of ["x", id]) {
        assert.equal((await publications.reserve(publication(each))).record.publicationId, each);
        assert.equal((await schedules.reserve(schedule(each))).record.reference.scheduleId, each);
        assert.equal((await instances.reserveDirect(instance(each))).record.instance.processInstanceId, each);
      }
      assert.equal((await publications.compareAndSet(await judgedIn("reserved", publications.get(id)), "starting"))?.publicationId, id);
      assert.equal((await schedules.compareAndSet(
        await judgedIn("creating", schedules.get(scheduleReference(id))),
        { state: "creatingHost" },
      ))?.reference.scheduleId, id);
      assert.equal((await instances.compareAndSetState(await judgedIn("reserved", instances.get(id)), "starting"))?.instance.processInstanceId, id);

      assert.deepEqual(await publications.get(id), { ...publication(id), state: MessageStartPublicationState.Starting });
      assert.equal((await schedules.get(scheduleReference(id)))?.state, DefinitionScheduleState.CreatingHost);
      assert.deepEqual((await schedules.get(scheduleReference(id)))?.identity, schedule(id).identity);
      assert.equal((await instances.get(id))?.locator, `locator:${id}`);

      assert.equal((await publications.get("x"))?.state, MessageStartPublicationState.Reserved);
      assert.equal((await schedules.get(scheduleReference("x")))?.state, DefinitionScheduleState.Creating);
      assert.equal((await instances.get("x"))?.state, ConfirmedProcessInstanceState.Reserved);
    });
  }
}

for (const [place, id] of identities) {
  test(`a recovery candidate keeps an identity with U+FEFF ${place}`, async () => {
    const candidates = [
      [{ family: DefinitionsRecoveryFamily.MessageStart, publicationId: id }, { publication_id: Buffer.from(id) }],
      [{ family: DefinitionsRecoveryFamily.DirectStart, processInstanceId: id }, { process_instance_id: Buffer.from(id) }],
      [{ family: DefinitionsRecoveryFamily.Schedule, reference: scheduleReference(id) },
        { process_id: Buffer.from("Process"), version: 1, schedule_id: Buffer.from(id) }],
    ] as const;
    for (const [candidate, row] of candidates) {
      const source = new PostgresqlDefinitionsRecoveryCandidateSource({
        query: async () => ({ rowCount: 1, rows: [{ ...row, wrapped: false }] }),
      } as never);
      const [key] = await source.listCandidateKeys(candidate.family, 10);
      assert(key !== undefined);
      assert.deepEqual(decodeDefinitionsRecoveryCandidateKey(candidate.family, key), candidate);
    }
  });
}

test("a publication beside one that differs by a leading U+FEFF is sent under its own identity", async () => {
  const { publications } = overPostgresql(new ByteKeyedPostgresql().runtime);
  const started: string[] = [];
  const service = publicationService(publications, started);
  const request = { definition: { processId: "Process", version: 1 }, messageStart };
  await service.put("x", request);
  const answer = await service.put(`${mark}x`, { ...request, definition: { processId: "Process", version: 2 } });
  assert.equal(answer.publication.publicationId, `${mark}x`);
  assert.equal(answer.publication.definition.version, 2);
  assert.deepEqual(started, ["workflow:instance:x", `workflow:instance:${mark}x`]);
});

test("a store that answers with another identity's row has nothing written, followed or answered from it", async () => {
  const stored = new ByteKeyedPostgresql();
  const { publications, schedules, instances } = overPostgresql(stored.runtime);
  for (const id of ["asked", "other"]) {
    await publications.reserve(publication(id));
    await schedules.reserve(schedule(id));
    await instances.reserveDirect(instance(id));
  }
  await schedules.compareAndSet(await judgedIn("creating", schedules.get(scheduleReference("asked"))), { state: "creatingHost" });
  const judged = {
    publication: await judgedIn("reserved", publications.get("asked")),
    schedule: await judgedIn("creatingHost", schedules.get(scheduleReference("asked"))),
    instance: await judgedIn("reserved", instances.get("asked")),
  };
  const table = (row: PostgresqlRow) => "publication_id" in row
    ? "message_start_publications"
    : "schedule_id" in row ? "definition_schedules" : "confirmed_process_instances";
  stored.misdirect = (row) => stored.rows(table(row))[1] ?? row;
  stored.writes.length = 0;

  const reads: ReadonlyArray<() => Promise<unknown>> = [
    () => publications.get("asked"),
    () => publications.reserve(publication("asked")),
    () => schedules.get(scheduleReference("asked")),
    () => schedules.reserve(schedule("asked")),
    () => schedules.requestCancellation(scheduleReference("asked")),
    () => schedules.compareAndSet(judged.schedule, { state: "scheduled" }),
    () => instances.get("asked"),
    () => instances.reserveDirect(instance("asked")),
    () => publications.compareAndSet(judged.publication, "starting"),
    () => instances.compareAndSetState(judged.instance, "starting"),
    () => instances.acknowledge(judged.instance, "work"),
  ];
  for (const read of reads) await assert.rejects(read(), /another \w+'s row|failed integrity validation/u, String(read));

  const started: string[] = [];
  const service = publicationService(publications, started);
  await assert.rejects(service.get("asked"));
  await assert.rejects(service.reconcilePublication("asked"));
  const recovery = new PostgresqlMessageStartRecoveryStep({
    runtime: stored.runtime, ...readerDependencies(started), identities: publicationIdentities,
    locators: { canonicalLocator: (id) => `locator:${id}` },
  });
  const step = await recovery.prepare(encodeDefinitionsRecoveryCandidateKey({
    family: DefinitionsRecoveryFamily.MessageStart, publicationId: "asked",
  }));
  assert.equal(step.kind, PostgresqlDefinitionsRecoveryStepKind.Fail);
  assert.deepEqual([started, stored.writes], [[], []]);
});

test("a start of the local platform reports each open row whose identity cannot be read and recovers its sibling", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-unreadable-"));
  const databaseFile = join(root, "definitions.sqlite");
  const publications = new SqliteMessageStartPublicationRepository(databaseFile);
  const schedules = new SqliteDefinitionScheduleRepository(databaseFile);
  const instances = new SqliteConfirmedProcessInstanceRepository(databaseFile);
  const database = new DatabaseSync(databaseFile);
  try {
    for (const id of ["a", "b"]) {
      await publications.reserve(publication(id));
      await schedules.reserve(schedule(id));
      await instances.reserveDirect(instance(id));
    }
    database.exec("UPDATE confirmed_process_instances SET process_instance_id = '' WHERE process_instance_id = 'a'");
    database.exec("UPDATE message_start_publications SET publication_id = '' WHERE publication_id = 'a'");
    database.exec("UPDATE definition_schedules SET version = 9007199254740992 WHERE schedule_id = 'a'");

    const reported: unknown[] = [];
    assert.deepEqual(await schedules.listForReconciliation((error) => reported.push(error)), [scheduleReference("b")]);
    assert.match(String(reported), /^UndecodableValueError: SQLite schedule row has invalid version$/u);
    database.exec("UPDATE definition_schedules SET version = 1, schedule_id = '' WHERE schedule_id = 'a'");

    reported.length = 0;
    await publicationService(publications, []).reconcileAll({ reportFailure: (error) => reported.push(error) });
    assert.match(String(reported), /^TypeError: SQLite publication row has invalid publication_id$/u);
    assert.equal((await publications.get("b"))?.state, MessageStartPublicationState.Accepted);

    reported.length = 0;
    assert.deepEqual(await schedules.listForReconciliation((error) => reported.push(error)), [scheduleReference("b")]);
    assert.match(String(reported), /^UndecodableValueError: SQLite schedule row has invalid schedule_id$/u);

    reported.length = 0;
    assert.deepEqual(await instances.listForReconciliation((error) => reported.push(error)), ["b"]);
    assert.match(String(reported), /^UndecodableValueError: process_instance_id must be nonempty well-formed Unicode$/u);
  } finally {
    database.close();
    publications.close();
    schedules.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
});

// SQLite's text answers a replacement character for a byte that is no UTF-8: a name that finds no row, or another row.
test("a start of the local platform reports each open row whose identity is no UTF-8 and takes it for no other's", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-encoding-"));
  const databaseFile = join(root, "definitions.sqlite");
  const publications = new SqliteMessageStartPublicationRepository(databaseFile);
  const schedules = new SqliteDefinitionScheduleRepository(databaseFile);
  const instances = new SqliteConfirmedProcessInstanceRepository(databaseFile);
  const database = new DatabaseSync(databaseFile);
  const reported: unknown[] = [];
  const report = (error: unknown) => reported.push(error);
  const assertReported = (count: number) => {
    assert.deepEqual(reported.map((error) => (error as Error).name), Array(count).fill("TypeError"));
    reported.length = 0;
  };
  try {
    for (const id of ["a", "b", "c", "c\uFFFD"]) {
      await publications.reserve(publication(id));
      await schedules.reserve(schedule(id));
      await instances.reserveDirect(instance(id));
    }
    for (const [table, column] of [
      ["message_start_publications", "publication_id"],
      ["definition_schedules", "schedule_id"],
      ["confirmed_process_instances", "process_instance_id"],
    ]) {
      database.exec(`UPDATE ${table} SET ${column} = CAST(X'61FF' AS TEXT) WHERE ${column} = 'a'`);
      database.exec(`UPDATE ${table} SET ${column} = CAST(X'63FF' AS TEXT) WHERE ${column} = 'c'`);
    }
    const readable = ["b", "c\uFFFD"];

    assert.deepEqual(await publications.listForReconciliation(report), readable);
    assertReported(2);
    const started: string[] = [];
    await publicationService(publications, started).reconcileAll({ reportFailure: report });
    assertReported(2);
    assert.deepEqual(started.toSorted(), readable.map((id) => `workflow:instance:${id}`));

    assert.deepEqual(await schedules.listForReconciliation(report), readable.map(scheduleReference));
    assertReported(2);
    database.exec("UPDATE definition_schedules SET process_id = CAST(X'50FF' AS TEXT) WHERE schedule_id = 'b'");
    assert.deepEqual(await schedules.listForReconciliation(report), [scheduleReference("c\uFFFD")]);
    assertReported(3);

    assert.deepEqual(await instances.listForReconciliation(report), readable);
    assertReported(2);
    database.exec("UPDATE confirmed_process_instances SET state = 'confirmed', operate_pending = 1");
    assert.deepEqual(await instances.listConfirmed(report), readable);
    assertReported(2);
  } finally {
    database.close();
    publications.close();
    schedules.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("the shared store reports each open row whose identity cannot be read and lists its sibling", async () => {
  const stored = new ByteKeyedPostgresql();
  const { publications, schedules, instances } = overPostgresql(stored.runtime);
  for (const id of ["a", "b"]) {
    await publications.reserve(publication(id));
    await schedules.reserve(schedule(id));
    await instances.reserveDirect(instance(id));
  }
  for (const [table, column] of [
    ["message_start_publications", "publication_id"],
    ["definition_schedules", "schedule_id"],
    ["confirmed_process_instances", "process_instance_id"],
  ] as const) {
    stored.rows(table)[0]![column] = Uint8Array.of(0xff);
  }
  const reported: unknown[] = [];
  const report = (error: unknown) => reported.push(error);
  assert.deepEqual(await publications.listForReconciliation(report), ["b"]);
  assert.deepEqual(await schedules.listForReconciliation(report), [scheduleReference("b")]);
  assert.deepEqual(await instances.listForReconciliation(report), ["b"]);
  assert.deepEqual(await instances.listConfirmed(report), ["b"]);
  assert.equal(reported.length, 4);
});

for (const state of ["starting", "indeterminate"]) {
  test(`a Message start rewritten meanwhile and left ${state} is not accepted on the dispatch's answer`, async () => {
    const stored = new ByteKeyedPostgresql();
    const { publications } = overPostgresql(stored.runtime);
    await publications.reserve(publication("a"));
    const service = publicationService(publications, [], async () => {
      Object.assign(stored.rows("message_start_publications")[0]!, { state, intent_sha256: "9".repeat(64) });
    });
    assert.equal((await service.get("a"))?.status, "indeterminate");
  });

  test(`a direct start rewritten meanwhile and left ${state} is not confirmed on the dispatch's answer`, async () => {
    const stored = new ByteKeyedPostgresql();
    const { instances } = overPostgresql(stored.runtime);
    const row = () => stored.rows("confirmed_process_instances")[0]!;
    const service = new ConfirmedProcessInstancePublicationService({
      reportFailure: () => undefined,
      repository: instances,
      operate: { recordConfirmedProcessInstance: async () => assert.fail("nothing is confirmed") },
      work: { recordConfirmedProcessInstance: async () => assert.fail("nothing is confirmed") },
    });
    await assert.rejects(service.startDirect(instance("a"), {
      ready: async () => ({ status: "ready", start: async () => {
        Object.assign(row(), { state, direct_intent_json: JSON.stringify({ protocol: "direct-start-v1", intentSha256: "9".repeat(64) }) });
        return { status: "started" };
      } }),
      describe: async () => ({ status: "missing" }),
    }), ConfirmedProcessInstanceIntegrityError);
    assert.equal(row().state, state);
  });
}

test("a delivery is acknowledged for the instance that was delivered, and not for one written over it meanwhile", async () => {
  const stored = new ByteKeyedPostgresql();
  const { instances } = overPostgresql(stored.runtime);
  const row = () => stored.rows("confirmed_process_instances")[0]!;
  const service = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined,
    repository: instances,
    operate: { recordConfirmedProcessInstance: async () => { row().work_locator = Buffer.from("locator:other"); } },
    work: { recordConfirmedProcessInstance: async () => undefined },
  });
  await assert.rejects(service.publishConfirmed({ instance: instance("a").instance, locator: "locator:a" }, undefined), ConfirmedProcessInstanceIntegrityError);
  assert.deepEqual([row().operate_pending, row().work_pending], [true, true]);
});

test("a date that is free again by the time its holder is looked up is planned, and a private identity in use for good is told after a few tries", async () => {
  for (const [collisions, isPlanned] of [[1, true], [2, true], [Infinity, false]] as const) {
    const stored = new ByteKeyedPostgresql();
    let inserts = 0;
    const query: PostgresqlRuntime["query"] = async (asked) => {
      if (asked.text.includes("INSERT INTO") && (inserts += 1) <= collisions) throw Object.assign(new Error("duplicate key"), { code: "23505" });
      return await stored.runtime.query(asked);
    };
    const { schedules } = overPostgresql({ ...stored.runtime, query });
    if (isPlanned) assert.equal((await schedules.reserve(schedule("a"))).inserted, true);
    else await assert.rejects(schedules.reserve(schedule("a")), DefinitionScheduleIntegrityError);
    assert.equal(inserts, isPlanned ? collisions + 1 : 3);
  }
});

test("a Schedule rewritten while the host answered for it is asked about anew", async () => {
  const stored = new ByteKeyedPostgresql();
  const { schedules } = overPostgresql(stored.runtime);
  await schedules.reserve(schedule("a"));
  const asked: string[] = [];
  const service = new DefinitionScheduleService({
    reportFailure: () => undefined,
    ...readerDependencies([]), schedules, inPersonsTime: withoutPerson,
    host: {
      createOrCompare: async ({ hostScheduleId }: Readonly<{ hostScheduleId: string }>) => {
        asked.push(hostScheduleId);
        stored.rows("definition_schedules")[0]!.host_schedule_id = Buffer.from("host:other");
        return { phase: "pending", paused: false };
      },
    } as never,
    identities: { hostScheduleId: (reference) => `host:${reference.scheduleId}` },
    now: () => 0,
    confirmedInstances: {} as never,
    locators: { canonicalLocator: (id) => `locator:${id}` },
  });
  assert.equal((await service.get(scheduleReference("a")))?.status, "scheduled");
  assert.deepEqual(asked, ["host:a", "host:other"]);
});

test("the worker gives up a Schedule of unknown outcome with its reason", async () => {
  for (const [firingFailed, diagnosis] of [[true, FailureDiagnosis.PlannedStartFailed], [false, FailureDiagnosis.PlannedStartForgotten]] as const) {
    const stored = new ByteKeyedPostgresql();
    const { schedules } = overPostgresql(stored.runtime);
    await schedules.reserve(schedule("a"));
    await schedules.compareAndSet(await judgedIn("creating", schedules.get(scheduleReference("a"))), { state: "creatingHost" });
    const unused = async () => assert.fail("only a creation is under way");
    const step = await new PostgresqlDefinitionScheduleRecoveryStep({
      runtime: stored.runtime, artifacts: readerDependencies([]).artifacts,
      host: {
        createOrCompare: async () => ({ phase: "outcomeUnknown", evidence: "nothing is retained", firingFailed }),
        inspect: unused, pause: unused, hold: unused, delete: unused,
      },
    }).prepare(encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.Schedule, reference: scheduleReference("a") }));
    assert(step.kind === PostgresqlDefinitionsRecoveryStepKind.Fail);
    const error = step.cause?.error;
    assert(error instanceof DiagnosedFailure);
    assert.deepEqual([error.diagnosis, error.processInstanceId], [diagnosis, schedule("a").identity.processInstanceId]);
  }
});

test("the worker waits longer each time for a planned start that fires without an answer, and asks at each poll until it fires", async () => {
  const answers = [
    [{ phase: "pending", paused: false }, PostgresqlDefinitionsRecoveryStepKind.Complete],
    [{ phase: "firing", paused: false }, PostgresqlDefinitionsRecoveryStepKind.Undecided],
    [new Error("the engine is away"), PostgresqlDefinitionsRecoveryStepKind.Undecided],
  ] as const;
  const stored = new ByteKeyedPostgresql();
  const { schedules } = overPostgresql(stored.runtime);
  await schedules.reserve(schedule("a"));
  for (const state of ["creatingHost", "scheduled"] as const) {
    await schedules.compareAndSet(await judgedIn(state === "scheduled" ? "creatingHost" : "creating", schedules.get(scheduleReference("a"))), { state });
  }
  const unused = async () => assert.fail("a stored schedule is only inspected");
  for (const [answer, kind] of answers) {
    const step = await new PostgresqlDefinitionScheduleRecoveryStep({
      runtime: stored.runtime, artifacts: readerDependencies([]).artifacts,
      host: {
        inspect: async () => { if (answer instanceof Error) throw answer; return answer; },
        createOrCompare: unused, pause: unused, hold: unused, delete: unused,
      },
    }).prepare(encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.Schedule, reference: scheduleReference("a") }));
    assert.equal(step.kind, kind, answer instanceof Error ? "away" : answer.phase);
  }
});

test("the worker asks again before a planned start is due, however long its pauses have grown, and however the engine or the worker itself fails", async (context) => {
  const dueAtMs = Date.parse(schedule("a").dueAt);
  context.mock.timers.enable({ apis: ["Date"], now: dueAtMs - 120_000 });
  const stored = new ByteKeyedPostgresql();
  const { schedules } = overPostgresql(stored.runtime);
  await schedules.reserve(schedule("a"));
  await schedules.compareAndSet(await judgedIn("creating", schedules.get(scheduleReference("a"))), { state: "creatingHost" });
  const unused = async () => assert.fail("only a creation is under way");
  const itemKey = encodeDefinitionsRecoveryCandidateKey({ family: DefinitionsRecoveryFamily.Schedule, reference: scheduleReference("a") });
  const pauseAfter = async (attempt: number, createOrCompare: () => Promise<never>, leftBehind = false): Promise<number | undefined> => {
    const pauses: number[] = [];
    const step = new PostgresqlDefinitionScheduleRecoveryStep({
      runtime: stored.runtime, artifacts: readerDependencies([]).artifacts, host: { createOrCompare, inspect: unused, pause: unused, hold: unused, delete: unused },
    });
    let isTaken = false;
    await new RecoveryLoop({
      enqueueCandidates: async () => [{ itemKey, dueInMs: 0, attempts: attempt - 1 }],
      claimFirst: async ({ family, leaseToken, workerId }) => {
        if (isTaken) return null;
        isTaken = true;
        return { family, itemKey, leaseToken, workerId, leaseExpiresAtEpochMs: 1, attempt, leftBehind };
      },
      retry: async (_lease, { retryDelayMs }) => { pauses.push(retryDelayMs); return LeaseMutationResult.Applied; },
      applyWhileOwned: unused, complete: unused, fail: unused,
    }, {
      family: "definitions.schedule", workerId: Uint8Array.of(1), random: () => 0, batchSize: 1, leaseDurationMs: 30_000, itemDeadlineMs: 20, retryDelayMs: 1_000, concurrency: 1, pollingDelayMs: 250,
      createLeaseToken: () => "00000000-0000-4000-8000-000000000001", listCandidateKeys: async () => [itemKey] as never, reportFailure: () => undefined,
      neededBy: async (key) => await step.neededBy(key),
      handle: async (lease) => {
        assert.equal((await step.prepare(lease.itemKey)).kind, PostgresqlDefinitionsRecoveryStepKind.Undecided);
        return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null };
      },
    }).runOnce();
    return pauses[0];
  };
  const away = async (): Promise<never> => { throw new Error("the engine is away"); };
  const silent = async (): Promise<never> => await new Promise<never>(() => undefined);
  const notAsked = async (): Promise<never> => assert.fail("its last worker ended in the attempt");
  assert.equal(await pauseAfter(3, notAsked, true), 30_000, "failed once in an outage, then lost its worker: well before the date");
  assert.equal(await pauseAfter(8, notAsked, true), 119_980, "after a longer outage: one attempt's time before the date, not after it");
  context.mock.timers.setTime(dueAtMs - 20_000);
  assert.equal(await pauseAfter(3, notAsked, true), 19_980, "shorter than the lease where the date is nearer");
  context.mock.timers.setTime(dueAtMs - 500);
  assert.equal(await pauseAfter(3, notAsked, true), 1_000);
  context.mock.timers.setTime(dueAtMs);
  assert.equal(await pauseAfter(3, notAsked, true), 30_000, "the others get their time again once the date has passed");
  for (const engine of [away, silent]) {
    context.mock.timers.setTime(dueAtMs - 120_000);
    assert.equal(await pauseAfter(40, engine), 119_980, "one attempt's time before the date at the latest");
    assert.equal(await pauseAfter(3, engine), 4_000, "a shorter pause stays");
    context.mock.timers.setTime(dueAtMs - 1_010);
    assert.equal(await pauseAfter(40, engine), 1_000, "in the last seconds at the family's own delay");
    context.mock.timers.setTime(dueAtMs);
    assert.equal(await pauseAfter(40, engine), 300_000, "nothing hurries once the date has passed");
  }
});

test("a schedule taken away takes its recovery lease along, and one that stays keeps it", async () => {
  const stored = new ByteKeyedPostgresql();
  const { schedules } = overPostgresql(stored.runtime);
  // A lease key has at most 4,096 bytes; a longer identity is given up for good under a key made from digests.
  const tooLong = "l".repeat(5_000);
  for (const id of ["taken", "kept", tooLong]) {
    await schedules.reserve(schedule(id));
    await schedules.compareAndSet(await judgedIn("creating", schedules.get(scheduleReference(id))), { state: "creatingHost" });
    if (id === tooLong) continue;
    await stored.runtime.query({
      text: "INSERT INTO bpmn_platform.recovery_leases (family, item_key, state) VALUES ($1, $2, $3)",
      values: [DefinitionsRecoveryFamily.Schedule, encodeDefinitionsRecoveryCandidateKey({
        family: DefinitionsRecoveryFamily.Schedule, reference: scheduleReference(id),
      }), "failed"],
    });
  }
  const leased = () => stored.rows("recovery_leases").map((row) =>
    decodeDefinitionsRecoveryCandidateKey(DefinitionsRecoveryFamily.Schedule, row.item_key as Uint8Array));
  const taken = await schedules.requestCancellation(scheduleReference("taken"));
  assert(taken !== null);
  assert.equal(await schedules.remove({ ...taken, dueAt: "2026-11-09T12:00:09.000Z" }), false);
  assert.equal(leased().length, 2);
  assert.equal(await schedules.remove(taken), true);
  assert.deepEqual(leased(), [{ family: DefinitionsRecoveryFamily.Schedule, reference: scheduleReference("kept") }]);
  const long = await schedules.requestCancellation(scheduleReference(tooLong));
  assert(long !== null);
  assert.equal(await schedules.remove(long), true);
});

test("the worker records no failure against a Schedule that was rewritten while the host answered for it", async () => {
  const stored = new ByteKeyedPostgresql();
  const { schedules } = overPostgresql(stored.runtime);
  await schedules.reserve(schedule("a"));
  await schedules.compareAndSet(await judgedIn("creating", schedules.get(scheduleReference("a"))), { state: "creatingHost" });
  const unused = async () => assert.fail("only a creation is under way");
  const recovery = new PostgresqlDefinitionScheduleRecoveryStep({
    runtime: stored.runtime, artifacts: readerDependencies([]).artifacts,
    host: {
      createOrCompare: async () => {
        stored.rows("definition_schedules")[0]!.host_schedule_id = Buffer.from("host:other");
        return { phase: "integrityFailure", evidence: "another Schedule" };
      },
      inspect: unused, pause: unused, hold: unused, delete: unused,
    },
  });
  const step = await recovery.prepare(encodeDefinitionsRecoveryCandidateKey({
    family: DefinitionsRecoveryFamily.Schedule, reference: scheduleReference("a"),
  }));
  assert.equal(step.kind, PostgresqlDefinitionsRecoveryStepKind.Complete);
});

function readerDependencies(started: string[], sent: () => Promise<void> = async () => undefined) {
  return {
    artifacts: { put: async () => ({ status: "stored" as const }), get: async () => new Uint8Array(messageDefinition.source.byteLength) },
    definitions: {
      allocateNext: async () => { throw new Error("deployment is outside this test"); },
      listLatest: async () => [], decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => [],
      get: async (reference: Readonly<{ processId: string; version: number }>) => ({ ...messageDefinition, ...reference }),
    },
    host: {
      prepare: async () => ({ status: "admitted" as const, intent: { protocol: "message-start-v1", intentSha256: "1".repeat(64) } }),
      ready: async ({ workflowId }: Readonly<{ workflowId: string }>) => ({
        status: "ready" as const,
        send: async () => {
          started.push(workflowId);
          await sent();
          return { status: "started" as const };
        },
      }),
      describe: async () => ({ status: "missing" as const }),
    },
  };
}

function publicationService(
  publications: MessageStartPublicationRepository,
  started: string[],
  sent?: () => Promise<void>,
): MessageStartPublicationService {
  return new MessageStartPublicationService({
    reportFailure: () => undefined,
    ...readerDependencies(started, sent), publications, identities: publicationIdentities,
    confirmedInstances: { publishConfirmed: async () => undefined, isConfirmed: async () => true, find: async () => null } as never,
    locators: { canonicalLocator: (id) => `locator:${id}` },
  });
}
