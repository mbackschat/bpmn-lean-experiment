import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import {
  ConfirmedProcessInstanceState,
  decodeDefinitionsRecoveryCandidateKey,
  DefinitionScheduleState,
  DefinitionsRecoveryFamily,
  encodeDefinitionsRecoveryCandidateKey,
  MessageStartPublicationService,
  MessageStartPublicationState,
  PostgresqlConfirmedProcessInstanceRepository,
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
import { testDeployment } from "./support/direct-start-host.ts";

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
      assert.equal((await publications.compareAndSet(id, "reserved", "starting"))?.publicationId, id);
      assert.equal((await schedules.compareAndSet(scheduleReference(id), "creating", { state: "creatingHost" }))?.reference.scheduleId, id);
      assert.equal((await instances.compareAndSetState(id, "reserved", "starting"))?.instance.processInstanceId, id);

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
  await schedules.compareAndSet(scheduleReference("asked"), "creating", { state: "creatingHost" });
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
    () => schedules.compareAndSet(scheduleReference("asked"), "creating", { state: "creatingHost" }),
    () => schedules.markCleanupComplete(scheduleReference("asked"), "creating"),
    () => instances.get("asked"),
    () => instances.reserveDirect(instance("asked")),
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

  await assert.rejects(publications.compareAndSet("asked", "reserved", "starting"));
  await assert.rejects(instances.compareAndSetState("asked", "reserved", "starting"));
});

test("a start of the local platform reports each open row whose identity cannot be read and recovers its sibling", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-unreadable-"));
  const databaseFile = join(root, "definitions.sqlite");
  const publications = new SqliteMessageStartPublicationRepository(databaseFile);
  const schedules = new SqliteDefinitionScheduleRepository(databaseFile);
  const database = new DatabaseSync(databaseFile);
  try {
    for (const id of ["a", "b"]) {
      await publications.reserve(publication(id));
      await schedules.reserve(schedule(id));
    }
    database.exec("UPDATE message_start_publications SET publication_id = '' WHERE publication_id = 'a'");
    database.exec("UPDATE definition_schedules SET schedule_id = '' WHERE schedule_id = 'a'");

    const reported: unknown[] = [];
    await publicationService(publications, []).reconcileAll({ reportFailure: (error) => reported.push(error) });
    assert.match(String(reported), /^TypeError: SQLite publication row has invalid publication_id$/u);
    assert.equal((await publications.get("b"))?.state, MessageStartPublicationState.Accepted);

    reported.length = 0;
    assert.deepEqual(await schedules.listForReconciliation((error) => reported.push(error)), [scheduleReference("b")]);
    assert.match(String(reported), /^TypeError: SQLite schedule row has invalid schedule_id$/u);
  } finally {
    database.close();
    publications.close();
    schedules.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("the shared store reports each open row whose identity cannot be read and lists its sibling", async () => {
  const stored = new ByteKeyedPostgresql();
  const { publications, schedules } = overPostgresql(stored.runtime);
  for (const id of ["a", "b"]) {
    await publications.reserve(publication(id));
    await schedules.reserve(schedule(id));
  }
  for (const [table, column] of [["message_start_publications", "publication_id"], ["definition_schedules", "schedule_id"]] as const) {
    stored.rows(table)[0]![column] = Uint8Array.of(0xff);
  }
  const reported: unknown[] = [];
  const report = (error: unknown) => reported.push(error);
  assert.deepEqual(await publications.listForReconciliation(report), ["b"]);
  assert.deepEqual(await schedules.listForReconciliation(report), [scheduleReference("b")]);
  assert.equal(reported.length, 2);
});

test("a start that another process rewrote meanwhile is not accepted on the dispatch's answer", async () => {
  const stored = new ByteKeyedPostgresql();
  const { publications } = overPostgresql(stored.runtime);
  await publications.reserve(publication("a"));
  const service = publicationService(publications, [], async () => {
    const row = stored.rows("message_start_publications")[0]!;
    row.state = "indeterminate";
    row.intent_sha256 = "9".repeat(64);
  });
  assert.equal((await service.get("a"))?.status, "indeterminate");
});

function readerDependencies(started: string[], sent: () => Promise<void> = async () => undefined) {
  return {
    artifacts: { put: async () => ({ status: "stored" as const }), get: async () => new Uint8Array(messageDefinition.source.byteLength) },
    definitions: {
      allocateNext: async () => { throw new Error("deployment is outside this test"); },
      listLatest: async () => [], listVersions: async () => [],
      get: async (reference: Readonly<{ processId: string; version: number }>) => ({ ...messageDefinition, ...reference }),
    },
    host: {
      prepare: async () => ({ status: "admitted" as const, intent: { protocol: "message-start-v1", intentSha256: "1".repeat(64) } }),
      deployment: async () => testDeployment,
      start: async ({ workflowId }: Readonly<{ workflowId: string }>) => {
        started.push(workflowId);
        await sent();
        return { status: "started" as const };
      },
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
    ...readerDependencies(started, sent), publications, identities: publicationIdentities,
    confirmedInstances: { publishConfirmed: async () => undefined, isConfirmed: async () => true } as never,
    locators: { canonicalLocator: (id) => `locator:${id}` },
  });
}
