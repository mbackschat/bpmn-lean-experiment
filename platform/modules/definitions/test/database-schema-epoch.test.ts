import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import {
  DefinitionScheduleConflictError,
  DefinitionSchemaResetRequiredError,
  SqliteConfirmedProcessInstanceRepository,
  SqliteDefinitionRepository,
  SqliteDefinitionScheduleRepository,
  SqliteDefinitionTimerStartRepository,
  SqliteMessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";
import type { PublicMessageStartCapability } from "@bpmn-lean/platform-contracts";
import type { NewDefinitionMetadata, NewDefinitionScheduleRecord } from "@bpmn-lean/platform-definitions";

test("rejects a prior-epoch database before old definition or terminal schedule decoding", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-old-"));
  const databaseFile = join(root, "definitions.sqlite");
  try {
    const legacy = new DatabaseSync(databaseFile);
    legacy.exec(`
      PRAGMA user_version = 1;
      CREATE TABLE definition_versions (
        process_id TEXT NOT NULL,
        version INTEGER NOT NULL,
        start_capabilities_json TEXT NOT NULL,
        PRIMARY KEY (process_id, version)
      ) STRICT;
      INSERT INTO definition_versions VALUES (
        'Legacy_Process', 1, '{"timerStarts":[]}'
      );
      CREATE TABLE definition_schedules (
        process_id TEXT NOT NULL,
        version INTEGER NOT NULL,
        schedule_id TEXT NOT NULL,
        start_capabilities_json TEXT NOT NULL,
        state TEXT NOT NULL,
        PRIMARY KEY (process_id, version, schedule_id)
      ) STRICT;
      INSERT INTO definition_schedules VALUES (
        'Legacy_Process', 1, 'legacy-terminal',
        '{"timerStarts":[{"startEventId":"TimerStart","durationMs":1000}]}',
        'started'
      );
    `);
    legacy.close();

    assert.throws(
      () => new SqliteConfirmedProcessInstanceRepository(databaseFile),
      (error: unknown) => error instanceof DefinitionSchemaResetRequiredError,
    );
    assert.throws(
      () => new SqliteDefinitionScheduleRepository(databaseFile),
      (error: unknown) => error instanceof DefinitionSchemaResetRequiredError,
    );
    assert.throws(
      () => new SqliteDefinitionRepository(databaseFile),
      (error: unknown) => error instanceof DefinitionSchemaResetRequiredError,
    );
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("sets one shared epoch on an empty database before either repository creates tables", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-fresh-"));
  const databaseFile = join(root, "definitions.sqlite");
  try {
    const schedules = new SqliteDefinitionScheduleRepository(databaseFile);
    schedules.close();
    const definitions = new SqliteDefinitionRepository(databaseFile);
    definitions.close();
    const confirmed = new SqliteConfirmedProcessInstanceRepository(databaseFile);
    confirmed.close();

    const database = new DatabaseSync(databaseFile, { readOnly: true });
    try {
      const row = database.prepare("PRAGMA user_version").get();
      assert.equal(row?.user_version, 16);
    } finally {
      database.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("migrates the exact epoch-3 confirmed-instance table with canonical legacy commands", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-three-"));
  const databaseFile = join(root, "definitions.sqlite");
  const publicInstance = (processInstanceId: string) => JSON.stringify({
    processInstanceId,
    definition: {
      processId: "Legacy_Process",
      version: 1,
      source: {
        kind: "bpmnSource",
        id: "legacy.bpmn",
        sha256: "a".repeat(64),
        byteLength: 42,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      semanticProfile: "legacy-profile",
      startCapabilities: { messageStarts: [], timerStarts: [] },
    },
  });
  try {
    const legacy = new DatabaseSync(databaseFile);
    legacy.exec(`
      PRAGMA user_version = 3;
      CREATE TABLE confirmed_process_instances (
        process_instance_id TEXT PRIMARY KEY NOT NULL,
        public_instance_json TEXT NOT NULL CHECK (length(public_instance_json) > 0),
        work_locator TEXT NOT NULL CHECK (length(work_locator) > 0),
        direct_intent_json TEXT,
        state TEXT NOT NULL CHECK (
          state IN ('reserved', 'starting', 'indeterminate', 'confirmed', 'integrityFailure')
        ),
        operate_pending INTEGER NOT NULL CHECK (operate_pending IN (0, 1)),
        work_pending INTEGER NOT NULL CHECK (work_pending IN (0, 1)),
        CHECK (
          (state = 'confirmed') OR (operate_pending = 0 AND work_pending = 0)
        )
      ) STRICT;
    `);
    const insert = legacy.prepare(`
      INSERT INTO confirmed_process_instances VALUES (?, ?, ?, ?, ?, ?, ?)
    `);
    insert.run(
      "legacy-direct",
      publicInstance("legacy-direct"),
      "legacy-direct-locator",
      JSON.stringify({
        protocol: "bpmn-direct-start-v1",
        intentSha256: "b".repeat(64),
      }),
      "reserved",
      0,
      0,
    );
    insert.run(
      "legacy-confirmed",
      publicInstance("legacy-confirmed"),
      "legacy-confirmed-locator",
      null,
      "confirmed",
      1,
      1,
    );
    legacy.close();

    const repository = new SqliteConfirmedProcessInstanceRepository(databaseFile);
    const direct = await repository.get("legacy-direct");
    const confirmed = await repository.get("legacy-confirmed");
    repository.close();

    assert.deepEqual(
      Array.from(Reflect.get(direct!, "startCommandBytes") as Uint8Array),
      Array.from(new TextEncoder().encode('{"initialVariables":[]}')),
    );
    assert.equal(Reflect.get(confirmed!, "startCommandBytes"), null);
    const migrated = new DatabaseSync(databaseFile, { readOnly: true });
    try {
      assert.equal(migrated.prepare("PRAGMA user_version").get()?.user_version, 16);
    } finally {
      migrated.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("opens an epoch-8 store, whose versions list no DMN files, and keeps those of later ones", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-eight-"));
  const databaseFile = join(root, "definitions.sqlite");
  const metadata: NewDefinitionMetadata = { processId: "Process", semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
    source: { kind: "bpmnSource", id: "process.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" } };
  const file = { name: "rate.dmn", sha256: "b".repeat(64), byteLength: 2, decisions: ["rate"] };
  try {
    const earlier = new SqliteDefinitionRepository(databaseFile);
    const first = await earlier.allocateNext(metadata, null, []);
    earlier.close();
    const prior = new DatabaseSync(databaseFile);
    prior.exec("DROP TABLE definition_decision_files; DROP TABLE definition_timer_starts; PRAGMA user_version = 8");
    prior.close();
    const definitions = new SqliteDefinitionRepository(databaseFile);
    try {
      assert.deepEqual([await definitions.get(first), await definitions.decisionFiles(first)], [first, []]);
      assert.deepEqual(await definitions.decisionFiles(await definitions.allocateNext(metadata, null, [file])), [file]);
    } finally {
      definitions.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("gives every version of an epoch-9 store that has a Timer start and was not replaced a held timer", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-nine-"));
  const databaseFile = join(root, "definitions.sqlite");
  const version = (processId: string, durationMs: number | null): NewDefinitionMetadata => ({
    processId, semanticProfile: "profile", sourceOverlay: null,
    startCapabilities: { messageStarts: [], timerStarts: durationMs === null ? [] : [{ startEventId: "S", durationMs }] },
    source: { kind: "bpmnSource", id: "process.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
  });
  try {
    const earlier = new SqliteDefinitionRepository(databaseFile);
    for (const [processId, durationMs, state] of [["A", 1, "registered"], ["A", 1, "registered"], ["A", 1, null], ["B", null, "registered"], ["C", 1, null], ["D", 1, "refused"]] as const) {
      const stored = await earlier.allocateNext(version(processId, durationMs), null, []);
      if (state !== null) await earlier.recordEngineRegistration(stored, state === "refused" ? { state, code: "test.refused" } : { state });
    }
    earlier.close();
    const prior = new DatabaseSync(databaseFile);
    prior.exec("DROP TABLE definition_timer_starts; PRAGMA user_version = 9");
    prior.close();
    new SqliteDefinitionRepository(databaseFile).close();
    const timers = new SqliteDefinitionTimerStartRepository(databaseFile);
    try {
      const stored = await timers.list(100);
      assert.deepEqual(stored.map(({ reference }) => `${reference.processId}/${reference.version}`), ["A/2", "A/3", "C/1"]);
      for (const { wanted, setBy, confirmed, beginsHeld, startEventId, schedule } of stored) {
        assert.deepEqual([wanted, setBy, confirmed, beginsHeld, startEventId, schedule], ["held", "update", false, true, "S", null]);
      }
    } finally {
      timers.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("opens an epoch-10 store, whose Message starts had no business key, and keeps the keys of later ones", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-ten-"));
  const databaseFile = join(root, "definitions.sqlite");
  const start = (id: string) => ({
    publicationId: id, messageStart: { startEventId: "S", channel: { kind: "operationMessage" as const, interfaceId: "I", interfaceOperationId: "O", messageId: "M" } },
    definition: { processId: "Process", version: 1, semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
      source: { kind: "bpmnSource" as const, id: "process.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" as const } },
    identity: { processInstanceId: `instance:${id}`, commandId: `command:${id}`, workflowId: `workflow:${id}` }, intent: { protocol: "message-start", intentSha256: "b".repeat(64) },
  });
  try {
    const earlier = new SqliteMessageStartPublicationRepository(databaseFile);
    const { record: kept } = await earlier.reserve(start("kept"));
    earlier.close();
    const prior = new DatabaseSync(databaseFile);
    prior.exec("ALTER TABLE message_start_publications DROP COLUMN business_key; PRAGMA user_version = 10");
    prior.close();
    const publications = new SqliteMessageStartPublicationRepository(databaseFile);
    try {
      assert.deepEqual(await publications.get("kept"), kept);
      assert.equal((await publications.reserve({ ...start("later"), businessKey: "4711" })).record.businessKey, "4711");
    } finally {
      publications.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("opens an epoch-11 store, whose versions tell no calls, and keeps those of later ones", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-eleven-"));
  const databaseFile = join(root, "definitions.sqlite");
  const metadata: NewDefinitionMetadata = { processId: "Order", semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
    source: { kind: "bpmnSource", id: "order.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" } };
  try {
    new SqliteMessageStartPublicationRepository(databaseFile).close();
    const earlier = new SqliteDefinitionRepository(databaseFile);
    const first = await earlier.allocateNext(metadata, null, []);
    earlier.close();
    const prior = new DatabaseSync(databaseFile);
    prior.exec("DROP TABLE definition_reached_processes; DROP TABLE definition_newest_processes; DROP TABLE definition_processes; PRAGMA user_version = 11");
    prior.close();
    const definitions = new SqliteDefinitionRepository(databaseFile);
    try {
      assert.deepEqual(await definitions.get(first), first);
      await definitions.recordEngineRegistration(first, { state: "registered" });
      assert.deepEqual(await definitions.pendingProcesses(), []);
      await definitions.allocateNext(metadata, null, [], 0, undefined, { declared: ["Order"], called: ["Check"] });
      assert.deepEqual(await definitions.pendingProcesses(), [{ processId: "Order", version: 2, declared: ["Order"], called: ["Check"], refusal: null }]);
    } finally {
      definitions.close();
    }
    // An earlier version of the platform would store versions without their calls into it.
    const now = new DatabaseSync(databaseFile);
    assert.equal(now.prepare("PRAGMA user_version").get()?.user_version, 16);
    now.close();
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

/** A table as it was before its starts told who began them, and that of the Message starts, if `keyless`, before it had a business key. */
function earlierTable(sql: string, keyless: boolean): string {
  const starterless = sql.replace(/\s*(?:starter_kind|started_by) TEXT CHECK [^\n]*,(?=\n)/gu, "").replace(/,\s*CHECK \(\(starter_kind [^\n]*/u, "");
  assert.doesNotMatch(starterless, /starter/u);
  if (!keyless) return starterless;
  const earlier = starterless.replace(/\s*business_key TEXT CHECK [^\n]*,(?=\n)/u, "");
  assert.doesNotMatch(earlier, /business_key/u);
  return earlier;
}

for (const epoch of [6, 7]) test(`keeps every start of an epoch-${String(epoch)} store, lets one end as one whose address another holds, and takes one up`, async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-six-"));
  const databaseFile = join(root, "definitions.sqlite");
  const tables = ["confirmed_process_instances", "message_start_publications"] as const;
  try {
    new SqliteConfirmedProcessInstanceRepository(databaseFile).close();
    new SqliteMessageStartPublicationRepository(databaseFile).close();
    const prior = new DatabaseSync(databaseFile);
    for (const table of tables) {
      const { sql } = prior.prepare("SELECT sql FROM sqlite_schema WHERE name = ?").get(table) as { sql: string };
      assert.ok(sql.includes(", 'addressTaken'"));
      const keyless = earlierTable(sql, true);
      const commandBound = keyless.replace("(direct_start_command IS NULL AND", "(direct_intent_json IS NULL AND direct_start_command IS NULL AND");
      assert.equal(commandBound === keyless, table !== "confirmed_process_instances");
      prior.exec(`DROP TABLE ${table}; ${epoch === 6 ? commandBound.replace(", 'addressTaken'", "") : commandBound}`);
    }
    const definition = { processId: "Process", version: 1, source: { kind: "bpmnSource", id: "process.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
      semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null };
    prior.prepare("INSERT INTO confirmed_process_instances VALUES (?, ?, ?, ?, ?, ?, 0, 0)").run("direct", JSON.stringify({ processInstanceId: "direct", definition }), "locator",
      JSON.stringify({ protocol: "direct-start", intentSha256: "b".repeat(64) }), new TextEncoder().encode('{"initialVariables":[]}'), "starting");
    prior.prepare(`INSERT INTO message_start_publications (publication_id, process_id, version, source_kind, source_id, source_sha256, source_byte_length, semantic_profile,
      start_capabilities_json, message_start_event_id, message_interface_id, message_interface_operation_id, message_id, process_instance_id, command_id, workflow_id, intent_protocol, intent_sha256, state)
      VALUES ('publication', 'Process', 1, 'bpmnSource', 'process.bpmn', ?, 1, 'profile', '{"messageStarts":[],"timerStarts":[]}', 'start', 'interface', 'operation', 'message', 'instance', 'command', 'workflow', 'message-start', ?, 'indeterminate')`)
      .run("a".repeat(64), "b".repeat(64));
    const before = tables.map((table) => prior.prepare(`SELECT * FROM ${table}`).all());
    prior.exec(`PRAGMA user_version = ${String(epoch)}`);
    prior.close();

    const starts = new SqliteConfirmedProcessInstanceRepository(databaseFile);
    const publications = new SqliteMessageStartPublicationRepository(databaseFile);
    const migrated = new DatabaseSync(databaseFile, { readOnly: true });
    try {
      assert.equal(migrated.prepare("PRAGMA user_version").get()?.user_version, 16);
      const [directBefore = [], messageBefore = []] = before;
      const rows = (table: string) => migrated.prepare(`SELECT * FROM ${table}`).all().map((row) => ({ ...row }));
      assert.deepEqual(rows("confirmed_process_instances"), directBefore.map((row) => ({ ...row, starter_kind: null, started_by: null })));
      assert.deepEqual(rows("message_start_publications"), messageBefore.map((row) => ({ ...row, business_key: null, started_by: null })));
      const direct = await starts.get("direct");
      const publication = await publications.get("publication");
      assert.ok(direct !== null && publication !== null);
      assert.equal((await starts.compareAndSetState(direct, "addressTaken"))?.state, "addressTaken");
      assert.equal((await publications.compareAndSet(publication, "addressTaken"))?.state, "addressTaken");
      const { instance, locator } = direct;
      assert.equal((await starts.confirm({ instance: { ...instance, processInstanceId: "found" }, locator }, direct.intent)).record.startCommandBytes, null);
    } finally {
      migrated.close();
      publications.close();
      starts.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

for (const epoch of [4, 12]) test(`frees the date of each cancelled planned start of an epoch-${String(epoch)} store and keeps every entry and every other date`, async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-dates-"));
  const databaseFile = join(root, "definitions.sqlite");
  const timerStart = { startEventId: "S", durationMs: 1_000 };
  const reference = (scheduleId: string) => ({ processId: "Process", version: 1, scheduleId });
  const planned = (scheduleId: string, date: string): NewDefinitionScheduleRecord => ({
    reference: reference(scheduleId), timerStart, dueAt: "2026-08-11T12:00:01.000Z", identity: { processInstanceId: `instance:${date}`, hostScheduleId: `host:${scheduleId}` },
    definition: { processId: "Process", version: 1, semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [timerStart] }, sourceOverlay: null,
      source: { kind: "bpmnSource", id: "process.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" } },
  });
  try {
    const earlier = new SqliteDefinitionScheduleRepository(databaseFile);
    await earlier.reserve(planned("cancelled", "Monday"));
    await earlier.requestCancellation(reference("cancelled"));
    await earlier.reserve(planned("live", "Tuesday"));
    earlier.close();
    const prior = new DatabaseSync(databaseFile);
    const { sql } = prior.prepare("SELECT sql FROM sqlite_schema WHERE type = 'table' AND name = 'definition_schedules'").get() as { sql: string };
    // Until epoch 12 a date belonged to its first entry for good.
    const forGood = sql.replace("process_instance_id TEXT NOT NULL,", "process_instance_id TEXT NOT NULL UNIQUE,");
    prior.exec(`ALTER TABLE definition_schedules RENAME TO present; ${forGood}; INSERT INTO definition_schedules SELECT * FROM present; DROP TABLE present`);
    if (epoch === 4) for (const column of ["source_overlay_id", "source_overlay_sha256"]) prior.exec(`ALTER TABLE definition_schedules DROP COLUMN ${column}`);
    prior.exec(`PRAGMA user_version = ${String(epoch)}`);
    prior.close();

    // Whichever repository opens the store first brings all of its tables on.
    new SqliteConfirmedProcessInstanceRepository(databaseFile).close();
    const schedules = new SqliteDefinitionScheduleRepository(databaseFile);
    try {
      assert.deepEqual((await schedules.listForDefinition(reference(""))).map((entry) => [entry.reference.scheduleId, entry.state, entry.identity.processInstanceId]),
        [["cancelled", "cancelled", "instance:Monday"], ["live", "creating", "instance:Tuesday"]]);
      await assert.rejects(schedules.reserve(planned("second", "Tuesday")), DefinitionScheduleConflictError);
      assert.equal((await schedules.reserve(planned("again", "Monday"))).inserted, true);
      await assert.rejects(schedules.reserve(planned("third", "Monday")), DefinitionScheduleConflictError);
    } finally {
      schedules.close();
    }
    const now = new DatabaseSync(databaseFile);
    try {
      assert.equal(now.prepare("PRAGMA user_version").get()?.user_version, 16);
      // The store itself refuses it, also to a program that did not look first.
      assert.throws(() => now.exec("UPDATE definition_schedules SET state = 'creating', cleanup_complete = 0 WHERE schedule_id = 'cancelled'"), /UNIQUE constraint failed/u);
    } finally {
      now.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("rejects and leaves untouched a structurally divergent epoch-3 confirmed store", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-divergent-"));
  const databaseFile = join(root, "definitions.sqlite");
  try {
    const divergent = new DatabaseSync(databaseFile);
    divergent.exec(`
      PRAGMA user_version = 3;
      CREATE TABLE confirmed_process_instances (
        process_instance_id TEXT PRIMARY KEY NOT NULL,
        unexpected_column TEXT NOT NULL
      ) STRICT;
      INSERT INTO confirmed_process_instances VALUES ('retained', 'unchanged');
    `);
    divergent.close();

    assert.throws(
      () => new SqliteConfirmedProcessInstanceRepository(databaseFile),
      (error: unknown) => error instanceof DefinitionSchemaResetRequiredError,
    );

    const retained = new DatabaseSync(databaseFile, { readOnly: true });
    try {
      assert.equal(retained.prepare("PRAGMA user_version").get()?.user_version, 3);
      const row = retained.prepare("SELECT * FROM confirmed_process_instances").get();
      assert.equal(row?.process_instance_id, "retained");
      assert.equal(row?.unexpected_column, "unchanged");
    } finally {
      retained.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("opens an epoch-13 store, whose Message starts all had an Operation, keeps them, and takes one without; a later store it refuses", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-thirteen-"));
  const databaseFile = join(root, "definitions.sqlite");
  const start = (id: string, channel: PublicMessageStartCapability["channel"]) => ({
    publicationId: id, messageStart: { startEventId: "S", channel }, businessKey: `key of ${id}`,
    definition: { processId: "Process", version: 1, semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
      source: { kind: "bpmnSource" as const, id: "process.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" as const } },
    identity: { processInstanceId: `instance:${id}`, commandId: `command:${id}`, workflowId: `workflow:${id}` }, intent: { protocol: "message-start", intentSha256: "b".repeat(64) },
  });
  try {
    const earlier = new SqliteMessageStartPublicationRepository(databaseFile);
    const { record: kept } = await earlier.reserve(start("kept", { kind: "operationMessage", interfaceId: "I", interfaceOperationId: "O", messageId: "M" }));
    earlier.close();
    const prior = new DatabaseSync(databaseFile);
    const { sql } = prior.prepare("SELECT sql FROM sqlite_schema WHERE name = 'message_start_publications'").get() as { sql: string };
    const before = sql.replace(/(message_interface(?:_operation)?_id TEXT),/gu, "$1 NOT NULL,").replace(/,\s*CHECK \(\(message_interface_id IS NULL\)[^\n]*/u, "");
    assert.equal(before.match(/_id TEXT NOT NULL,/gu)?.length, sql.match(/_id TEXT NOT NULL,/gu)!.length + 2);
    assert.doesNotMatch(before, /message_interface_id IS NULL/u);
    prior.exec(`ALTER TABLE message_start_publications RENAME TO moved; ${before}; INSERT INTO message_start_publications SELECT * FROM moved; DROP TABLE moved; PRAGMA user_version = 13`);
    prior.close();
    const publications = new SqliteMessageStartPublicationRepository(databaseFile);
    try {
      assert.deepEqual(await publications.get("kept"), kept);
      const direct = start("direct", { kind: "directMessage", messageId: "M" });
      assert.deepEqual((await publications.reserve(direct)).record, { ...direct, state: "reserved" });
    } finally {
      publications.close();
    }
    const now = new DatabaseSync(databaseFile);
    assert.equal(now.prepare("PRAGMA user_version").get()?.user_version, 16);
    assert.throws(() => now.exec("UPDATE message_start_publications SET message_interface_id = NULL WHERE publication_id = 'kept'"), /CHECK constraint failed/u);
    now.exec("PRAGMA user_version = 17");
    now.close();
    assert.throws(() => new SqliteMessageStartPublicationRepository(databaseFile), DefinitionSchemaResetRequiredError);
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

for (const [table, open] of [
    ["definition_versions", (file: string) => new SqliteDefinitionRepository(file)],
    ["definition_schedules", (file: string) => new SqliteDefinitionScheduleRepository(file)],
  ] as const) {
  test(`divergent epoch-4 ${table} refuses before any migration write`, async () => {
    const root = await mkdtemp(join(tmpdir(), "overlay-divergent-prior-"));
    const file = join(root, "definitions.sqlite");
    try {
      open(file).close();
      const prior = new DatabaseSync(file);
      if (table === "definition_versions") {
        prior.prepare(`INSERT INTO definition_versions (process_id, version, source_kind, source_id, source_sha256, source_byte_length, semantic_profile, start_capabilities_json) VALUES ('retained', 1, 'bpmnSource', 'retained.bpmn', ?, 42, 'profile', '{"messageStarts":[],"timerStarts":[]}')`).run("a".repeat(64));
      } else {
        prior.prepare(`INSERT INTO definition_schedules (process_id, version, schedule_id, source_kind, source_id, source_sha256, source_byte_length, semantic_profile, start_capabilities_json, timer_start_event_id, timer_duration_ms, due_at, process_instance_id, host_schedule_id, state, cleanup_complete) VALUES ('retained', 1, 'schedule', 'bpmnSource', 'retained.bpmn', ?, 42, 'profile', '{"messageStarts":[],"timerStarts":[]}', 'timer', 1000, '2026-10-09T00:00:01.000Z', 'instance', 'host', 'missed', 1)`).run("a".repeat(64));
      }
      prior.exec(`ALTER TABLE ${table} DROP COLUMN source_overlay_id;
        ALTER TABLE ${table} DROP COLUMN source_overlay_sha256;
        ALTER TABLE ${table} RENAME COLUMN source_byte_length TO unexpected_length;
        PRAGMA user_version = 4;`);
      const before = prior.prepare("SELECT name, sql FROM sqlite_schema ORDER BY name").all();
      const beforeRows = prior.prepare(`SELECT * FROM ${table}`).all();
      prior.close();
      assert.throws(() => { const unexpected = open(file); unexpected.close(); }, DefinitionSchemaResetRequiredError, table);
      const retained = new DatabaseSync(file, { readOnly: true });
      try {
        assert.equal(retained.prepare("PRAGMA user_version").get()?.user_version, 4, table);
        assert.deepEqual(retained.prepare("SELECT name, sql FROM sqlite_schema ORDER BY name").all(), before, table);
        assert.deepEqual(retained.prepare(`SELECT * FROM ${table}`).all(), beforeRows, table);
      } finally { retained.close(); }
    } finally { await rm(root, { recursive: true, force: true }); }
  });
}

test("refuses an epoch-5 database whose schedule table keeps the activation-based shape, leaving it untouched", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-activation-"));
  const databaseFile = join(root, "definitions.sqlite");
  try {
    const prior = new DatabaseSync(databaseFile);
    prior.exec(`
      PRAGMA user_version = 5;
      CREATE TABLE definition_schedules (
        process_id TEXT NOT NULL,
        version INTEGER NOT NULL,
        schedule_id TEXT NOT NULL,
        activation_at TEXT NOT NULL,
        configured_workflow_id_base TEXT NOT NULL UNIQUE,
        state TEXT NOT NULL,
        PRIMARY KEY (process_id, version, schedule_id)
      ) STRICT;
      INSERT INTO definition_schedules VALUES (
        'retained', 1, 'schedule', '2026-10-09T00:00:00.000Z', 'workflow', 'scheduled'
      );
    `);
    const before = prior.prepare("SELECT name, sql FROM sqlite_schema ORDER BY name").all();
    prior.close();

    assert.throws(
      () => new SqliteDefinitionScheduleRepository(databaseFile),
      DefinitionSchemaResetRequiredError,
    );

    const retained = new DatabaseSync(databaseFile, { readOnly: true });
    try {
      assert.equal(retained.prepare("PRAGMA user_version").get()?.user_version, 5);
      assert.deepEqual(retained.prepare("SELECT name, sql FROM sqlite_schema ORDER BY name").all(), before);
      assert.equal(retained.prepare("SELECT count(*) AS count FROM definition_schedules").get()?.count, 1);
    } finally {
      retained.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("opens an epoch-14 store, whose starts do not tell who began them, and keeps that of each later one", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-fourteen-"));
  const databaseFile = join(root, "definitions.sqlite");
  const definition = { processId: "Process", version: 1, semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
    source: { kind: "bpmnSource" as const, id: "process.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" as const } };
  const direct = (id: string) => ({ instance: { processInstanceId: id, definition }, locator: "locator", intent: { protocol: "direct", intentSha256: "b".repeat(64) }, startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}') });
  const message = (id: string) => ({
    publicationId: id, messageStart: { startEventId: "S", channel: { kind: "directMessage" as const, messageId: "M" } }, definition, businessKey: `key of ${id}`,
    identity: { processInstanceId: `instance:${id}`, commandId: `command:${id}`, workflowId: `workflow:${id}` }, intent: { protocol: "message-start", intentSha256: "b".repeat(64) },
  });
  try {
    const earlier = [new SqliteConfirmedProcessInstanceRepository(databaseFile), new SqliteMessageStartPublicationRepository(databaseFile)] as const;
    const kept = [(await earlier[0].reserveDirect(direct("kept"))).record, (await earlier[1].reserve(message("kept"))).record] as const;
    for (const repository of earlier) repository.close();
    const prior = new DatabaseSync(databaseFile);
    for (const table of ["confirmed_process_instances", "message_start_publications"]) {
      const { sql } = prior.prepare("SELECT sql FROM sqlite_schema WHERE name = ?").get(table) as { sql: string };
      prior.exec(`ALTER TABLE ${table} RENAME TO moved; ${earlierTable(sql, false)}`);
      const columns = prior.prepare(`PRAGMA table_info(${table})`).all().map(({ name }) => String(name)).toString();
      prior.exec(`INSERT INTO ${table} SELECT ${columns} FROM moved; DROP TABLE moved`);
    }
    prior.exec("PRAGMA user_version = 14");
    prior.close();
    const [starts, publications] = [new SqliteConfirmedProcessInstanceRepository(databaseFile), new SqliteMessageStartPublicationRepository(databaseFile)];
    try {
      assert.deepEqual([await starts.get("kept"), await publications.get("kept")], kept);
      assert.deepEqual((await starts.reserveDirect({ ...direct("later"), starter: { person: "anna" } })).record.starter, { person: "anna" });
      assert.equal((await publications.reserve({ ...message("later"), startedBy: "anna" })).record.startedBy, "anna");
    } finally {
      starts.close();
      publications.close();
    }
    const now = new DatabaseSync(databaseFile);
    for (const wrong of ["started_by = NULL", "starter_kind = 'nobody'", "starter_kind = NULL", "started_by = ''", "starter_kind = 'timer'"]) {
      assert.throws(() => now.exec(`UPDATE confirmed_process_instances SET ${wrong} WHERE process_instance_id = 'later'`), /CHECK constraint failed/u, wrong);
    }
    now.close();
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("opens an epoch-15 store, whose starts never held the name of their starter, and keeps them as they are", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-schema-epoch-fifteen-"));
  const databaseFile = join(root, "definitions.sqlite");
  const definition = { processId: "Process", version: 1, semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
    source: { kind: "bpmnSource" as const, id: "process.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" as const } };
  try {
    const earlier = new SqliteConfirmedProcessInstanceRepository(databaseFile);
    const { record } = await earlier.reserveDirect({ instance: { processInstanceId: "kept", definition }, locator: "locator", intent: { protocol: "direct", intentSha256: "b".repeat(64) },
      startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'), starter: { person: "anna" } });
    earlier.close();
    const prior = new DatabaseSync(databaseFile);
    prior.exec("PRAGMA user_version = 15");
    prior.close();
    const starts = new SqliteConfirmedProcessInstanceRepository(databaseFile);
    assert.deepEqual(await starts.get("kept"), record);
    starts.close();
    const now = new DatabaseSync(databaseFile);
    assert.equal(now.prepare("PRAGMA user_version").get()?.user_version, 16, "the version before refuses the store from now on");
    now.close();
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});
