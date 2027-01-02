import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import type { IncidentAuditEvent } from "@bpmn-lean/platform-contracts";

import {
  IncidentAuditEventFactory,
  IncidentAuditEventIntegrityError,
  IncidentAuditSearchService,
  SqliteIncidentAuditRepository,
} from "@bpmn-lean/platform-audit";
import { wholeEvents } from "./support/audit-repository-contract.ts";

const incidentId = {
  effectId: {
    processInstanceId: "process-1",
    elementId: "ServiceTask_Fail",
    activation: 1,
  },
  generation: 1,
} as const;

type IncidentEvent = Extract<IncidentAuditEvent, Readonly<{ incidentId: unknown }>>;
const event = (overrides: Partial<IncidentEvent> = {}): IncidentEvent => ({
  eventId: "event-1",
  actorId: "operator-1",
  recordedAt: "2026-08-14T10:00:00.000Z",
  hostingProcessInstanceId: "process-1",
  incidentId,
  actionId: "action-1",
  actionKind: "retryIncident",
  outcome: "reserved",
  ...overrides,
});

test("rejects changed incident audit content under one event ID", async () => {
  await withRepository(async (repository) => {
    await repository.record({ ordinal: 1, event: event() });
    await assert.rejects(
      repository.record({ ordinal: 1, event: event({ outcome: "committed" }) }),
      IncidentAuditEventIntegrityError,
    );
  });
});

test("rejects another event identity for the same action outcome", async () => {
  await withRepository(async (repository) => {
    await repository.record({ ordinal: 1, event: event() });
    await assert.rejects(
      repository.record({ ordinal: 1, event: event({ eventId: "event-2" }) }),
      IncidentAuditEventIntegrityError,
    );
  });
});

test("mints incident audit identity and canonical time independently of Work audit", () => {
  const factory = new IncidentAuditEventFactory({
    generateId: () => "event-minted",
    now: () => new Date("2026-08-14T10:00:00.000Z"),
  });
  assert.deepEqual(factory.create({
    actorId: "operator-1",
    hostingProcessInstanceId: "process-1",
    incidentId,
    actionId: "action-1",
    actionKind: "retryIncident",
    outcome: "reserved",
  }), event({ eventId: "event-minted" }));
});

test("stores equivalent retries once and survives reopen", async () => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-incident-audit-"));
  const databaseFile = join(directory, "incident-audit.sqlite");
  try {
    const first = new SqliteIncidentAuditRepository(databaseFile);
    await first.record({ ordinal: 1, event: event() });
    await first.record({ ordinal: 1, event: event() });
    first.close();
    const reopened = new SqliteIncidentAuditRepository(databaseFile);
    assert.deepEqual(await new IncidentAuditSearchService(reopened).search({ limit: 50 }), {
      events: [event()],
      nextCursor: null,
      marks: [],
      completeness: { comparison: "oneRecordRead", damaged: 0, missing: 0, notCopied: 0 },
    });
    reopened.close();
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("rejects partial incident filters at the repository boundary", async () => {
  await withRepository(async (repository) => {
    await assert.rejects(
      wholeEvents(repository.search({
        incidentId: { effectId: { processInstanceId: "process-1" } },
        limit: 50,
      } as never)),
      /public fields/u,
    );
  });
});

test("filters actor, hosting Process, exact incident, and action kind", async () => {
  await withRepository(async (repository) => {
    const second = event({
      eventId: "event-2",
      actorId: "operator-2",
      actionId: "action-2",
      actionKind: "cancelIncidentProcess",
    });
    await repository.record({ ordinal: 1, event: event() });
    await repository.record({ ordinal: 2, event: second });
    const service = new IncidentAuditSearchService(repository);
    assert.deepEqual((await service.search({
      actorId: "operator-2",
      hostingProcessInstanceId: "process-1",
      incidentProcessInstanceId: "process-1",
      incidentElementId: "ServiceTask_Fail",
      incidentActivation: 1,
      incidentGeneration: 1,
      actionKind: "cancelIncidentProcess",
      limit: 50,
    })).events, [second]);
  });
});

test("pages exclusively in insertion order when new rows arrive between reads", async () => {
  await withRepository(async (repository) => {
    await repository.record({ ordinal: 1, event: event() });
    await repository.record({ ordinal: 2, event: event({
      eventId: "event-2",
      actionId: "action-2",
      recordedAt: "2026-08-14T10:00:01.000Z",
    }) });
    const service = new IncidentAuditSearchService(repository);
    const first = await service.search({ limit: 1 });
    assert.deepEqual(first.events.map(({ eventId }) => eventId), ["event-1"]);
    assert.notEqual(first.nextCursor, null);

    await repository.record({ ordinal: 3, event: event({
      eventId: "event-3",
      actionId: "action-3",
      recordedAt: "2026-08-14T10:00:02.000Z",
    }) });
    const second = await service.search({
      cursor: first.nextCursor as string,
      limit: 2,
    });
    assert.deepEqual(second.events.map(({ eventId }) => eventId), [
      "event-2",
      "event-3",
    ]);
    assert.equal(second.nextCursor, null);
  });
});

test("takes one bounded hosting-instance snapshot in source-local order", async () => {
  await withRepository(async (repository) => {
    const other = event({
      eventId: "event-other",
      actionId: "action-other",
      hostingProcessInstanceId: "process-other",
      incidentId: {
        effectId: {
          processInstanceId: "process-other",
          elementId: "ServiceTask_Other",
          activation: 1,
        },
        generation: 1,
      },
    });
    const later = event({
      eventId: "event-2",
      actionId: "action-2",
      recordedAt: "2026-08-14T09:59:59.000Z",
    });
    await repository.record({ ordinal: 1, event: event() });
    await repository.record({ ordinal: 2, event: other });
    await repository.record({ ordinal: 3, event: later });
    const snapshot = await repository.snapshotHostingProcessInstance("process-1", {
      maxEvents: 10,
      maxStoredBytes: 10_000,
    });
    assert.deepEqual(snapshot, {
      headEventId: "event-2",
      events: [event(), later],
      marks: [],
      completeness: { comparison: "oneRecordRead", damaged: 0, missing: 0, notCopied: 0 },
    });
    await repository.record({ ordinal: 4, event: event({
      eventId: "event-3",
      actionId: "action-3",
      recordedAt: "2026-08-14T10:00:02.000Z",
    }) });
    const extended = await repository.snapshotHostingProcessInstance("process-1", {
      maxEvents: 10,
      maxStoredBytes: 10_000,
    });
    assert.deepEqual(extended.events.slice(0, snapshot.events.length), snapshot.events);
    assert.equal(extended.headEventId, "event-3");
  });
});

test("fails a snapshot above its event or stored UTF-8 byte ceiling", async () => {
  await withRepository(async (repository) => {
    const multibyte = event({ actorId: "operator-🚀" });
    await repository.record({ ordinal: 1, event: multibyte });
    await repository.record({ ordinal: 2, event: event({ eventId: "event-2", actionId: "action-2" }) });
    await assert.rejects(
      repository.snapshotHostingProcessInstance("process-1", {
        maxEvents: 1,
        maxStoredBytes: 10_000,
      }),
      /snapshot limit/u,
    );
    await assert.rejects(
      repository.snapshotHostingProcessInstance("process-1", {
        maxEvents: 10,
        maxStoredBytes: Buffer.byteLength(JSON.stringify(multibyte), "utf8") - 1,
      }),
      /snapshot limit/u,
    );
  });
});

test("rejects malformed or equivalent noncanonical cursors before search", async () => {
  await withRepository(async (repository) => {
    const service = new IncidentAuditSearchService(repository);
    for (const cursor of ["v1.padded=", "v1.MA", "v2.MQ", "v1.@@"]) {
      await assert.rejects(service.search({ cursor, limit: 50 }), TypeError);
    }
  });
});

test("opens a store of each epoch with narrower events, keeps each of them, and takes the events it did not know", async () => {
  const { incidentId: _, ...common } = event({ eventId: "event-3", actionId: "action-3" });
  const release = {
    ...common, actionKind: "releaseHeldStep", heldStepId: { life: "life-1", number: 1, occurrence: incidentId.effectId },
  } as const;
  const cancellation = { ...common, eventId: "event-4", actionId: "action-4", actionKind: "cancelInstance" } as const;
  for (const epoch of [4, 5] as const) {
    const directory = mkdtempSync(join(tmpdir(), "bpmn-incident-audit-"));
    const databaseFile = join(directory, "incident-audit.sqlite");
    const incidents = [event(), event({ eventId: "event-2", actionId: "action-2", outcome: "outcomeUnknown" })];
    const earlier = epoch === 4 ? incidents : [...incidents, release];
    const all = [...incidents, release, cancellation];
    try {
      const writer = new SqliteIncidentAuditRepository(databaseFile);
      for (const [index, item] of earlier.entries()) await writer.record({ ordinal: index + 1, event: item });
      writer.close();
      narrowEvents(databaseFile, epoch);
      for (let opened = 0; opened < 2; opened += 1) {
        const repository = new SqliteIncidentAuditRepository(databaseFile);
        if (opened === 0) assert.deepEqual((await wholeEvents(repository.search({ limit: 50 }))).map(({ event: stored }) => stored), earlier);
        for (const [index, item] of all.entries()) await repository.record({ ordinal: index + 1, event: item });
        assert.deepEqual((await wholeEvents(repository.search({ limit: 50 }))).map(({ event: stored }) => stored), all);
        repository.close();
      }
      const { DatabaseSync } = requireSqlite();
      const database = new DatabaseSync(databaseFile);
      assert.equal(database.prepare("PRAGMA user_version").get()?.user_version, 6);
      database.close();
    } finally {
      rmSync(directory, { recursive: true, force: true });
    }
  }
});

/** Gives the store the event table of epoch 4 or 5, with the events it holds. */
function narrowEvents(databaseFile: string, epoch: 4 | 5): void {
  const [kinds, generation, heldStep] = epoch === 4
    ? ["'retryIncident', 'cancelIncidentProcess'", "INTEGER NOT NULL", ""]
    : ["'retryIncident', 'cancelIncidentProcess', 'releaseHeldStep'", "INTEGER", "held_step_life TEXT, held_step_number INTEGER,"];
  const columns = `ordinal, event_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
    incident_activation, incident_generation, action_kind, ${epoch === 4 ? "" : "held_step_life, held_step_number, "}action_id, outcome, event_json`;
  const { DatabaseSync } = requireSqlite();
  const database = new DatabaseSync(databaseFile);
  database.exec(`
    ALTER TABLE incident_audit_events RENAME TO later_incident_audit_events;
    CREATE TABLE incident_audit_events (
      ordinal INTEGER PRIMARY KEY,
      event_id TEXT NOT NULL UNIQUE,
      actor_id TEXT NOT NULL,
      hosting_process_instance_id TEXT NOT NULL,
      incident_process_instance_id TEXT NOT NULL,
      incident_element_id TEXT NOT NULL,
      incident_activation INTEGER NOT NULL,
      incident_generation ${generation},
      action_kind TEXT NOT NULL CHECK (action_kind IN (${kinds})),
      ${heldStep}
      action_id TEXT NOT NULL,
      outcome TEXT NOT NULL,
      event_json TEXT NOT NULL,
      UNIQUE (action_id, outcome)
    ) STRICT;
    INSERT INTO incident_audit_events (${columns}) SELECT ${columns} FROM later_incident_audit_events;
    DROP TABLE later_incident_audit_events;
    CREATE INDEX incident_audit_host_ordinal ON incident_audit_events (hosting_process_instance_id, ordinal);
    PRAGMA user_version = ${epoch};
  `);
  database.close();
}

test("rejects a divergent extra schema object", () => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-incident-audit-"));
  const databaseFile = join(directory, "incident-audit.sqlite");
  try {
    const repository = new SqliteIncidentAuditRepository(databaseFile);
    repository.close();
    const { DatabaseSync } = requireSqlite();
    const database = new DatabaseSync(databaseFile);
    database.exec("CREATE TABLE private_drift (value TEXT) STRICT");
    database.close();
    assert.throws(
      () => new SqliteIncidentAuditRepository(databaseFile),
      /does not have the schema of this release/u,
    );
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("refuses a history with an entry behind its head", async () => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-incident-audit-"));
  const databaseFile = join(directory, "incident-audit.sqlite");
  try {
    const repository = new SqliteIncidentAuditRepository(databaseFile);
    await repository.record({ ordinal: 1, event: event() });
    await repository.record({ ordinal: 2, event: event({
      eventId: "event-2",
      actionId: "action-2",
    }) });
    repository.close();
    const { DatabaseSync } = requireSqlite();
    const database = new DatabaseSync(databaseFile);
    database.prepare("UPDATE incident_audit_events SET ordinal = 3 WHERE ordinal = 2").run();
    database.close();
    const reopened = new SqliteIncidentAuditRepository(databaseFile);
    await assert.rejects(wholeEvents(reopened.search({ limit: 50 })), /invalid/u);
    await assert.rejects(
      reopened.snapshotHostingProcessInstance("process-1", { maxEvents: 10, maxStoredBytes: 10_000 }),
      /invalid/u,
    );
    reopened.close();
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("marks an entry whose column contradicts its event, which the filter would hide", async () => {
  const contradictions = [
    ["actor_id", "another", { actorId: "operator-1" }],
    ["hosting_process_instance_id", "another", { hostingProcessInstanceId: "process-1" }],
    ["incident_process_instance_id", "another", { incidentId }],
    ["incident_element_id", "another", { incidentId }],
    ["incident_activation", 7, { incidentId }],
    ["incident_generation", 7, { incidentId }],
    ["action_kind", "cancelIncidentProcess", { actionKind: "retryIncident" }],
  ] as const;
  for (const [column, value, filter] of contradictions) {
    const directory = mkdtempSync(join(tmpdir(), "bpmn-incident-audit-"));
    const databaseFile = join(directory, "incident-audit.sqlite");
    try {
      const repository = new SqliteIncidentAuditRepository(databaseFile);
      await repository.record({ ordinal: 1, event: event() });
      await repository.record({ ordinal: 2, event: event({ eventId: "event-2", actionId: "action-2" }) });
      repository.close();
      const { DatabaseSync } = requireSqlite();
      const database = new DatabaseSync(databaseFile);
      database.prepare(`UPDATE incident_audit_events SET ${column} = ? WHERE ordinal = 1`).run(value);
      database.close();
      const reopened = new SqliteIncidentAuditRepository(databaseFile);
      try {
        const { entries, completeness } = await reopened.search({ ...filter, limit: 50 });
        assert.deepEqual(entries.map(({ ordinal, kind }) => [ordinal, kind]), [[1, "inDoubt"], [2, "whole"]], column);
        assert.deepEqual(completeness, { comparison: "oneRecordRead", damaged: 1, missing: 0, notCopied: 0 });
        assert.deepEqual(await reopened.search({ ...filter, afterOrdinal: 1, limit: 50 }), { entries: entries.slice(1), completeness }, column);
        const snapshot = await reopened.snapshotHostingProcessInstance("process-1", { maxEvents: 10, maxStoredBytes: 10_000 });
        assert.deepEqual([snapshot.events.length, snapshot.marks, snapshot.completeness], [1, [{ kind: "inDoubt", position: 0, versions: [event()] }], completeness], `${column}, export`);
      } finally {
        reopened.close();
      }
    } finally {
      rmSync(directory, { recursive: true, force: true });
    }
  }
});

test("marks an entry without a step whose event names an incident, which the filter would hide", async () => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-incident-audit-"));
  const databaseFile = join(directory, "incident-audit.sqlite");
  try {
    const repository = new SqliteIncidentAuditRepository(databaseFile);
    await repository.record({ ordinal: 1, event: event() });
    repository.close();
    const { DatabaseSync } = requireSqlite();
    const database = new DatabaseSync(databaseFile);
    database.exec(`UPDATE incident_audit_events SET action_kind = 'cancelInstance', incident_process_instance_id = NULL,
      incident_element_id = NULL, incident_activation = NULL, incident_generation = NULL`);
    database.close();
    const reopened = new SqliteIncidentAuditRepository(databaseFile);
    try {
      assert.deepEqual((await reopened.search({ incidentId, limit: 50 })).entries, [{ ordinal: 1, kind: "inDoubt", versions: [event()] }]);
    } finally {
      reopened.close();
    }
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("rejects the previous incident-audit schema epoch without migration", () => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-incident-audit-"));
  const databaseFile = join(directory, "incident-audit.sqlite");
  try {
    const repository = new SqliteIncidentAuditRepository(databaseFile);
    repository.close();
    const { DatabaseSync } = requireSqlite();
    const database = new DatabaseSync(databaseFile);
    database.exec("PRAGMA user_version = 3");
    database.close();
    assert.throws(
      () => new SqliteIncidentAuditRepository(databaseFile),
      /does not have the schema of this release/u,
    );
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

async function withRepository(
  run: (repository: SqliteIncidentAuditRepository) => Promise<void>,
): Promise<void> {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-incident-audit-"));
  const databaseFile = join(directory, "incident-audit.sqlite");
  const repository = new SqliteIncidentAuditRepository(databaseFile);
  try {
    await run(repository);
  } finally {
    repository.close();
    rmSync(directory, { recursive: true, force: true });
  }
}

function requireSqlite(): typeof import("node:sqlite") {
  return process.getBuiltinModule("node:sqlite") as typeof import("node:sqlite");
}
