import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import type { WorkAuditEvent } from "@bpmn-lean/platform-contracts";

import {
  AuditEventIntegrityError,
  AuditSearchService,
  SqliteAuditRepository,
} from "@bpmn-lean/platform-audit";
import { wholeEvents } from "./support/audit-repository-contract.ts";

const event = (overrides: Partial<WorkAuditEvent> = {}): WorkAuditEvent => ({
  eventId: "event-1",
  actorId: "demo-user",
  recordedAt: "2026-08-12T10:00:00.000Z",
  hostingProcessInstanceId: "host-1",
  taskId: {
    processInstanceId: "task-process-1",
    elementId: "ReviewTask",
    activation: 1,
  },
  action: { kind: "claim", actionId: "action-1", outcome: "claimed" },
  ...overrides,
});

test("rejects changed content under one event ID", async () => {
  await withRepository(async (repository) => {
    await repository.record({ ordinal: 1, event: event() });
    await assert.rejects(
      repository.record({ ordinal: 1, event: event({ actorId: "other-user" }) }),
      AuditEventIntegrityError,
    );
  });
});

test("stores equivalent retries once and survives reopen", async () => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-audit-"));
  const databaseFile = join(directory, "audit.sqlite");
  try {
    const first = new SqliteAuditRepository(databaseFile);
    await first.record({ ordinal: 1, event: event() });
    await first.record({ ordinal: 1, event: event() });
    first.close();
    const reopened = new SqliteAuditRepository(databaseFile);
    assert.deepEqual(await new AuditSearchService(reopened).search({
      actorId: "demo-user",
      limit: 50,
    }), { events: [event()], nextCursor: null, marks: [], completeness: { comparison: "oneRecordRead", damaged: 0, missing: 0, notCopied: 0 } });
    reopened.close();
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("filters exact actor, Process identities, and action kind", async () => {
  await withRepository(async (repository) => {
    const second = event({
      eventId: "event-2",
      hostingProcessInstanceId: "host-2",
      taskId: { processInstanceId: "task-process-2", elementId: "Approve", activation: 2 },
      action: { kind: "completion", actionId: "action-2", outcome: "reserved" },
    });
    await repository.record({ ordinal: 1, event: event() });
    await repository.record({ ordinal: 2, event: second });
    const service = new AuditSearchService(repository);
    assert.deepEqual((await service.search({
      actorId: "demo-user",
      taskProcessInstanceId: "task-process-2",
      hostingProcessInstanceId: "host-2",
      actionKind: "completion",
      limit: 50,
    })).events, [second]);
    assert.deepEqual((await service.search({ actorId: "other-user", limit: 50 })).events, []);
  });
});

test("pages in stable insertion order across newer inserts", async () => {
  await withRepository(async (repository) => {
    await repository.record({ ordinal: 1, event: event() });
    await repository.record({ ordinal: 2, event: event({ eventId: "event-2", recordedAt: "2026-08-12T10:00:01.000Z", action: { kind: "claim", actionId: "action-2", outcome: "claimed" } }) });
    const service = new AuditSearchService(repository);
    const first = await service.search({ actorId: "demo-user", limit: 1 });
    assert.deepEqual(first.events.map(({ eventId }) => eventId), ["event-1"]);
    assert.notEqual(first.nextCursor, null);
    await repository.record({ ordinal: 3, event: event({ eventId: "event-3", recordedAt: "2026-08-12T10:00:02.000Z", action: { kind: "claim", actionId: "action-3", outcome: "claimed" } }) });
    assert.notEqual(first.nextCursor, null);
    const second = await service.search({
      actorId: "demo-user",
      cursor: first.nextCursor as string,
      limit: 2,
    });
    assert.deepEqual(second.events.map(({ eventId }) => eventId), ["event-2", "event-3"]);
    assert.equal(second.nextCursor, null);
  });
});

test("takes one bounded hosting-instance snapshot in source-local order", async () => {
  await withRepository(async (repository) => {
    const other = event({
      eventId: "event-other",
      hostingProcessInstanceId: "host-other",
      action: { kind: "claim", actionId: "action-other", outcome: "claimed" },
    });
    const later = event({
      eventId: "event-2",
      recordedAt: "2026-08-12T09:59:59.000Z",
      action: { kind: "claim", actionId: "action-2", outcome: "claimed" },
    });
    await repository.record({ ordinal: 1, event: event() });
    await repository.record({ ordinal: 2, event: other });
    await repository.record({ ordinal: 3, event: later });
    const snapshot = await repository.snapshotHostingProcessInstance("host-1", {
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
      recordedAt: "2026-08-12T10:00:02.000Z",
      action: { kind: "claim", actionId: "action-3", outcome: "claimed" },
    }) });
    assert.deepEqual(snapshot.events.map(({ eventId }) => eventId), [
      "event-1",
      "event-2",
    ]);
    const extended = await repository.snapshotHostingProcessInstance("host-1", {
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
    await repository.record({ ordinal: 2, event: event({ eventId: "event-2", action: { kind: "claim", actionId: "action-2", outcome: "claimed" } }) });
    await assert.rejects(
      repository.snapshotHostingProcessInstance("host-1", {
        maxEvents: 1,
        maxStoredBytes: 10_000,
      }),
      /snapshot limit/u,
    );
    await assert.rejects(
      repository.snapshotHostingProcessInstance("host-1", {
        maxEvents: 10,
        maxStoredBytes: Buffer.byteLength(JSON.stringify(multibyte), "utf8") - 1,
      }),
      /snapshot limit/u,
    );
  });
});

test("rejects malformed cursors before repository search", async () => {
  await withRepository(async (repository) => {
    const service = new AuditSearchService(repository);
    for (const cursor of ["v1.padded=", "v1.MA", "v2.MQ", "v1.@@"]) {
      await assert.rejects(
        service.search({ actorId: "demo-user", cursor, limit: 50 }),
        TypeError,
      );
    }
  });
});

test("marks an entry whose column contradicts its event, which the filter would hide", async () => {
  const second = event({ eventId: "event-2", action: { kind: "claim", actionId: "action-2", outcome: "claimed" } });
  const contradictions = [
    ["actor_id", "another", {}],
    ["hosting_process_instance_id", "another", { hostingProcessInstanceId: "host-1" }],
    ["task_process_instance_id", "another", { taskProcessInstanceId: "task-process-1" }],
    ["action_kind", "release", { actionKind: "claim" }],
  ] as const;
  for (const [column, value, filter] of contradictions) {
    const directory = mkdtempSync(join(tmpdir(), "bpmn-audit-"));
    const databaseFile = join(directory, "audit.sqlite");
    try {
      const repository = new SqliteAuditRepository(databaseFile);
      await repository.record({ ordinal: 1, event: event() });
      await repository.record({ ordinal: 2, event: second });
      repository.close();
      const { DatabaseSync } = requireSqlite();
      const database = new DatabaseSync(databaseFile);
      database.prepare(`UPDATE work_audit_events SET ${column} = ? WHERE ordinal = 1`).run(value);
      database.close();
      const told: unknown[] = [];
      const reopened = new SqliteAuditRepository(databaseFile, 5_000, (completeness) => { told.push(completeness); });
      try {
        const look = { actorId: "demo-user", ...filter, limit: 50 };
        const { entries, completeness } = await reopened.search(look);
        assert.deepEqual(entries, [{ ordinal: 1, kind: "inDoubt", versions: [event()] }, { ordinal: 2, kind: "whole", event: second }], column);
        assert.deepEqual(completeness, { comparison: "oneRecordRead", damaged: 1, missing: 0, notCopied: 0 });
        assert.deepEqual(await reopened.search({ ...look, afterOrdinal: 1 }), { entries: entries.slice(1), completeness }, column);
        assert.deepEqual(told, [completeness], "the same damage is told once");
        const limits = { maxEvents: 10, maxStoredBytes: 10_000 };
        assert.deepEqual(await reopened.snapshotHostingProcessInstance("host-1", limits), {
          headEventId: "event-2", events: [second], marks: [{ kind: "inDoubt", position: 0, versions: [event()] }], completeness,
        }, `${column}, export`);
        assert.deepEqual(await reopened.snapshotHostingProcessInstance("host-9", limits), {
          headEventId: null, events: [], marks: [], completeness: { ...completeness, damaged: 0 },
        }, `${column}, export of an instance that the damage does not concern`);
      } finally {
        reopened.close();
      }
    } finally {
      rmSync(directory, { recursive: true, force: true });
    }
  }
});

test("refuses a history with an entry behind its head", async () => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-audit-"));
  const databaseFile = join(directory, "audit.sqlite");
  try {
    const repository = new SqliteAuditRepository(databaseFile);
    await repository.record({ ordinal: 1, event: event() });
    await repository.record({ ordinal: 2, event: event({
      eventId: "event-2",
      action: { kind: "claim", actionId: "action-2", outcome: "claimed" },
    }) });
    repository.close();
    const { DatabaseSync } = requireSqlite();
    const database = new DatabaseSync(databaseFile);
    database.prepare("UPDATE work_audit_events SET ordinal = 3 WHERE ordinal = 2").run();
    database.close();
    const reopened = new SqliteAuditRepository(databaseFile);
    await assert.rejects(wholeEvents(reopened.search({ actorId: "demo-user", limit: 50 })), /invalid/u);
    await assert.rejects(
      reopened.snapshotHostingProcessInstance("host-1", { maxEvents: 10, maxStoredBytes: 10_000 }),
      /invalid/u,
    );
    reopened.close();
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("marks missing and unreadable entries in their places, on every page and under every filter", async () => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-audit-"));
  const databaseFile = join(directory, "audit.sqlite");
  try {
    const repository = new SqliteAuditRepository(databaseFile);
    const events = Array.from({ length: 7 }, (_, index) => event({
      eventId: `event-${index + 1}`, action: { kind: "claim", actionId: `action-${index + 1}`, outcome: "claimed" }, ...(index === 6 ? { actorId: "other-user" } : {}),
    }));
    for (const [index, recorded] of events.entries()) await repository.record({ ordinal: index + 1, event: recorded });
    repository.close();
    const { DatabaseSync } = requireSqlite();
    const database = new DatabaseSync(databaseFile);
    database.exec("DELETE FROM work_audit_events WHERE ordinal IN (2, 3); UPDATE work_audit_events SET event_json = '{\"eventId\":' WHERE ordinal = 5");
    database.exec(`UPDATE work_audit_events SET event_json = replace(event_json, '"actorId":"demo-user"', '"actorId":"third-user"') WHERE ordinal = 6`);
    database.close();
    const reopened = new SqliteAuditRepository(databaseFile);
    try {
      const service = new AuditSearchService(reopened);
      const completeness = { comparison: "oneRecordRead", damaged: 2, missing: 2, notCopied: 0 } as const;
      assert.deepEqual(await service.search({ actorId: "demo-user", limit: 50 }), {
        events: [events[0], events[3]], nextCursor: null, completeness,
        marks: [{ kind: "missing", position: 1, count: 2 }, { kind: "unreadable", position: 2, count: 1 }, { kind: "inDoubt", position: 2, versions: [] }],
      }, "an entry whose text names somebody else is in doubt, and nobody else is named");
      const pages = [];
      for (let cursor: string | null | undefined; cursor !== null;) {
        const page = await service.search({ actorId: "other-user", order: "newestFirst", limit: 2, ...(cursor === undefined ? {} : { cursor }) });
        pages.push([page.events, page.marks]);
        assert.deepEqual(page.completeness, completeness);
        cursor = page.nextCursor;
      }
      const concerned = await reopened.snapshotHostingProcessInstance("host-9", { maxEvents: 10, maxStoredBytes: 10_000 });
      assert.deepEqual([concerned.marks, concerned.completeness], [
        [{ kind: "missing", position: 0, count: 2 }, { kind: "unreadable", position: 0, count: 1 }], { ...completeness, damaged: 1 },
      ], "nobody can say that these three do not belong to this instance");
      assert.deepEqual(pages, [
        [[events[6]], [{ kind: "unreadable", position: 1, count: 1 }]],
        [[], [{ kind: "missing", position: 0, count: 2 }]],
      ]);
    } finally {
      reopened.close();
    }
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("rejects the previous audit schema epoch without migration", () => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-audit-"));
  const databaseFile = join(directory, "audit.sqlite");
  try {
    const repository = new SqliteAuditRepository(databaseFile);
    repository.close();
    const { DatabaseSync } = requireSqlite();
    const database = new DatabaseSync(databaseFile);
    database.exec("PRAGMA user_version = 1");
    database.close();
    assert.throws(
      () => new SqliteAuditRepository(databaseFile),
      /does not have the schema of this release/u,
    );
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

async function withRepository(
  run: (repository: SqliteAuditRepository) => Promise<void>,
): Promise<void> {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-audit-"));
  const databaseFile = join(directory, "audit.sqlite");
  const repository = new SqliteAuditRepository(databaseFile);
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
