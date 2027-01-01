import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import { PostgresqlAuditRepository, PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import { DiagnosedFailure, FailureDiagnosis, incidentAuditSubjectColumns } from "@bpmn-lean/platform-contracts";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { incidentItem, wholeEvents, workItem } from "./support/audit-repository-contract.ts";

const wait = { limitMs: 200, intervalMs: 5 };
const limits = { maxEvents: 10, maxStoredBytes: 100_000 };

type Heads = Readonly<{ source: number; sink: number }>;
type Damage = Readonly<{ page_ordinals?: string; source_sum?: string; sink_sum?: string }>;
type Look = (database: PostgresqlRuntime, signal?: AbortSignal) => Promise<readonly string[]>;

/** Each look of a server at the two streams, with what the statement returns for the events 1 to `head`. */
const looks: ReadonlyArray<readonly [name: string, look: Look, rows: (head: number) => readonly PostgresqlRow[]]> = [
  ["a page of task actions", async (database, signal) =>
    (await wholeEvents(new PostgresqlAuditRepository(database, wait).search({ actorId: "actor", limit: 10 }, signal))).map(({ event }) => event.eventId), workRows],
  ["one instance's task actions", async (database, signal) =>
    (await new PostgresqlAuditRepository(database, wait).snapshotHostingProcessInstance("host", limits, signal)).events.map(({ eventId }) => eventId), workRows],
  ["a page of operator actions", async (database, signal) =>
    (await wholeEvents(new PostgresqlIncidentAuditRepository(database, wait).search({ limit: 10 }, signal))).map(({ event }) => event.eventId), incidentRows],
  ["one instance's operator actions", async (database, signal) =>
    (await new PostgresqlIncidentAuditRepository(database, wait).snapshotHostingProcessInstance("host", limits, signal)).events.map(({ eventId }) => eventId), incidentRows],
];

for (const [name, look, rows] of looks) {
  test(`${name} waits for the source head of its beginning and shows no later event`, async () => {
    const { database, asked } = databaseWith(rows, [{ source: 2, sink: 1 }, { source: 3, sink: 1 }, { source: 5, sink: 4 }]);
    assert.equal((await look(database)).length, 2);
    assert.deepEqual(asked, [null, 2, 2]);
  });

  test(`${name} is one statement where nothing waits for its delivery`, async () => {
    const { database, asked } = databaseWith(rows, [{ source: 2, sink: 2 }]);
    assert.equal((await look(database)).length, 2);
    assert.deepEqual(asked, [null]);
  });

  test(`${name} is unavailable once the delivery took too long`, async () => {
    const { database, asked } = databaseWith(rows, [{ source: 2, sink: 1 }]);
    const began = performance.now();
    await assert.rejects(look(database), (error: Error) =>
      /unavailable/u.test(error.message) && error.cause instanceof DiagnosedFailure && error.cause.diagnosis === FailureDiagnosis.ActionHistoryUndelivered);
    const tookMs = performance.now() - began;
    assert.ok(tookMs >= wait.limitMs - 1 && tookMs < 10 * wait.limitMs, String(tookMs));
    assert.ok(asked.length > 2 && asked.length <= wait.limitMs / wait.intervalMs + 2, String(asked.length));
  });

  test(`${name} stops waiting when its request ends`, async () => {
    const { database, asked } = databaseWith(rows, [{ source: 2, sink: 1 }]);
    await assert.rejects(look(database, AbortSignal.abort()), (error: Error) => /unavailable/u.test(error.message) && !(error.cause instanceof DiagnosedFailure));
    assert.deepEqual(asked, [null]);
    const request = new AbortController();
    const { database: other, asked: askedOther } = databaseWith(rows, [{ source: 2, sink: 1 }], () => {
      if (askedOther.length === 2) request.abort();
    });
    await assert.rejects(look(other, request.signal), (error: Error) => /unavailable/u.test(error.message) && error.cause === request.signal.reason);
    assert.equal(askedOther.length, 2);
  });

  test(`${name} does not wait for what no delivery repairs`, async () => {
    const { database, asked } = databaseWith(rows, [{ source: 1, sink: 2 }]);
    await assert.rejects(look(database), standsAtOdds);
    assert.deepEqual(asked, [null]);
  });

  test(`${name} says that the two do not agree where a head is missing, for which the statement returns no row`, async () => {
    const database = { query: async () => ({ rows: [], rowCount: 0 }) } as unknown as PostgresqlRuntime;
    await assert.rejects(look(database), standsAtOdds);
  });

  test(`${name} is unavailable where it did not get the very events that it asked for, or where an event stands twice for a missing one`, async () => {
    const wrongPages = [[1], [1, 2, 3], [1, 3], [2, 1]].map((asked) => [{ page_ordinals: digest(asked) }, [null]] as const);
    for (const [damage, statements] of [...wrongPages, [{ source_sum: "2" }, [null, 2]], [{ sink_sum: "4" }, [null, 2]]] as const) {
      const { database, asked } = databaseWith(rows, [{ source: 2, sink: 2 }], undefined, damage);
      await assert.rejects(look(database), standsAtOdds);
      assert.deepEqual(asked, statements);
    }
  });

  test(`${name} is unavailable where more than a thousand entries differ, and ends its search with its request`, async () => {
    const many = Array.from({ length: 1_001 }, (_, index) => ({ found: String(index + 1) }));
    const lost = databaseWith(rows, [{ source: 2, sink: 2 }], undefined, { source_sum: "2" }, many);
    await assert.rejects(look(lost.database), standsAtOdds);
    assert.deepEqual([lost.asked, lost.searched], [[null], 2]);
    const request = new AbortController();
    const ended = databaseWith(rows, [{ source: 2, sink: 2 }], () => { request.abort(); }, { source_sum: "2" }, many);
    await assert.rejects(look(ended.database, request.signal), (error: Error) => /unavailable/u.test(error.message) && error.cause === request.signal.reason);
    assert.equal(ended.searched, 0);
  });
}

const standsAtOdds = (error: Error) =>
  /unavailable/u.test(error.message) && error.cause instanceof DiagnosedFailure && error.cause.diagnosis === FailureDiagnosis.ActionHistoryDisagrees;

/** Answers the first statement with the first of `heads` and so on, the last of them for ever. It has no session to hold between two statements. */
function databaseWith(
  rows: (head: number) => readonly PostgresqlRow[],
  heads: readonly Heads[],
  answered: () => void = () => undefined,
  damage: Damage = {},
  differing: readonly Readonly<{ found: string }>[] = [],
): Readonly<{ database: PostgresqlRuntime; asked: unknown[]; searched: number }> {
  const asked: unknown[] = [];
  let searched = 0;
  const query = async ({ text, values = [] }: PostgresqlQuery) => {
    if (/AS found\b/u.test(text)) {
      searched += 1;
      return { rows: text.includes("LIMIT") ? differing : differing.slice(0, 1), rowCount: null };
    }
    const { source, sink } = heads[Math.min(asked.length, heads.length - 1)]!;
    const through = values[0] as number | null;
    asked.push(through);
    answered();
    const covered = sink >= (through ?? source) && sink <= source;
    const events = covered ? rows(through ?? source) : [];
    const status = {
      source_head: String(source), sink_head: String(sink),
      source_count: String(covered ? source : 0), source_first: covered ? "1" : null, source_last: covered ? String(source) : null,
      sink_count: String(covered ? sink : 0), sink_first: covered ? "1" : null, sink_last: covered ? String(sink) : null,
      source_sum: covered ? sumThrough(source) : null, sink_sum: covered ? sumThrough(sink) : null,
      exact_coverage: true, filter_contradicted: false, page_ordinals: digest(events.map(({ ordinal }) => Number(ordinal))), ...damage,
    };
    return { rows: events.length === 0 ? [{ ...status, ordinal: null }] : events.map((event) => ({ ...status, ...event })), rowCount: null };
  };
  return { asked, database: { query } as unknown as PostgresqlRuntime, get searched() { return searched; } };
}

/** What PostgreSQL gives of the ordinals that a page asks for. */
function digest(ordinals: readonly number[]): string {
  return createHash("sha256").update(JSON.stringify(ordinals)).digest("hex");
}

function sumThrough(head: number): string {
  return String(head * (head + 1) / 2);
}

function workRows(head: number): readonly PostgresqlRow[] {
  return Array.from({ length: head }, (_, index) => {
    const { ordinal, event } = workItem(index + 1);
    return {
      ordinal: String(ordinal), event_id: Buffer.from(event.eventId), actor_id: Buffer.from(event.actorId),
      task_process_instance_id: Buffer.from(event.taskId.processInstanceId), hosting_process_instance_id: Buffer.from(event.hostingProcessInstanceId),
      task_element_id: Buffer.from(event.taskId.elementId), task_activation: String(event.taskId.activation), action_kind: event.action.kind,
      action_id: Buffer.from(event.action.actionId), action_outcome: event.action.outcome, event_json: JSON.stringify(event),
    };
  });
}

function incidentRows(head: number): readonly PostgresqlRow[] {
  return Array.from({ length: head }, (_, index) => {
    const { ordinal, event } = incidentItem(index + 1);
    const subject = Object.entries(incidentAuditSubjectColumns(event)).map(([column, value]) =>
      [column, typeof value === "string" ? Buffer.from(value) : value === null ? null : String(value)] as const);
    return {
      ordinal: String(ordinal), event_id: Buffer.from(event.eventId), actor_id: Buffer.from(event.actorId),
      hosting_process_instance_id: Buffer.from(event.hostingProcessInstanceId), ...Object.fromEntries(subject), action_kind: event.actionKind,
      action_id: Buffer.from(event.actionId), outcome: event.outcome, event_json: JSON.stringify(event),
    };
  });
}
