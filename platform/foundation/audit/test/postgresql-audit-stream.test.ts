import assert from "node:assert/strict";
import { test } from "node:test";

import { PostgresqlAuditRepository, PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { wholeEvents } from "./support/audit-repository-contract.ts";
import { incidentRows, workRows } from "./support/stored-audit-rows.ts";

const wait = { limitMs: 200, intervalMs: 5 };
const limits = { maxEvents: 10, maxStoredBytes: 100_000 };

type Heads = Readonly<{ source: number; sink: number }>;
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
    assert.equal(asked(), 3);
  });

  test(`${name} asks for the heads once where nothing waits for its delivery`, async () => {
    const { database, asked } = databaseWith(rows, [{ source: 2, sink: 2 }]);
    assert.equal((await look(database)).length, 2);
    assert.equal(asked(), 1);
  });

  test(`${name} stops waiting when its request ends`, async () => {
    const { database, asked } = databaseWith(rows, [{ source: 2, sink: 1 }]);
    await assert.rejects(look(database, AbortSignal.abort()), (error: Error) => /unavailable/u.test(error.message) && !(error.cause instanceof DiagnosedFailure));
    assert.equal(asked(), 1);
    const request = new AbortController();
    const other = databaseWith(rows, [{ source: 2, sink: 1 }], (count) => {
      if (count === 2) request.abort();
    });
    await assert.rejects(look(other.database, request.signal), (error: Error) => /unavailable/u.test(error.message) && error.cause === request.signal.reason);
    assert.equal(other.asked(), 2);
  });

  test(`${name} says that the two do not agree where a head is missing, for which the statement returns no row`, async () => {
    const database = { query: async () => ({ rows: [], rowCount: 0 }) } as unknown as PostgresqlRuntime;
    await assert.rejects(look(database), standsAtOdds);
  });

  test(`${name} is unavailable where more than a thousand entries differ, and ends its search with its request`, async () => {
    const many = Array.from({ length: 1_001 }, (_, index) => ({ found: String(index + 1) }));
    const lost = databaseWith(rows, [{ source: 2, sink: 2 }], undefined, many);
    await assert.rejects(look(lost.database), standsAtOdds);
    assert.equal(lost.searched(), 2);
    const request = new AbortController();
    const ended = databaseWith(rows, [{ source: 2, sink: 2 }], () => { request.abort(); }, many);
    await assert.rejects(look(ended.database, request.signal), (error: Error) => /unavailable/u.test(error.message) && error.cause === request.signal.reason);
    assert.equal(ended.searched(), 0);
  });

  test(`${name} is unavailable where a part of the two records differs and no entry of it tells how`, async () => {
    const { database, searched } = databaseWith(rows, [{ source: 2, sink: 2 }], undefined, [], [{ found: "1" }]);
    await assert.rejects(look(database), standsAtOdds);
    assert.equal(searched(), 2);
  });
}

test("a history without a filter shows each number that neither record has as missing, in both orders", async () => {
  const gone = [2, 3];
  const { database } = databaseWith((head) => incidentRows(head).filter(({ ordinal }) => !gone.includes(Number(ordinal))), [{ source: 5, sink: 5 }]);
  const repository = new PostgresqlIncidentAuditRepository(database, wait);
  const places = async (query: Readonly<{ order?: "newestFirst"; afterOrdinal?: number; limit: number }>) => (await repository.search(query)).entries.map(({ ordinal, kind }) => [ordinal, kind]);
  assert.deepEqual(await places({ limit: 4 }), [[1, "whole"], [2, "missing"], [3, "missing"], [4, "whole"]]);
  assert.deepEqual(await places({ order: "newestFirst", afterOrdinal: 5, limit: 3 }), [[4, "whole"], [3, "missing"], [2, "missing"]]);
  assert.deepEqual(await places({ order: "newestFirst", afterOrdinal: 1, limit: 3 }), []);
});

const standsAtOdds = (error: Error) =>
  /unavailable/u.test(error.message) && error.cause instanceof DiagnosedFailure && error.cause.diagnosis === FailureDiagnosis.ActionHistoryDisagrees;

/** Answers the first question for the heads with the first of `heads` and so on, the last of them for ever. Both records have the same events, and it has no session to hold between two statements. */
function databaseWith(
  rows: (head: number) => readonly PostgresqlRow[],
  heads: readonly Heads[],
  answered: (count: number) => void = () => undefined,
  differing: readonly Readonly<{ found: string }>[] = [],
  blocks = differing.slice(0, 1),
): Readonly<{ database: PostgresqlRuntime; asked: () => number; searched: () => number }> {
  let [asked, searched] = [0, 0];
  const query = async ({ text, values = [] }: PostgresqlQuery) => {
    if (/AS found\b/u.test(text)) {
      searched += 1;
      return { rows: text.includes("LIMIT") ? differing : blocks, rowCount: null };
    }
    const { source, sink } = heads[Math.min(Math.max(asked - 1, 0), heads.length - 1)]!;
    if (text.includes("AS exceeds")) {
      const next = heads[Math.min(asked, heads.length - 1)]!;
      asked += 1;
      answered(asked);
      return { rows: [{ source_head: String(next.source), sink_head: String(next.sink), exceeds: false }], rowCount: 1 };
    }
    if (text.includes("AS deleted_entry")) return { rows: [], rowCount: 0 };
    if (text.includes("AS deleted_bits")) return { rows: [{ thousand: "0", deleted_bits: null }], rowCount: 1 };
    if (text.includes("AS known")) return { rows: [{ known_damaged: [], known_missing: [], index_losses: null, is_compared: null, is_late: false }], rowCount: 1 };
    if (text.includes("AS page")) return { rows: rows(Math.min(sink, values[1] as number)).map(({ ordinal }) => ({ ordinal })), rowCount: null };
    if (text.includes("WHERE ordinal = ANY ($1::bigint[])")) {
      const stored = rows(Math.max(source, sink)).filter(({ ordinal }) => (values[0] as readonly number[]).includes(Number(ordinal)));
      return { rows: stored.map((row) => ({ ...row, action_outcome: row.action_outcome ?? row.outcome, selected: true })), rowCount: null };
    }
    // Neither record can be used alone.
    return { rows: [], rowCount: 0 };
  };
  return { asked: () => asked, searched: () => searched, database: { query } as unknown as PostgresqlRuntime };
}
