/**
 * Measures what a look at a long history costs as built, with the limits of the product: it never goes to the main branch. Every line of a
 * result begins with READING. 1,050,000 entries are 700,000 actions.
 *
 * Expected, written before the first run: whole 0.6 to 0.8 s from memory, refused from the disk after 5 s. First look with two damaged
 * entries 2.7 to 3.5 s from memory, and from the disk refused at its first statement, which is the one of a whole history. Second look as a
 * whole history and 20 ms more. One record alone 1 to 2.5 s from memory. 10,000 entries not copied: 2 s of waiting and 0.1 to 0.3 s more.
 *
 * STOP: the whole history takes more than 1.10 times what it took before (0.6 to 0.8 s from memory), or a search statement more than 2.5 s.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { after, before, test } from "node:test";

import { PostgresqlAuditRepository } from "@bpmn-lean/platform-audit";
import { decodeWorkAuditEvent } from "@bpmn-lean/platform-contracts";
import type { WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const isAsked = process.env.BPMN_MEASURE_ACTION_HISTORY === "yes";
const length = 1_050_000;
const limitMs = 14 * 60_000;
const portion = 5_000;
const source = "bpmn_platform.work_audit_outbox";
const sink = "bpmn_platform.audit_work_events";
const sourceHead = "bpmn_platform.work_audit_source_head";
const sinkHead = "bpmn_platform.audit_work_sink_head";

const read = (line: string) => { console.log(`READING ${line}`); };

if (baseUrl === undefined || !isAsked) {
  test("the cost of a look requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL or BPMN_MEASURE_ACTION_HISTORY is not set" });
} else {
  const database = migratedDatabase(baseUrl, "history-marks-cost");
  const runtimeWith = (statementTimeoutMs: number, maxConnections: number) => createPostgresqlRuntime({
    connectionString: database.connectionString, applicationName: "history-marks-measurement", maxConnections, connectionTimeoutMs: 5_000, idleTimeoutMs: 60_000,
    queryTimeoutMs: statementTimeoutMs, statementTimeoutMs, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const patient = runtimeWith(120_000, 1);
  /** With the limits of the server and the recovery Worker. */
  const shipped = runtimeWith(5_000, 4);
  const ask = async (text: string, values: readonly unknown[] = []): Promise<readonly PostgresqlRow[]> => (await patient.query({ text, values })).rows;
  const endsAtMs = performance.now() + limitMs;
  const timed = async <Result>(run: () => Promise<Result>): Promise<readonly [Result, number]> => {
    const began = performance.now();
    const result = await run();
    return [result, performance.now() - began];
  };

  before(async () => {
    await database.createMigrated();
    await ask("CREATE EXTENSION IF NOT EXISTS pg_buffercache");
  });
  after(async () => {
    await shipped.close();
    await patient.close();
    await database.drop();
  });

  /** Empties PostgreSQL's cache of both tables and the operating system's of all files. */
  const evict = async () => {
    await ask("CHECKPOINT");
    await ask(`SELECT pg_buffercache_evict_relation(relation) FROM (
      SELECT stored::regclass AS relation FROM unnest($1::text[]) AS stored
      UNION ALL SELECT indexrelid::regclass FROM pg_index JOIN unnest($1::text[]) AS stored ON indrelid = stored::regclass) AS relations`, [[source, sink]]);
    execFileSync("sudo", ["-n", "sh", "-c", "sync; echo 3 > /proc/sys/vm/drop_caches"]);
  };

  let filled = 0;
  const events = workEvents();
  const fillTo = async (length: number) => {
    while (filled < length) {
      const items = Array.from({ length: Math.min(portion, length - filled) }, () => events.next().value);
      await store(items);
      filled += items.length;
    }
  };
  const store = async (items: readonly Recorded[]) => {
    const encoded = items.map(({ event }) => JSON.stringify(event));
    // The reader refuses an entry that is not written as its decoder writes it.
    assert.equal(JSON.stringify(decodeWorkAuditEvent(JSON.parse(encoded[0]!))), encoded[0]);
    const column = (of: (event: WorkAuditEvent) => string) => items.map(({ event }) => of(event));
    const shared = [
      items.map(({ ordinal }) => ordinal), column(({ eventId }) => eventId), column(({ action }) => action.actionId), column(({ action }) => action.outcome), encoded,
      column(({ hostingProcessInstanceId }) => hostingProcessInstanceId),
    ];
    await ask(`
      INSERT INTO ${source} (ordinal, event_id, action_id, action_outcome, event_json, delivered, hosting_process_instance_id)
      SELECT ordinal, convert_to(event, 'UTF8'), convert_to(action, 'UTF8'), outcome, json, false, convert_to(instance, 'UTF8')
      FROM unnest($1::bigint[], $2::text[], $3::text[], $4::text[], $5::text[], $6::text[]) AS stored (ordinal, event, action, outcome, json, instance)`, shared);
    await ask(`
      INSERT INTO ${sink} (ordinal, event_id, action_id, action_outcome, event_json, hosting_process_instance_id, task_process_instance_id, actor_id, task_element_id, task_activation, action_kind)
      SELECT ordinal, convert_to(event, 'UTF8'), convert_to(action, 'UTF8'), outcome, json, convert_to(instance, 'UTF8'), convert_to(instance, 'UTF8'), convert_to(actor, 'UTF8'), convert_to(element, 'UTF8'), 1, kind
      FROM unnest($1::bigint[], $2::text[], $3::text[], $4::text[], $5::text[], $6::text[], $7::text[], $8::text[], $9::text[]) AS stored (ordinal, event, action, outcome, json, instance, actor, element, kind)`,
    [...shared, column(({ actorId }) => actorId), column(({ taskId }) => taskId.elementId), column(({ action }) => action.kind)]);
    const [first, last] = [items[0]!.ordinal, items.at(-1)!.ordinal];
    await ask(`UPDATE ${source} SET delivered = true WHERE ordinal BETWEEN $1 AND $2`, [first, last]);
    await ask("UPDATE bpmn_platform.work_audit_source_head SET head = $1", [last]);
    await ask("UPDATE bpmn_platform.audit_work_sink_head SET head = $1", [last]);
  };

  const taken: number[] = [];
  const watched = {
    query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
      const [result, ms] = await timed(async () => await shipped.query<Row>(query));
      taken.push(ms);
      return result;
    },
  } as unknown as PostgresqlRuntime;
  const look = async (repository: PostgresqlAuditRepository) => await repository.search({ actorId: person(1), order: "newestFirst", limit: 51 });
  const seconds = (ms: number) => (ms / 1_000).toFixed(2);

  const measured = async (what: string, from: "memory" | "disk", repository: () => PostgresqlAuditRepository, turns: number) => {
    const all: number[] = [];
    let [longest, statements, told] = [0, 0, ""];
    for (let turn = 0; turn < turns && performance.now() < endsAtMs; turn += 1) {
      const one = repository();
      if (from === "disk") await evict();
      taken.length = 0;
      const began = performance.now();
      try {
        const { entries, completeness } = await look(one);
        told = `${String(entries.length)} entries, ${JSON.stringify(completeness)}`;
      } catch (error: unknown) {
        const cause = error instanceof Error && error.cause instanceof Error ? error.cause.message.slice(0, 60) : "";
        told = `REFUSED ${error instanceof Error ? error.message : String(error)} ${cause}`;
      }
      all.push(performance.now() - began);
      longest = Math.max(longest, ...taken);
      statements = taken.length;
    }
    const sorted = all.toSorted((left, right) => left - right);
    read(`${what}, ${from}: ${all.length === 0 ? "not measured" : `${seconds(sorted[Math.floor(sorted.length / 2)]!)} s (${seconds(sorted[0]!)} to ${seconds(sorted.at(-1)!)}) in ${String(all.length)} turns; ${String(statements)} statements, the longest ${seconds(longest)} s; ${told}`}`);
  };
  const fresh = () => new PostgresqlAuditRepository(watched);

  /** The same totals as sums of portions, each a statement of its own up to a head read first. */
  const portions = async (from: "memory" | "disk", size: number) => {
    const longest: number[] = [];
    if (from === "disk") await evict();
    const [, ms] = await timed(async () => {
      for (let first = 1; first <= length; first += size) {
        const totals = (table: string) => `(SELECT json_build_array(count(*), sum(ordinal)::text, sum(hashtextextended(event_json COLLATE "C", ordinal))::text,
          sum(hashtextextended((encode(event_id, 'hex') || ' ' || encode(action_id, 'hex') || ' ' || action_outcome) COLLATE "C", ordinal))::text)
          FROM ${table} WHERE ordinal BETWEEN $1 AND $2)`;
        const [, one] = await timed(async () => await shipped.query({ text: `SELECT ${totals(source)} AS first, ${totals(sink)} AS second`, values: [first, first + size - 1] }));
        longest.push(one);
      }
    });
    read(`totals in portions of ${String(size)}, ${from}: ${seconds(ms)} s in ${String(longest.length)} statements, the longest ${seconds(Math.max(...longest))} s`);
  };

  test("what a look at a damaged history costs", { timeout: limitMs + 120_000 }, async () => {
    await ask("ALTER SYSTEM SET max_wal_size = '8GB'");
    await ask("SELECT pg_reload_conf()");
    await fillTo(length);
    for (const table of [source, sink]) await ask(`VACUUM (ANALYZE) ${table}`);
    await look(fresh()).catch(() => undefined);
    await measured("whole", "memory", fresh, 9);
    await measured("whole", "disk", fresh, 3);
    for (const size of [65_536, 262_144]) for (const from of ["memory", "disk"] as const) await portions(from, size);

    const [changed, missing] = [Math.floor(length / 3), Math.floor(length * 2 / 3)];
    await ask(`UPDATE ${sink} SET event_json = replace(event_json, '"activation":1', '"activation":2') WHERE ordinal = $1`, [changed]);
    await ask(`CREATE TABLE kept AS SELECT * FROM ${sink} WHERE ordinal = $1`, [missing]);
    await ask(`DELETE FROM ${sink} WHERE ordinal = $1`, [missing]);
    await look(fresh()).catch(() => undefined);
    await measured("two damaged, first look", "memory", fresh, 5);
    await measured("two damaged, first look", "disk", fresh, 3);
    const known = fresh();
    await look(known).catch(() => undefined);
    await measured("two damaged, later look", "memory", () => known, 7);

    await ask(`UPDATE ${sinkHead} SET head = head - 5`);
    await measured("the first record alone", "memory", fresh, 3);
    await measured("the first record alone", "disk", fresh, 2);
    await ask(`UPDATE ${sinkHead} SET head = $1`, [length]);
    await ask(`INSERT INTO ${sink} SELECT * FROM kept`);
    await ask(`UPDATE ${sourceHead} SET head = head - 5`);
    await measured("the second record alone", "memory", fresh, 3);
    await ask(`UPDATE ${sourceHead} SET head = $1`, [length]);

    await ask(`DELETE FROM ${sink} WHERE ordinal > $1`, [length - 10_000]);
    await ask(`UPDATE ${sinkHead} SET head = $1`, [length - 10_000]);
    await measured("two damaged, 10,000 not copied", "memory", () => known, 3);
  });
}

type Recorded = Readonly<{ ordinal: number; event: WorkAuditEvent }>;
type Turn = Readonly<{ instance: string; element: string; actor: string; kind: WorkAuditEvent["action"]["kind"] }>;

/** Whoever does more work has the lower number: person k does a share proportional to 1 / k, so the first of 200 does 17 of 100 tasks. */
function person(rank: number): string {
  return `person-${String(rank).padStart(3, "0")}@example.org`;
}

/**
 * The entries of an installation in the order in which they are recorded. An instance has two User Tasks. Each is claimed, which records
 * one entry, and completed, which records two; one task in 500 is given back once. 200 instances are open at a time, so that the entries of
 * one lie apart. The identities have the lengths that the product gives.
 */
function* workEvents(): Generator<Recorded, never> {
  const random = numbers(1);
  const weights = Array.from({ length: 200 }, (_, index) => 1 / (index + 1));
  const total = weights.reduce((sum, weight) => sum + weight, 0);
  const actorAt = (value: number) => {
    let left = value * total;
    return person(1 + Math.max(0, weights.findIndex((weight) => (left -= weight) < 0)));
  };
  const turnsOfInstance = (): Turn[] => {
    const instance = `start:36:${uuid(random)}:2:17:18:StartEvent_Invoice`;
    return ["Activity_CheckInvoice", "Activity_ApproveInvoice"].flatMap((element): Turn[] => {
      const turn = { instance, element, actor: actorAt(random()) };
      const done: Turn[] = [{ ...turn, kind: "claim" }, { ...turn, kind: "completion" }];
      return random() < 1 / 500 ? [{ ...turn, kind: "claim" }, { ...turn, kind: "release" }, ...done] : done;
    });
  };
  const open = Array.from({ length: 200 }, turnsOfInstance);
  for (let ordinal = 1; ;) {
    const place = Math.floor(random() * open.length);
    const turn = open[place]!.shift();
    if (turn === undefined) {
      open[place] = turnsOfInstance();
      continue;
    }
    const actionId = uuid(random);
    for (const outcome of turn.kind === "claim" ? ["claimed"] : turn.kind === "release" ? ["released"] : ["reserved", "committed"]) {
      yield { ordinal, event: {
        eventId: uuid(random),
        actorId: turn.actor,
        recordedAt: new Date(Date.UTC(2027, 0, 4, 8) + ordinal * 1_000).toISOString(),
        hostingProcessInstanceId: turn.instance,
        taskId: { processInstanceId: turn.instance, elementId: turn.element, activation: 1 },
        action: { kind: turn.kind, actionId, outcome } as WorkAuditEvent["action"],
      } };
      ordinal += 1;
    }
  }
}

/** The same numbers in every run (mulberry32). */
function numbers(seed: number): () => number {
  let state = seed;
  return () => {
    state = (state + 0x6d2b79f5) | 0;
    let mixed = Math.imul(state ^ (state >>> 15), 1 | state);
    mixed = (mixed + Math.imul(mixed ^ (mixed >>> 7), 61 | mixed)) ^ mixed;
    return ((mixed ^ (mixed >>> 14)) >>> 0) / 4_294_967_296;
  };
}

function uuid(random: () => number): string {
  const word = () => Math.floor(random() * 4_294_967_296).toString(16).padStart(8, "0");
  const hex = word() + word() + word() + word();
  return `${hex.slice(0, 8)}-${hex.slice(8, 12)}-4${hex.slice(13, 16)}-8${hex.slice(17, 20)}-${hex.slice(20)}`;
}
