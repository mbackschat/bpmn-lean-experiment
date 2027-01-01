/**
 * Measures a whole history with the reader of before (f25e8cec) and the one under test in turns, and what the daily check of a long history
 * costs as built, with the limits of the recovery Worker: it never goes to the main branch. Every line of a result begins with READING.
 * 1,050,000 entries are 700,000 actions.
 *
 * Expected, written before the first run: a whole look takes 1.00 to 1.03 times as long as before, and STOP above 1.10. The check takes
 * one to two minutes in all of reading and judging, in attempts of five seconds each, and nothing
 * else of the Worker runs for up to 40 ms at a time.
 *
 * STOP: a statement takes more than 2.5 s, or the Worker stands still for more than 200 ms at a time.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { monitorEventLoopDelay } from "node:perf_hooks";
import { after, before, test } from "node:test";

import { ActionHistoryCheck, PostgresqlAuditRepository, readActionHistoryCheck } from "@bpmn-lean/platform-audit";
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

type Selection = Readonly<{ filters: readonly unknown[]; order: "newestFirst"; afterOrdinal?: number; limit: number }>;
type Reading = Readonly<{ entries: readonly Readonly<{ ordinal: number; kind: string }>[] }>;
type Modules = Readonly<{
  readPostgresqlAuditStream: (database: unknown, stream: object, selection: Selection, wait: object, signal: undefined) => Promise<readonly PostgresqlRow[]>;
  PostgresqlHistoryReader: new (database: unknown, stream: object, wait: object, report: () => void) => Readonly<{ read: (selection: Selection & Readonly<{ isSelfOnly: boolean }>, signal: undefined) => Promise<Reading> }>;
  workStream: Readonly<{ decodeRow: (row: PostgresqlRow) => Readonly<{ ordinal: number }>; unavailable: (cause?: unknown) => Error }>;
  workAuditFilters: (query: Readonly<{ actorId: string; limit: number }>) => readonly unknown[];
}>;
/** A module of the audit's compiled `folder`. The package does not export them. */
const compiled = async <Name extends keyof Modules>(folder: "before/dist" | "dist", file: string): Promise<Pick<Modules, Name>> =>
  await import(new URL(`../../../../foundation/audit/${folder}/${file}.js`, import.meta.url).href) as Pick<Modules, Name>;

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

  const fresh = () => new PostgresqlAuditRepository(watched);

  /** Whole looks of `entries` entries with the reader of before and the one under test in turns. Both read the same page and decode it. */
  const comparedOnce = async (entries: number, turns: number) => {
    const { readPostgresqlAuditStream } = await compiled<"readPostgresqlAuditStream">("before/dist", "postgresql-audit-stream");
    const { PostgresqlHistoryReader } = await compiled<"PostgresqlHistoryReader">("dist", "postgresql-audit-stream");
    const { workStream } = await compiled<"workStream">("dist", "postgresql-audit-repository");
    const { workAuditFilters } = await compiled<"workAuditFilters">("dist", "audit-filter");
    const sent: PostgresqlQuery[] = [];
    const recorded = { query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await shipped.query<Row>(query); } };
    const wait = { limitMs: 2_000, intervalMs: 100 };
    const reader = new PostgresqlHistoryReader(recorded, workStream, wait, () => { read("UNEXPECTED damage"); });
    const before = { ...workStream, contradicted: workStream.unavailable };
    const middle = (values: readonly number[]) => values.toSorted((left, right) => left - right)[Math.floor(values.length / 2)]!;
    const range = (values: readonly number[]) => `${middle(values).toFixed(1)} (${Math.min(...values).toFixed(1)} to ${Math.max(...values).toFixed(1)}) ms`;
    for (const [filter, filters] of [["without a filter", []], ["with an actor", workAuditFilters({ actorId: person(1), limit: 51 })]] as const) {
      for (const [page, place] of [["first page", {}], ["a later page", { afterOrdinal: Math.floor(entries / 2) }]] as const) {
        const selection = { filters, order: "newestFirst", limit: 51, ...place } as const;
        const old = async () => (await readPostgresqlAuditStream(recorded, before, selection, wait, undefined)).map((row) => workStream.decodeRow(row).ordinal);
        const now = async () => (await reader.read({ ...selection, isSelfOnly: true }, undefined)).entries.map(({ ordinal, kind }) => kind === "whole" ? ordinal : kind);
        const shown = await old();
        assert.deepEqual(await now(), shown);
        assert.equal(shown.length, 51);
        const [oldMs, nowMs]: [number[], number[]] = [[], []];
        sent.length = 0;
        for (let turn = 0; turn < turns && performance.now() < endsAtMs; turn += 1) {
          oldMs.push((await timed(old))[1]);
          nowMs.push((await timed(now))[1]);
        }
        const statements = sent.length / (2 * oldMs.length);
        const half = Math.ceil(oldMs.length / 2);
        const ratio = middle(nowMs) / middle(oldMs);
        read(`whole look, ${String(entries)} entries, memory, ${filter}, ${page}: before ${range(oldMs)}, now ${range(nowMs)}, ratio ${ratio.toFixed(2)}${ratio > 1.1 ? " ABOVE 1.10" : ""}; ${String(oldMs.length)} turns each, ${String(statements)} statement a look; second half of before to its first ${(middle(oldMs.slice(half)) / middle(oldMs.slice(0, half))).toFixed(2)}`);
        // Each look is this one statement, so what costs more stands in its plan.
        if (ratio > 1.1) for (const [which, { text, values = [] }] of [["before", sent[0]!], ["now", sent[1]!]] as const) {
          for (const line of await ask(`EXPLAIN (ANALYZE, BUFFERS, COSTS OFF) ${text}`, values)) read(`  plan ${which}: ${String(line["QUERY PLAN"])}`);
        }
      }
    }
  };

  /** A comparison that fails is told and keeps nothing else from being measured. */
  const compared = async (entries: number, turns: number) => {
    await comparedOnce(entries, turns).catch((error: unknown) => { read(`whole look, ${String(entries)} entries: NOT COMPARED, ${String(error).slice(0, 300)}`); });
  };

  /** One check from its beginning to its end, each attempt with the ten seconds that the Worker gives it. */
  const check = async (from: "memory" | "disk") => {
    await ask("DELETE FROM bpmn_platform.action_history_checks");
    if (from === "disk") await evict();
    const checks = new ActionHistoryCheck(watched);
    const standstill = monitorEventLoopDelay({ resolution: 1 });
    taken.length = 0;
    const attempts: number[] = [];
    let damage: string | null = null;
    standstill.enable();
    for (let isRunning = true; isRunning && performance.now() < endsAtMs;) {
      const [step, ms] = await timed(async () => await checks.step(Buffer.from("work"), { deadlineEpochMs: Date.now() + 10_000, signal: new AbortController().signal }));
      await shipped.transaction(step.apply);
      attempts.push(ms);
      damage = step.damage?.diagnosis.slice(0, 50) ?? null;
      isRunning = (await ask("SELECT 1 AS running FROM bpmn_platform.action_history_checks WHERE history = 'work' AND through_ordinal IS NOT NULL")).length > 0;
    }
    standstill.disable();
    const [stored] = await ask("SELECT result_entries, result_damaged, result_missing, result_compared FROM bpmn_platform.action_history_checks WHERE history = 'work'");
    read(`the daily check, ${from}: ${seconds(attempts.reduce((all, ms) => all + ms, 0))} s in ${String(attempts.length)} attempts, the longest ${seconds(Math.max(...attempts))} s; ${String(taken.length)} statements, the longest ${seconds(Math.max(...taken))} s; stands still for up to ${(standstill.max / 1e6).toFixed(0)} ms, in 99 of 100 cases ${(standstill.percentile(99) / 1e6).toFixed(0)} ms; ${JSON.stringify(stored)}, ${String(damage)}`);
  };

  test("what the daily check of a long history costs", { timeout: limitMs + 120_000 }, async () => {
    await ask("ALTER SYSTEM SET max_wal_size = '8GB'");
    await ask("SELECT pg_reload_conf()");
    await fillTo(1_000);
    for (const table of [source, sink]) await ask(`VACUUM (ANALYZE) ${table}`);
    await compared(1_000, 201);
    await fillTo(length);
    for (const table of [source, sink]) await ask(`VACUUM (ANALYZE) ${table}`);
    await look(fresh()).catch(() => undefined);
    await compared(length, 15);
    await check("memory");
    await check("disk");
    await ask(`UPDATE ${sink} SET event_json = '{' WHERE ordinal = $1`, [Math.floor(length / 3)]);
    await ask(`UPDATE ${source} SET event_json = '{' WHERE ordinal = $1`, [Math.floor(length / 3)]);
    await ask(`DELETE FROM ${sink} WHERE ordinal = $1`, [Math.floor(length * 2 / 3)]);
    await check("memory");
    assert.deepEqual(await readActionHistoryCheck(shipped), null, "the other history was not checked");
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
