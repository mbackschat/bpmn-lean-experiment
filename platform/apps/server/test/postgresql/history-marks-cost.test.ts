/**
 * Measures looks at a long action history with the reader of before the cures (2d28b2569) and the one under test in turns, and shows on a real
 * database that PostgreSQL counts a record in its index while it cannot read a page of it. It never goes to the main branch. Every line of a
 * result begins with READING. 1,050,000 entries are 700,000 actions.
 *
 * Expected, written before the first run: an undamaged look takes 0.98 to 1.03 times as long as before, since it sends the same one
 * statement. With entries that wait for their copy each look reads and decodes all of them: nothing to notice for 10, 0.1 to 0.3 s for
 * 10,000, 1 to 3 s for 100,000. With one usable record a look takes 1 to 2 times as long as before, 4 to 12 s, since the texts of both
 * records are read. Where the shorter record is the beginning of the longer, before refuses and now shows, in 5 to 15 s.
 * The question for an entry behind the head takes under 20 ms, and read whole tables before.
 *
 * STOP: an undamaged look above 1.10, a statement above 5 s from memory, or a look above 30 s.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { after, before, test } from "node:test";

import { decodeWorkAuditEvent } from "@bpmn-lean/platform-contracts";
import type { WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const isAsked = process.env.BPMN_MEASURE_ACTION_HISTORY === "yes";
const length = 1_050_000;
const limitMs = 18 * 60_000;
const portion = 5_000;
const source = "bpmn_platform.work_audit_outbox";
const sink = "bpmn_platform.audit_work_events";

type Selection = Readonly<{ filters: readonly unknown[]; order: "newestFirst"; afterOrdinal?: number; limit: number }>;
type Reading = Readonly<{ entries: readonly Readonly<{ ordinal: number; kind: string }>[]; completeness: object }>;
type Modules = Readonly<{
  PostgresqlHistoryReader: new (database: unknown, stream: object, wait: object, report: () => void) => Readonly<{ read: (selection: Selection & Readonly<{ isSelfOnly: boolean }>, signal: undefined) => Promise<Reading> }>;
  workStream: object;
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

  const seconds = (ms: number) => (ms / 1_000).toFixed(2);

  /** What a look sent and how long its slowest statement took. */
  let [statements, slowestMs] = [0, 0];
  const watched = {
    query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
      const [result, ms] = await timed(async () => await shipped.query<Row>(query));
      statements += 1;
      slowestMs = Math.max(slowestMs, ms);
      return result;
    },
  };
  /** The reader of `folder`, as its own modules build it. Each look gets a new one, which remembers no damage, if `isFresh`. */
  const readerOf = async (folder: "before/dist" | "dist", isFresh: boolean) => {
    const { PostgresqlHistoryReader } = await compiled<"PostgresqlHistoryReader">(folder, "postgresql-audit-stream");
    const { workStream } = await compiled<"workStream">(folder, "postgresql-audit-repository");
    const { workAuditFilters } = await compiled<"workAuditFilters">(folder, "audit-filter");
    // It waits for no delivery: none comes here.
    const make = () => new PostgresqlHistoryReader(watched, workStream, { limitMs: 0, intervalMs: 50 }, () => undefined);
    const kept = make();
    return async (hasFilter: boolean, place: Readonly<{ afterOrdinal?: number }>) =>
      await (isFresh ? make() : kept).read({ filters: hasFilter ? workAuditFilters({ actorId: person(1), limit: 51 }) : [], order: "newestFirst", limit: 51, isSelfOnly: hasFilter, ...place }, undefined);
  };

  /** One look of each kind in each state of the history, before and now in turns. */
  const states = async (state: string, turns: number, isFromDisk = false) => {
    for (const hasFilter of [false, true]) {
      for (const folder of ["before/dist", "dist"] as const) {
        const look = await readerOf(folder, false);
        const took: number[] = [];
        [statements, slowestMs] = [0, 0];
        let said = "";
        for (let turn = 0; turn < turns && performance.now() < endsAtMs; turn += 1) {
          if (isFromDisk) await evict();
          const [shown, ms] = await timed(async () => await look(hasFilter, {}).then(
            ({ entries, completeness }) => `${String(entries.length)} entries from ${String(entries[0]?.ordinal)}, ${JSON.stringify(completeness)}`,
            (error: unknown) => `REFUSED ${told(error)}`));
          took.push(ms);
          said = shown;
        }
        read(`${state}, ${hasFilter ? "with an actor" : "without a filter"}, ${folder === "dist" ? "now" : "before"}: ${took.map(seconds).join(", ")} s, ${String(statements)} statements in all, the slowest ${seconds(slowestMs)} s; ${said}`);
      }
    }
  };
  const told = (error: unknown): string => error instanceof Error ? `${error.message.slice(0, 90)}${error.cause === undefined ? "" : ` <- ${told(error.cause)}`}` : String(error).slice(0, 90);

  /** Whole looks of `entries` entries with the reader of before and the one under test in turns. Both read the same page and decode it. */
  const comparedOnce = async (entries: number, turns: number) => {
    const [old, now] = [await readerOf("before/dist", false), await readerOf("dist", false)];
    const middle = (values: readonly number[]) => values.toSorted((left, right) => left - right)[Math.floor(values.length / 2)]!;
    const range = (values: readonly number[]) => `${middle(values).toFixed(1)} (${Math.min(...values).toFixed(1)} to ${Math.max(...values).toFixed(1)}) ms`;
    for (const [filter, hasFilter] of [["without a filter", false], ["with an actor", true]] as const) {
      for (const [page, place] of [["first page", {}], ["a later page", { afterOrdinal: Math.floor(entries / 2) }]] as const) {
        const shown = await old(hasFilter, place);
        assert.deepEqual(await now(hasFilter, place), shown);
        assert.equal(shown.entries.length, 51);
        const [oldMs, nowMs]: [number[], number[]] = [[], []];
        statements = 0;
        for (let turn = 0; turn < turns && performance.now() < endsAtMs; turn += 1) {
          oldMs.push((await timed(async () => await old(hasFilter, place)))[1]);
          nowMs.push((await timed(async () => await now(hasFilter, place)))[1]);
        }
        const ofEach = statements / (2 * oldMs.length);
        const half = Math.ceil(oldMs.length / 2);
        const ratio = middle(nowMs) / middle(oldMs);
        read(`whole look, ${String(entries)} entries, memory, ${filter}, ${page}: before ${range(oldMs)}, now ${range(nowMs)}, ratio ${ratio.toFixed(2)}${ratio > 1.1 ? " ABOVE 1.10" : ""}; ${String(oldMs.length)} turns each, ${String(ofEach)} statement a look; second half of before to its first ${(middle(oldMs.slice(half)) / middle(oldMs.slice(0, half))).toFixed(2)}`);
      }
    }
  };

  /** A comparison that fails is told and keeps nothing else from being measured. */
  const compared = async (entries: number, turns: number) => {
    await comparedOnce(entries, turns).catch((error: unknown) => { read(`whole look, ${String(entries)} entries: NOT COMPARED, ${String(error).slice(0, 300)}`); });
  };

  /** PostgreSQL's own word on a statement: its plan, or what it refuses. */
  const explained = async (what: string, text: string) => {
    const [lines, ms] = await timed(async () => await ask(`EXPLAIN (ANALYZE, BUFFERS, COSTS OFF, TIMING OFF) ${text}`).catch((error: unknown) => [{ "QUERY PLAN": `REFUSED ${told(error)} ${String((error as { code?: unknown }).code)}` }]));
    read(`${what}: ${ms.toFixed(0)} ms`);
    for (const line of lines) read(`  ${String(line["QUERY PLAN"])}`);
  };
  const setHead = async (table: "work_audit_source_head" | "audit_work_sink_head", head: number) => { await ask(`UPDATE bpmn_platform.${table} SET head = $1`, [head]); };
  const heads = "bpmn_platform.work_audit_source_head AS source_head CROSS JOIN bpmn_platform.audit_work_sink_head AS sink_head";

  test("what a look at a long history costs in each of its states, before and now", { timeout: limitMs + 120_000 }, async () => {
    await ask("ALTER SYSTEM SET max_wal_size = '8GB'");
    await ask("SELECT pg_reload_conf()");
    await fillTo(1_000);
    for (const table of [source, sink]) await ask(`VACUUM (ANALYZE) ${table}`);
    await compared(1_000, 201);
    await fillTo(length);
    for (const table of [source, sink]) await ask(`VACUUM (ANALYZE) ${table}`);
    await (await readerOf("dist", true))(true, {}).catch(() => undefined);
    await compared(length, 15);

    const behind = (isNow: boolean) => `SELECT ${[[source, "source_head"], [sink, "sink_head"]].map(([table, head]) => isNow
      ? `COALESCE((SELECT max(ordinal) FROM ${table}) > ${head}.head, false)` : `EXISTS (SELECT 1 FROM ${table} WHERE ordinal > ${head}.head)`).join(" OR ")} AS exceeds FROM ${heads}`;
    for (const from of ["memory", "disk"]) {
      for (const isNow of [false, true]) {
        if (from === "disk") await evict();
        await explained(`an entry behind the head, ${from}, ${isNow ? "now" : "before"}`, behind(isNow));
      }
    }

    for (const waiting of [10, 10_000, 100_000]) {
      await ask(`DELETE FROM ${sink} WHERE ordinal > $1`, [length - waiting]);
      await setHead("audit_work_sink_head", length - waiting);
      await states(`${String(waiting)} entries wait for their copy`, 3);
    }
    await ask(`VACUUM (ANALYZE) ${sink}`);
    const kept = length - 100_000;
    await setHead("audit_work_sink_head", 1);
    await states("only the first record can be used", 3);
    await states("only the first record can be used, from disk", 1, true);
    await setHead("audit_work_sink_head", kept);
    await setHead("work_audit_source_head", 1);
    await states("only the second record can be used", 3);

    await ask(`DELETE FROM ${source} WHERE ordinal > 500000`);
    await setHead("work_audit_source_head", 500_000);
    for (const table of [source, sink]) await ask(`VACUUM (ANALYZE) ${table}`);
    await states("the first record is the beginning of the second", 2);

    // One page of the second record is overwritten beneath the database, as a failing disk does.
    const count = `SELECT count(*), min(ordinal), max(ordinal), sum(ordinal) FROM ${sink}`;
    await explained("the count of the second record, whole", count);
    const [{ path } = { path: undefined }] = await ask("SELECT pg_relation_filepath($1::regclass) AS path", [sink]);
    assert.match(String(path), /^base\/\d+\/\d+$/u);
    await evict();
    await ask(`COPY (SELECT 1) TO PROGRAM 'dd if=/dev/urandom of=${String(path)} bs=8192 seek=1000 count=1 conv=notrunc status=none'`);
    await explained("the count of the second record with a page that cannot be read", count);
    await explained("the texts of the second record with that page", `SELECT count(*) FROM ${sink} WHERE strpos(event_json, 'nothing') > 0`);
    await states("a page of the second record cannot be read", 2);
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
