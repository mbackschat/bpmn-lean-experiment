/**
 * Measures what one look at the action history costs today and when it has to name a damaged entry. It belongs to that decision and never
 * to the main branch. Every line of a result begins with READING.
 *
 * Today a look compares the totals of both records of all entries, so it knows that one differs and not which. To name it, the same
 * totals are formed for blocks of 1,024 entries. That is measured in three forms, each on the same rows and with the same answer:
 *   plain   GROUP BY the block. PostgreSQL takes every entry for a block of its own, so it may sort all event texts on the disk.
 *   fenced  the same, with the block computed in a subquery of its own, for which PostgreSQL assumes 200 blocks.
 *   ranges  one reading by the key for each block, which PostgreSQL does not share among several processes.
 * `today` is the statement that the shipped reader sends, taken from it. It runs twice in each turn, and the ratio of the two is the noise.
 *
 * Expected, written before the first run: at 1,050,000 entries today 0.6 to 1.0 s from memory and 4 to 5.5 s from the disk. fenced 1.03 to
 * 1.15 times that from memory and 1.00 to 1.05 times from the disk. ranges 1.5 to 3 times from memory. plain between fenced and 10 times.
 *
 * STOP: the best form takes more than 1.10 times today's look, as the median of the turns, at any length where today's look takes 50 ms
 * or more, from memory or from the disk. Then nothing is built before the owner was asked again. Below 50 ms the ratio is told and decides
 * nothing. Where the noise itself leaves 0.95 to 1.05, the reading decides nothing either, and the run is repeated.
 *
 * `after a difference` is the other way of the design: the look stays as today, and only if its totals differ are the blocks formed. A whole
 * history then costs what it costs today, and a damaged one, which today is refused after the same time, the sum that is told here.
 */
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { after, before, test } from "node:test";

import { PostgresqlAuditRepository } from "@bpmn-lean/platform-audit";
import { decodeWorkAuditEvent, OperatorAuditMaximumEventsPerStream, OperatorAuditMaximumStoredJsonBytesPerStream } from "@bpmn-lean/platform-contracts";
import type { WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const isAsked = process.env.BPMN_MEASURE_ACTION_HISTORY === "yes";
/** Two actions, a claim and a completion, record three entries: 7,000, 70,000 and 700,000 actions. */
const lengths = [10_500, 105_000, 1_050_000] as const;
/** A full run is far below it. Whatever is left when it has passed is told as not measured. */
const limitMs = 14 * 60_000;
const portion = 5_000;
const blockBits = 10;
const source = "bpmn_platform.work_audit_outbox";
const sink = "bpmn_platform.audit_work_events";

type Form = "today" | "plain" | "fenced" | "ranges" | "today again";
const forms: readonly Form[] = ["today", "plain", "fenced", "ranges", "today again"];

const read = (line: string) => { console.log(`READING ${line}`); };
const shown = (value: number) => value.toFixed(value < 10 ? 2 : 0);
const sorted = (values: readonly number[]) => values.toSorted((left, right) => left - right);
const middle = (values: readonly number[]) => sorted(values)[Math.floor(values.length / 2)] ?? Number.NaN;
const spread = (values: readonly number[]) => `${shown(middle(values))} (${shown(Math.min(...values))} to ${shown(Math.max(...values))})`;

if (baseUrl === undefined || !isAsked) {
  test("the cost of a look requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL or BPMN_MEASURE_ACTION_HISTORY is not set" });
} else {
  const database = migratedDatabase(baseUrl, "action-history-cost");
  /** Waits for the end of what the product would break off after five seconds. */
  const patient = createPostgresqlRuntime({
    connectionString: database.connectionString, applicationName: "action-history-measurement", maxConnections: 1, connectionTimeoutMs: 5_000, idleTimeoutMs: 60_000,
    queryTimeoutMs: 120_000, statementTimeoutMs: 120_000, lockTimeoutMs: 5_000, idleInTransactionSessionTimeoutMs: 60_000,
  });
  const ask = async (text: string, values: readonly unknown[] = []): Promise<readonly PostgresqlRow[]> => (await patient.query({ text, values })).rows;
  const endsAtMs = performance.now() + limitMs;
  const isOver = () => performance.now() > endsAtMs;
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

  /** The statement of the shipped reader, with what it is made of. */
  const shippedStatement = async (look: (repository: PostgresqlAuditRepository) => Promise<unknown>): Promise<Required<PostgresqlQuery>> => {
    const sent: PostgresqlQuery[] = [];
    const watched = {
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent.push(query); return await patient.query<Row>(query); },
      transaction: async () => assert.fail("a look opens no transaction"),
    } as unknown as Pick<PostgresqlRuntime, "query" | "transaction">;
    await look(new PostgresqlAuditRepository(watched));
    assert.equal(sent.length, 1);
    return { text: sent[0]!.text, values: sent[0]!.values ?? [] } as Required<PostgresqlQuery>;
  };

  const ordinalsOf = (rows: readonly PostgresqlRow[]) => JSON.stringify(rows.flatMap(({ ordinal }) => ordinal === null ? [] : [ordinal]));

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

  const planOf = async ({ text, values = [] }: PostgresqlQuery): Promise<string> => {
    const [row] = await ask(`EXPLAIN (ANALYZE, BUFFERS, TIMING OFF, FORMAT JSON) ${text}`, values);
    const nodes: string[] = [];
    let spilled = 0;
    const visit = (node: PlanNode) => {
      if (/Aggregate|Sort|Gather|Scan|Join/u.test(node["Node Type"])) nodes.push(`${node["Node Type"]}${node["Relation Name"] === undefined ? "" : ` ${node["Relation Name"]}`}`);
      spilled = Math.max(spilled, node["Temp Written Blocks"] ?? 0);
      for (const child of node.Plans ?? []) visit(child);
    };
    visit((row as unknown as { "QUERY PLAN": [{ Plan: PlanNode }] })["QUERY PLAN"][0].Plan);
    return `${String(spilled)} blocks written to temporary files; ${nodes.reduce((all, node) => `${all} < ${node}`)}`;
  };

  test("what a look costs", { timeout: limitMs + 120_000 }, async () => {
    await ask("ALTER SYSTEM SET max_wal_size = '8GB'");
    await ask("SELECT pg_reload_conf()");
    for (const length of lengths) {
      const [, fillMs] = await timed(async () => { await fillTo(length); });
      const looks = await looksAt(length);
      // Nobody renews PostgreSQL's estimates the moment a history has grown, and a form must not depend on them.
      if (!isOver()) await measure(`${String(length)} entries, estimates of before`, "memory", looks.slice(0, 1), 3);
      const [, vacuumMs] = await timed(async () => { for (const table of [source, sink]) await ask(`VACUUM (ANALYZE) ${table}`); });
      const [sizes] = await ask("SELECT pg_table_size($1::regclass)::text AS source, pg_table_size($2::regclass)::text AS sink", [source, sink]);
      read(`${String(length)} entries stored in ${shown(fillMs / 1_000)} s, cleaned in ${shown(vacuumMs / 1_000)} s; bytes ${JSON.stringify(sizes)}`);
      const isLong = length === lengths.at(-1);
      await measure(`${String(length)} entries`, "memory", looks, isLong ? 11 : 31);
      await measure(`${String(length)} entries`, "disk", isLong ? looks.slice(0, 2) : looks, 5);
      if (isLong && !isOver()) {
        const all = statementsOf(looks[0]!.statement);
        for (const form of forms.slice(0, 4)) await guarded(`plan of ${form}`, async () => { read(`plan of ${form}: ${await planOf(all[form])}`); });
      }
    }
    await measureDamage(lengths.at(-1)!);
  });

  type Look = Readonly<{ name: string; statement: Required<PostgresqlQuery>; answer: string }>;
  const looksAt = async (length: number): Promise<readonly Look[]> => {
    const [middleEntry] = await ask(`SELECT convert_from(hosting_process_instance_id, 'UTF8') AS instance FROM ${sink} WHERE ordinal = $1`, [Math.floor(length / 2)]);
    const limits = { maxEvents: OperatorAuditMaximumEventsPerStream, maxStoredBytes: OperatorAuditMaximumStoredJsonBytesPerStream };
    const asked: readonly (readonly [string, (repository: PostgresqlAuditRepository) => Promise<unknown>])[] = [
      ["a person's own actions", async (repository) => await repository.search({ actorId: person(1), order: "newestFirst", limit: 51 })],
      ["all of one instance", async (repository) => await repository.snapshotHostingProcessInstance(String(middleEntry!.instance), limits)],
      ["a person's releases", async (repository) => await repository.search({ actorId: person(1), actionKind: "release", order: "newestFirst", limit: 51 })],
    ];
    const looks: Look[] = [];
    for (const [name, look] of asked) {
      const statement = await shippedStatement(look);
      looks.push({ name, statement, answer: ordinalsOf(await ask(statement.text, statement.values)) });
    }
    return looks;
  };

  const guarded = async (what: string, run: () => Promise<void>) => {
    try { await run(); } catch (error: unknown) { read(`${what} FAILED: ${error instanceof Error ? error.message : String(error)}`); }
  };

  /** Each turn runs every form once and begins with another one, so that a slow moment of the machine meets each of them. */
  async function measure(history: string, from: "memory" | "disk", looks: readonly Look[], turns: number): Promise<void> {
    for (const { name, statement, answer } of looks) {
      const all = statementsOf(statement);
      const taken = new Map<Form, number[]>(forms.map((form) => [form, []]));
      const dropped = new Set<Form>();
      let done = 0;
      if (from === "memory") await ask(statement.text, statement.values);
      for (let turn = 0; turn < turns && !isOver(); turn += 1) {
        for (let place = 0; place < forms.length; place += 1) {
          const form = forms[(turn + place) % forms.length]!;
          if (dropped.has(form)) continue;
          try {
            if (from === "disk") await evict();
            const [rows, ms] = await timed(async () => await ask(all[form].text, all[form].values));
            assert.equal(ordinalsOf(rows), answer, "another answer than today's");
            if (form !== "today" && form !== "today again") requireWhole(rows[0]!, filled);
            taken.get(form)!.push(ms);
          } catch (error: unknown) {
            dropped.add(form);
            read(`${history}, ${from}, ${name}, ${form} FAILED: ${error instanceof Error ? error.message : String(error)}`);
          }
        }
        done += 1;
        // A form that is out of the question does not take the time of the others.
        for (const form of ["plain", "ranges"] as const) {
          if (done === 2 && !dropped.has(form) && Math.min(...taken.get(form)!) > 2 * Math.max(...taken.get("today")!)) {
            dropped.add(form);
            read(`${history}, ${from}, ${name}, ${form} dropped after two turns: ${spread(taken.get(form)!)} ms`);
          }
        }
      }
      const today = taken.get("today")!;
      const again = taken.get("today again")!;
      if (today.length !== done || again.length !== done || done === 0) { read(`${history}, ${from}, ${name}: not measured`); continue; }
      const noise = again.map((ms, turn) => ms / today[turn]!);
      const isQuiet = middle(noise) >= 0.95 && middle(noise) <= 1.05;
      read(`${history}, ${from}, ${name}, today: ${spread([...today, ...again])} ms in ${String(done)} of ${String(turns)} turns; noise ${spread(noise)}`);
      for (const form of ["plain", "fenced", "ranges"] as const) {
        const ms = taken.get(form)!;
        if (dropped.has(form) || ms.length !== done) continue;
        const ratios = ms.map((one, turn) => one / ((today[turn]! + again[turn]!) / 2));
        const verdict = middle(today) < 50 ? "decides nothing, below 50 ms" : !isQuiet ? "decides nothing, too much noise" : middle(ratios) > 1.1 ? "STOP" : "within a tenth";
        read(`${history}, ${from}, ${name}, ${form}: ${spread(ms)} ms; times today ${spread(ratios)}: ${verdict}`);
      }
    }
  }

  /** One entry is changed in the second record and one is missing there. The blocks have to name both, and a second statement the entries. */
  async function measureDamage(length: number): Promise<void> {
    const [changed, missing] = [Math.floor(length / 3), Math.floor(length * 2 / 3)];
    await guarded("damaged history", async () => {
      const [look] = await looksAt(length);
      await ask(`UPDATE ${sink} SET event_json = replace(event_json, '"activation":1', '"activation":2') WHERE ordinal = $1`, [changed]);
      await ask(`DELETE FROM ${sink} WHERE ordinal = $1`, [missing]);
      const all = statementsOf(look!.statement);
      const [wholeLook, blocks, entries]: [number[], number[], number[]] = [[], [], []];
      for (let turn = 0; turn < 7 && !isOver(); turn += 1) {
        const [refused, todayMs] = await timed(async () => await ask(all.today.text, all.today.values));
        assert.equal(refused[0]!.exact_coverage, false);
        const [rows, blocksMs] = await timed(async () => await ask(all.fenced.text, all.fenced.values));
        const differing = JSON.parse(String(rows[0]!.differing)) as number[];
        assert.deepEqual(differing, [changed, missing].map((ordinal) => ordinal >> blockBits));
        const [named, entriesMs] = await timed(async () => await ask(differingEntriesSql, [differing.map((block) => block * 2 ** blockBits)]));
        assert.deepEqual(sorted(named.map(({ ordinal }) => Number(ordinal))), [changed, missing]);
        wholeLook.push(todayMs);
        blocks.push(blocksMs);
        entries.push(entriesMs);
      }
      const sum = wholeLook.map((ms, turn) => ms + blocks[turn]! + entries[turn]!);
      read(`${String(length)} entries, two of them damaged, memory: today refused after ${spread(wholeLook)} ms; blocks ${spread(blocks)} ms; naming the two entries ${spread(entries)} ms; after a difference ${spread(sum)} ms`);
    });
  }
}

type PlanNode = Readonly<{ "Node Type": string; "Relation Name"?: string; "Temp Written Blocks"?: number; Plans?: readonly PlanNode[] }>;

/** What a whole history has to show: nothing differs, and each record has every entry up to its head once. */
function requireWhole(status: PostgresqlRow, head: number): void {
  const ordinals = String(BigInt(head) * (BigInt(head) + 1n) / 2n);
  const { differing, source_count, source_first, source_last, source_sum, sink_count, sink_first, sink_last, sink_sum } = status;
  assert.deepEqual([differing, source_count, source_first, source_last, source_sum, sink_count, sink_first, sink_last, sink_sum],
    [null, String(head), "1", String(head), ordinals, String(head), "1", String(head), ordinals]);
}

/** The part of `text` between two others, of which the first occurs once. */
function between(text: string, begin: string, end: string): string {
  const parts = text.split(begin);
  assert.equal(parts.length, 2, `the shipped statement has one "${begin}"`);
  const at = parts[1]!.indexOf(end);
  assert.notEqual(at, -1, `the shipped statement has "${end}" behind it`);
  return parts[1]!.slice(0, at);
}

/** The forms of one look. All are made of the parts of the shipped statement, so that they hash, filter and return the same. */
function statementsOf(shipped: Required<PostgresqlQuery>): Readonly<Record<Form, Required<PostgresqlQuery>>> {
  const { text, values } = shipped;
  const heads = between(text, "WITH ", ", source_totals AS");
  const delivered = "(SELECT sink_head BETWEEN through_head AND source_head FROM heads)";
  const contradicts = between(text, "COALESCE(bool_or(", "), false) AS filter_contradicted");
  const asked = between(text, "array_agg(ordinal) FILTER (WHERE ", ") AS asked");
  const page = between(text, "ARRAY(SELECT unnest(asked) AS asked_ordinal ", ") AS page");
  const pages = between(text, "pages AS MATERIALIZED (", "\n    )");
  const selected = between(text, "LEFT JOIN LATERAL (", ") AS selected ON true");
  const order = text.slice(text.lastIndexOf("ORDER BY selected."));
  const totals = (side: "source" | "sink") => `count(*) AS entries, count(*) FILTER (WHERE ordinal <= (SELECT sink_head FROM heads)) AS compared,
        min(ordinal) AS first_ordinal, max(ordinal) AS last_ordinal, sum(ordinal) AS ordinals,
        ${between(text, `AS ${side}_sum,`, ` AS ${side}_events`).trim()} AS texts,
        ${between(text, `AS ${side}_events,`, ` AS ${side}_identities`).trim()} AS identities`;
  const ofSink = `${totals("sink")}, COALESCE(bool_or(${contradicts}), false) AS contradicted, array_agg(ordinal) FILTER (WHERE ${asked}) AS asked`;
  const [sourceColumns, sinkColumns] = ["ordinal, event_json, event_id, action_id, action_outcome",
    "ordinal, event_json, event_id, action_id, action_outcome, actor_id, hosting_process_instance_id, task_process_instance_id, action_kind"];
  const grouped = (aggregates: string, columns: string, table: string, fence: string) => `
      SELECT block, ${aggregates}
      FROM (SELECT ordinal >> ${String(blockBits)} AS block, ${columns} FROM ${table} WHERE ${delivered} ${fence}) AS stored
      GROUP BY block`;
  const ranged = (aggregates: string, table: string) => `
      SELECT listed.block, part.*
      FROM (SELECT generate_series(0::bigint, (SELECT sink_head FROM heads) >> ${String(blockBits)}) AS block) AS listed
      CROSS JOIN LATERAL (
        SELECT ${aggregates} FROM ${table}
        WHERE ordinal >= (listed.block << ${String(blockBits)}) AND ordinal < ((listed.block + 1) << ${String(blockBits)}) AND ${delivered}
      ) AS part`;
  const blockwise = (sourceBlocks: string, sinkBlocks: string): Required<PostgresqlQuery> => ({ text: `
    WITH ${heads}, source_blocks AS MATERIALIZED (${sourceBlocks}
    ), sink_blocks AS MATERIALIZED (${sinkBlocks}
    ), compared AS MATERIALIZED (
      SELECT sum(source.entries)::text AS source_count, min(source.first_ordinal)::text AS source_first, max(source.last_ordinal)::text AS source_last, sum(source.ordinals)::text AS source_sum,
        sum(sink.entries)::text AS sink_count, min(sink.first_ordinal)::text AS sink_first, max(sink.last_ordinal)::text AS sink_last, sum(sink.ordinals)::text AS sink_sum,
        to_json(array_agg(block ORDER BY block) FILTER (WHERE COALESCE(sink.contradicted, false)
          OR (source.compared, source.texts, source.identities) IS DISTINCT FROM (sink.compared, sink.texts, sink.identities)))::text AS differing
      FROM source_blocks AS source FULL JOIN sink_blocks AS sink USING (block)
    ), sink_totals AS MATERIALIZED (
      SELECT ARRAY(SELECT unnest(asked) AS asked_ordinal FROM sink_blocks ${page}) AS page
    ), pages AS MATERIALIZED (${pages}
    )
    SELECT heads.source_head::text AS source_head, heads.sink_head::text AS sink_head, compared.*, page_ordinals, selected.*
    FROM heads CROSS JOIN compared CROSS JOIN pages
    LEFT JOIN LATERAL (${selected}) AS selected ON true
    ${order}`, values } as Required<PostgresqlQuery>);
  return {
    today: shipped,
    "today again": shipped,
    plain: blockwise(grouped(totals("source"), sourceColumns, source, ""), grouped(ofSink, sinkColumns, sink, "")),
    fenced: blockwise(grouped(totals("source"), sourceColumns, source, "OFFSET 0"), grouped(ofSink, sinkColumns, sink, "OFFSET 0")),
    ranges: blockwise(ranged(totals("source"), source), ranged(ofSink, sink)),
  };
}

/** The entries of the blocks that begin at $1 and are not the same in both records. */
const differingEntriesSql = `
  WITH firsts AS (SELECT unnest($1::bigint[]) AS first_ordinal),
  source_rows AS MATERIALIZED (
    SELECT stored.* FROM firsts CROSS JOIN LATERAL (
      SELECT ordinal, event_id, action_id, action_outcome, event_json FROM ${source}
      WHERE ordinal >= first_ordinal AND ordinal < first_ordinal + ${String(2 ** blockBits)}) AS stored
  ), sink_rows AS MATERIALIZED (
    SELECT stored.* FROM firsts CROSS JOIN LATERAL (
      SELECT ordinal, event_id, action_id, action_outcome, event_json FROM ${sink}
      WHERE ordinal >= first_ordinal AND ordinal < first_ordinal + ${String(2 ** blockBits)}) AS stored
  )
  SELECT COALESCE(first_record.ordinal, second_record.ordinal)::text AS ordinal, first_record.event_json AS first_text, second_record.event_json AS second_text
  FROM source_rows AS first_record FULL JOIN sink_rows AS second_record ON second_record.ordinal = first_record.ordinal
  WHERE (first_record.event_id, first_record.action_id, first_record.action_outcome, first_record.event_json)
    IS DISTINCT FROM (second_record.event_id, second_record.action_id, second_record.action_outcome, second_record.event_json)`;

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
