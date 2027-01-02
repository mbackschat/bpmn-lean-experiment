/** What a look at the action history shows of damage done beneath the product: each damaged entry marked in its place, and all others. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { ActionHistoryCheck, AuditStreamUnavailableError, IncidentAuditStreamUnavailableError, PostgresqlAuditRepository, PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import type { HistoryEntry, HistoryReading } from "@bpmn-lean/platform-audit";
import { isHistoryWhole } from "@bpmn-lean/platform-contracts";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { cancellationItem, incidentItem, releaseItem, wholeEvents, workItem } from "../support/audit-repository-contract.ts";
import type { AuditRepositoryHarness } from "../support/audit-repository-contract.ts";
import { createHarness, createOwnDatabase, filledBeforeIndexed, storedStreams } from "../support/postgresql-audit-harness.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const limits = { maxEvents: 10, maxStoredBytes: 100_000 };
type Shown = HistoryReading<Readonly<{ eventId: string; actorId: string }>>;

/** `first` shows the first of three entries and not the damaged second, `all` shows each that names `person`. */
const streams = [
  {
    ...storedStreams.work, name: "task actions", unavailable: AuditStreamUnavailableError, actor: "actor", item: workItem, seesOthers: false,
    first: ({ work }: AuditRepositoryHarness): Promise<Shown> => work.search({ actorId: "actor", limit: 1 }),
    all: ({ work }: AuditRepositoryHarness, person = "actor"): Promise<Shown> => work.search({ actorId: person, limit: 10 }),
    instance: ({ work }: AuditRepositoryHarness, id = "host") => work.snapshotHostingProcessInstance(id, limits),
  },
  {
    ...storedStreams.incident, name: "operator actions", unavailable: IncidentAuditStreamUnavailableError, actor: "operator", item: incidentItem, seesOthers: true,
    first: ({ incident }: AuditRepositoryHarness): Promise<Shown> => incident.search({ limit: 1 }),
    all: ({ incident }: AuditRepositoryHarness, person = "operator"): Promise<Shown> => incident.search({ actorId: person, limit: 10 }),
    instance: ({ incident }: AuditRepositoryHarness, id = "host") => incident.snapshotHostingProcessInstance(id, limits),
  },
] as const;

/** The places of a look with what stands there: of a whole entry nothing more. */
const places = ({ entries }: Shown) => entries.map((entry) => entry.kind === "whole" ? entry.ordinal : [entry.ordinal, entry.kind]);

if (baseUrl === undefined) {
  test("damage to the action history requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  let database: Awaited<ReturnType<typeof createOwnDatabase>>;
  before(async () => { database = await createOwnDatabase(baseUrl); });
  after(async () => { await database.drop(); });
  const run = async (text: string) => await database.runtime.query({ text });

  /** Three delivered events of each stream, damaged by `statements`. */
  const damagedBy = async (statements: readonly string[]): Promise<AuditRepositoryHarness> => {
    const harness = await createHarness(database.runtime, { limitMs: 20, intervalMs: 10 });
    for (const ordinal of [1, 2, 3]) {
      await harness.publishWork(workItem(ordinal));
      await harness.work.record(workItem(ordinal));
      await harness.publishIncident(incidentItem(ordinal));
      await harness.incident.record(incidentItem(ordinal));
    }
    for (const text of statements) assert.notEqual((await run(text)).rowCount, 0, text);
    return harness;
  };

  test("undamaged histories are shown", async () => {
    const harness = await damagedBy([]);
    for (const { first, all, instance } of streams) {
      for (const [look, count] of [[first, 1], [all, 3]] as const) assert.equal((await wholeEvents(look(harness))).length, count);
      assert.equal((await instance(harness)).events.length, 3);
    }
  });

  for (const stream of streams) {
    const { name, source, sink, sourceHead, sinkHead, sinkOutcome, unavailable, actor, item, seesOthers, first, all, instance } = stream;
    const second = item(2).event;
    /**
     * What the damage of the second entry leads to on each look. `isInTotals` is false for damage that the totals of the two records do not
     * tell: a look finds it only where it shows the entry or selects by it, and otherwise the daily check does.
     */
    const shows = async (statements: readonly string[], entry: HistoryEntry<unknown>, { damaged, missing, isInTotals }: Readonly<{ damaged: number; missing: number; isInTotals: boolean }>) => {
      const counts = { damaged, missing };
      const harness = await damagedBy(statements);
      const why = String(statements);
      const seen = [await first(harness), await all(harness)] as const;
      assert.deepEqual(places(seen[0]), [1], why);
      assert.deepEqual(places(seen[1]), [1, [2, entry.kind], 3], why);
      assert.deepEqual(seen[1].entries[1], entry, why);
      const ofFirst = seesOthers && !isInTotals ? { damaged: 0, missing: 0 } : counts;
      assert.deepEqual(seen.map(({ completeness }) => completeness), [ofFirst, counts].map((found) => ({ comparison: "compared", ...found, notCopied: 0 })), why);
      const { events, marks, completeness } = await instance(harness);
      assert.deepEqual(completeness, { comparison: "compared", ...counts, notCopied: 0 }, why);
      assert.equal(events.length, entry.kind === "oneRecord" ? 3 : 2, why);
      assert.deepEqual(marks.map(({ kind, position }) => [kind, position]), [[entry.kind, 1]], why);
    };

    test(`${name}: an entry that one of its records does not hold whole is shown from the other`, async () => {
      const event = { ordinal: 2, kind: "oneRecord", event: second } as const;
      for (const statement of [
        ...[source, sink].flatMap((table) => [
          `UPDATE ${table} SET event_json = event_json || ' ' WHERE ordinal = 2`,
          `UPDATE ${table} SET event_json = '{' WHERE ordinal = 2`,
          `UPDATE ${table} SET event_id = 'another'::bytea WHERE ordinal = 2`,
          `UPDATE ${table} SET ${table === sink ? sinkOutcome : "action_outcome"} = 'rejected' WHERE ordinal = 2`,
          `DELETE FROM ${table} WHERE ordinal = 2`,
        ]),
        `UPDATE ${sink} SET action_id = 'another'::bytea WHERE ordinal = 2`,
      ]) await shows([statement], event, { damaged: 1, missing: 0, isInTotals: true });
      await shows([`UPDATE ${sink} SET actor_id = 'another'::bytea WHERE ordinal = 2`], event, { damaged: 1, missing: 0, isInTotals: false });
    });

    test(`${name}: an entry that is in neither record is marked as missing, and one that neither holds whole as unreadable`, async () => {
      await shows([source, sink].map((table) => `DELETE FROM ${table} WHERE ordinal = 2`), { ordinal: 2, kind: "missing" }, { damaged: 0, missing: 1, isInTotals: true });
      await shows([source, sink].map((table) => `UPDATE ${table} SET event_json = '{' WHERE ordinal = 2`), { ordinal: 2, kind: "unreadable" }, { damaged: 1, missing: 0, isInTotals: false });
      await shows([`UPDATE ${source} SET event_json = '{' WHERE ordinal = 2`, `DELETE FROM ${sink} WHERE ordinal = 2`], { ordinal: 2, kind: "unreadable" }, { damaged: 1, missing: 0, isInTotals: true });
    });

    test(`${name}: nobody decides between two whole records that differ`, async () => {
      const recordedAt = "2001-01-01T00:00:00.000Z";
      await shows(
        [`UPDATE ${sink} SET event_json = replace(event_json, '${second.recordedAt}', '${recordedAt}') WHERE ordinal = 2`],
        { ordinal: 2, kind: "inDoubt", versions: [second, { ...second, recordedAt }] }, { damaged: 1, missing: 0, isInTotals: true },
      );
    });

    test(`${name}: an entry whose text names somebody else than its column is left out of neither's history`, async () => {
      const harness = await damagedBy([source, sink].map((table) =>
        `UPDATE ${table} SET event_json = replace(event_json, '"actorId":"${actor}"', '"actorId":"another"') WHERE ordinal = 2`));
      const event = { ...second, actorId: "another" };
      const [ofColumn, ofText] = [await all(harness), await all(harness, "another")];
      assert.deepEqual(ofColumn.entries[1], { ordinal: 2, kind: "inDoubt", versions: seesOthers ? [event] : [] });
      assert.deepEqual(places(ofColumn), [1, [2, "inDoubt"], 3]);
      assert.deepEqual(ofText.entries, [{ ordinal: 2, kind: "oneRecord", event }]);
    });

    test(`${name}: the last entry missing in one table is shown from the other, with the head of that table or without`, async () => {
      for (const [table, head, kind] of [[source, sourceHead, "oneRecord"], [sink, sinkHead, "notCopied"]] as const) {
        const older = `DELETE FROM ${table} WHERE ordinal = 3`;
        assert.deepEqual(places(await all(await damagedBy([older]))), [1, 2, [3, "oneRecord"]], table);
        const harness = await damagedBy([older, `UPDATE ${head} SET head = 2`]);
        const seen = await all(harness);
        assert.deepEqual(places(seen), [1, 2, [3, kind]], head);
        assert.deepEqual(seen.entries[2], { ordinal: 3, kind, event: item(3).event });
        const { events, marks } = await instance(harness);
        assert.deepEqual([events.length, marks], [3, [{ kind, position: 2 }]]);
        assert.deepEqual(places(await first(harness)), [1]);
      }
    });

    test(`${name}: entries that are not copied yet are shown under every filter, and damaged ones among them marked`, async () => {
      const harness = await damagedBy([`DELETE FROM ${sink} WHERE ordinal > 1`, `UPDATE ${sinkHead} SET head = 1`]);
      const counts = { comparison: "compared", damaged: 0, missing: 0 } as const;
      const seen = await all(harness);
      assert.deepEqual([places(seen), seen.completeness], [[1, [2, "notCopied"], [3, "notCopied"]], { ...counts, notCopied: 2 }]);
      assert.deepEqual(places(await all(harness, "nobody")), []);
      await run(`UPDATE ${source} SET event_json = '{' WHERE ordinal = 2`);
      assert.deepEqual(places(await all(harness, "nobody")), [[2, "unreadable"]]);
      await run(`DELETE FROM ${source} WHERE ordinal = 2`);
      const gone = await all(harness);
      assert.deepEqual([places(gone), gone.completeness], [[1, [2, "missing"], [3, "notCopied"]], { ...counts, missing: 1, notCopied: 1 }]);
    });

    test(`${name}: a damaged entry that does not tell whom it concerns is never left out without a mark, if it waits for its copy or stands in the one usable record`, async () => {
      const named = (key: string) => `replace(event_json, '"${key}"', '"another"')`;
      for (const text of ["'{}'", "'7'", "left(event_json, 60)", named("eventId"), named("actorId"), named("hostingProcessInstanceId")]) {
        const waiting = await damagedBy([`DELETE FROM ${sink} WHERE ordinal > 1`, `UPDATE ${sinkHead} SET head = 1`, `UPDATE ${source} SET event_json = ${text} WHERE ordinal = 2`]);
        const counts = { damaged: 1, missing: 0 };
        for (const seen of [await all(waiting), await instance(waiting)]) assert.deepEqual(seen.completeness, { comparison: "compared", ...counts, notCopied: 1 }, text);
        assert.deepEqual(places(await all(waiting)), [1, [2, "unreadable"], [3, "notCopied"]], text);
        for (const [head, kept] of [[sinkHead, source], [sourceHead, sink]] as const) {
          const harness = await damagedBy([`UPDATE ${head} SET head = 1`, `UPDATE ${kept} SET event_json = ${text} WHERE ordinal = 2`]);
          for (const seen of [await all(harness), await instance(harness)]) assert.deepEqual(seen.completeness, { comparison: "oneRecordUsable", ...counts, notCopied: 0 }, `${kept}: ${text}`);
          assert.deepEqual(places(await all(harness)), [1, [2, "unreadable"], 3], `${kept}: ${text}`);
          // The last of the texts still names its actor, who is not this one.
          assert.deepEqual(places(await all(harness, "nobody")), text === named("hostingProcessInstanceId") ? [] : [[2, "unreadable"]], `${kept}: ${text}`);
        }
      }
    });

    test(`${name}: an entry beside which the first record names another process is in doubt`, async () => {
      const another = `UPDATE ${source} SET hosting_process_instance_id = 'another'::bytea WHERE ordinal = 2`;
      for (const statements of [[`DELETE FROM ${sink} WHERE ordinal > 1`, `UPDATE ${sinkHead} SET head = 1`], [`UPDATE ${sinkHead} SET head = 1`], []]) {
        const harness = await damagedBy([...statements, another]);
        const { marks, completeness } = await instance(harness);
        assert.deepEqual([marks[0]?.kind, marks[0]?.position, completeness.damaged], ["inDoubt", 1, 1], String(statements));
        // Nothing but the column leads to it from there.
        const ofAnother = await instance(harness, "another");
        assert.deepEqual([ofAnother.events, ofAnother.marks.map(({ kind, position }) => [kind, position]), ofAnother.completeness.damaged], [[], [["inDoubt", 0]], 1], String(statements));
      }
    });

    test(`${name}: a record whose head alone is set back is of no use, the other is shown by itself, and without one the history is closed`, async () => {
      for (const head of [sourceHead, sinkHead]) {
        const harness = await damagedBy([`UPDATE ${head} SET head = 1`]);
        const seen = await all(harness);
        assert.deepEqual([places(seen), seen.completeness], [[1, 2, 3], { comparison: "oneRecordUsable", damaged: 0, missing: 0, notCopied: 0 }], head);
        assert.deepEqual(places(await all(harness, "nobody")), []);
        assert.equal((await instance(harness)).events.length, 3);
      }
      await assert.rejects(all(await damagedBy([sourceHead, sinkHead].map((head) => `UPDATE ${head} SET head = 1`))), unavailable);
    });
  }

  test("with one usable record a damaged entry that lacks what a filter asks for is found under each filter, and no whole entry is taken for it", async () => {
    /** How many entries PostgreSQL could not judge in the last look. */
    let unjudged = 0;
    const watched = {
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => {
        const result = await database.runtime.query<Row>(query);
        if (query.text.includes("IS NOT JSON OBJECT")) unjudged = result.rows.length;
        return result;
      },
    } as unknown as PostgresqlRuntime;
    const wait = { limitMs: 20, intervalMs: 10 };
    const [work, incident] = [new PostgresqlAuditRepository(watched, wait), new PostgresqlIncidentAuditRepository(watched, wait)];
    const release = workItem(3, { action: { kind: "release", actionId: "work-action-3", outcome: "released" } });
    // Each filter, the member that the second entry then lacks, and the whole entries that the filter selects.
    const filters: readonly (readonly [keyof typeof storedStreams, string, () => Promise<Shown>, readonly number[]])[] = [
      ["work", "taskId", async () => await work.search({ actorId: "actor", taskProcessInstanceId: "task-1", limit: 10 }), [1]],
      ["work", "kind", async () => await work.search({ actorId: "actor", actionKind: "release", limit: 10 }), [3]],
      ["incident", "incidentId", async () => await incident.search({ incidentId: incidentItem(1).event.incidentId, limit: 10 }), [1]],
      ["incident", "actionKind", async () => await incident.search({ actionKind: "cancelInstance", limit: 10 }), [4]],
    ];
    for (const [history, lacking, look, whole] of filters) {
      const { source, sink, sourceHead, sinkHead } = storedStreams[history];
      for (const [head, kept] of [[sinkHead, source], [sourceHead, sink]] as const) {
        const harness = await createHarness(database.runtime);
        for (const item of [workItem(1), workItem(2), release]) {
          await harness.publishWork(item);
          await harness.work.record(item);
        }
        for (const item of [incidentItem(1), incidentItem(2), releaseItem(3, 3), cancellationItem(4)]) {
          await harness.publishIncident(item);
          await harness.incident.record(item);
        }
        await run(`UPDATE ${head} SET head = 1`);
        assert.deepEqual([places(await look()), unjudged], [whole, 0], `${kept}: ${lacking}`);
        assert.equal((await run(`UPDATE ${kept} SET event_json = replace(event_json, '"${lacking}"', '"another"') WHERE ordinal = 2`)).rowCount, 1);
        const { entries, completeness } = await look();
        assert.deepEqual([entries.filter(({ kind }) => kind !== "whole"), unjudged, completeness.damaged], [[{ ordinal: 2, kind: "unreadable" }], 1, 1], `${kept}: ${lacking}`);
      }
    }
  });

  test("damaged entries are found in every part of a long history: the newest by each look, the others by the daily check", async () => {
    await damagedBy([]);
    const { source, sink, sourceHead, sinkHead } = storedStreams.work;
    // More than a look compares, and more than one statement of the daily check counts.
    const [last, portion] = [40_000, 10_000];
    const event = JSON.stringify(workItem(1, { eventId: "<ordinal>", action: { ...workItem(1).event.action, actionId: "<ordinal>" } }).event);
    const text = `replace('${event}', '<ordinal>', 'long-' || ordinal)`;
    const identity = "convert_to('long-' || ordinal, 'UTF8')";
    const { taskId, hostingProcessInstanceId, action } = workItem(1).event;
    const bytes = (value: string) => `'${value}'::bytea`;
    await filledBeforeIndexed(database.runtime, [source, sink], async () => {
      for (let first = 4; first <= last; first += portion) {
        const ordinals = `generate_series(${first}, ${Math.min(last, first + portion - 1)}) AS ordinal`;
        await run(`INSERT INTO ${source} (ordinal, event_id, action_id, action_outcome, event_json, delivered)
        SELECT ordinal, ${identity}, ${identity}, '${action.outcome}', ${text}, true FROM ${ordinals}`);
        await run(`INSERT INTO ${sink} (ordinal, event_id, actor_id, task_process_instance_id, hosting_process_instance_id, task_element_id, task_activation, action_kind, action_id, action_outcome, event_json)
        SELECT ordinal, ${identity}, 'actor'::bytea, ${bytes(taskId.processInstanceId)}, ${bytes(hostingProcessInstanceId)}, ${bytes(taskId.elementId)}, ${taskId.activation}, '${action.kind}',
          ${identity}, '${action.outcome}', ${text} FROM ${ordinals}`);
      }
    });
    for (const head of [sourceHead, sinkHead]) await run(`UPDATE ${head} SET head = ${last}`);
    const repository = new PostgresqlAuditRepository(database.runtime);
    const look = async (beginning: Readonly<{ afterOrdinal?: number }> = {}) => await repository.search({ actorId: "actor", order: "newestFirst", limit: 20, ...beginning });
    const checked = async () => {
      const { apply } = await new ActionHistoryCheck(database.runtime).step(Buffer.from("work"), { deadlineEpochMs: Date.now() + 120_000, signal: new AbortController().signal });
      await database.runtime.transaction(apply);
      assert.deepEqual((await run("SELECT result_entries::integer AS entries, result_compared AS compared FROM bpmn_platform.action_history_checks WHERE history = 'work'")).rows, [{ entries: last, compared: true }]);
    };
    const unchecked = { newestCompared: 10_000, upTo: last - 10_000, lastCheck: { state: "none", isLate: false } };
    assert.equal((await wholeEvents(look())).length, 20);

    await run(`CREATE TABLE put_aside AS SELECT * FROM ${source} WHERE ordinal > 999`);
    const putBack = [`DELETE FROM ${source} WHERE ordinal > 999`, `UPDATE ${sourceHead} SET head = 999`];
    for (const statement of putBack) await run(statement);
    const alone = await look();
    assert.deepEqual([places(alone).slice(0, 2), alone.entries.length, alone.completeness], [[last, last - 1], 20, { comparison: "oneRecordUsable", damaged: 0, missing: 0, notCopied: 0 }]);
    await run(`UPDATE ${source} SET event_json = event_json || ' ' WHERE ordinal = 500`);
    await assert.rejects(look(), AuditStreamUnavailableError);
    await run(`UPDATE ${source} SET event_json = rtrim(event_json) WHERE ordinal = 500`);
    await run(`INSERT INTO ${source} SELECT * FROM put_aside`);
    await run(`UPDATE ${sourceHead} SET head = ${last}`);
    assert.equal((await wholeEvents(look())).length, 20);

    // Far more entries wait than are read one by one.
    await run(`CREATE TABLE copied AS SELECT * FROM ${sink} WHERE ordinal > 1000`);
    await run(`DELETE FROM ${sink} WHERE ordinal > 1000`);
    await run(`UPDATE ${sinkHead} SET head = 1000`);
    await run(`UPDATE ${source} SET event_json = '{}' WHERE ordinal = 25000`);
    await run(`DELETE FROM ${source} WHERE ordinal = 25002`);
    const waiting = await repository.search({ actorId: "actor", afterOrdinal: 24_998, limit: 5 });
    assert.deepEqual(places(waiting), [[24_999, "notCopied"], [25_000, "unreadable"], [25_001, "notCopied"], [25_002, "missing"], [25_003, "notCopied"]]);
    assert.deepEqual(waiting.completeness, { comparison: "compared", damaged: 1, missing: 1, notCopied: last - 1_002 });
    await run(`DELETE FROM ${source} WHERE ordinal = 25000`);
    await run(`INSERT INTO ${source} SELECT * FROM put_aside WHERE ordinal IN (25000, 25002)`);
    await run(`INSERT INTO ${sink} SELECT * FROM copied`);
    await run(`UPDATE ${sinkHead} SET head = ${last}`);
    assert.equal((await wholeEvents(look())).length, 20);

    // One instance is looked up in both records, so what one of them lost shows at once, however old it is.
    const ofOrder = { event_json: `replace(event_json, '"hostingProcessInstanceId":"${hostingProcessInstanceId}"', '"hostingProcessInstanceId":"order-7"')`, hosting: "'order-7'::bytea" };
    await run(`CREATE TABLE kept AS SELECT * FROM ${sink} WHERE ordinal = 777`);
    for (const table of [source, sink]) assert.equal((await run(`UPDATE ${table} SET event_json = ${ofOrder.event_json}, hosting_process_instance_id = ${ofOrder.hosting} WHERE ordinal = 777`)).rowCount, 1);
    const exported = async () => await repository.snapshotHostingProcessInstance("order-7", limits);
    const isWhole = async () => isHistoryWhole((await exported()).completeness);
    assert.deepEqual([(await exported()).events.length, await isWhole()], [1, true]);
    await run(`DELETE FROM ${sink} WHERE ordinal = 777`);
    assert.deepEqual([(await exported()).events.length, (await exported()).marks, await isWhole()], [1, [{ kind: "oneRecord", position: 0 }], false]);
    await run(`INSERT INTO ${sink} SELECT * FROM kept`);
    await run(`UPDATE ${source} SET event_json = (SELECT event_json FROM kept), hosting_process_instance_id = NULL WHERE ordinal = 777`);

    // Number 10,000 from the top is the last that each look compares, and number 10,001 the first that it does not.
    const [oldestCompared, newestLeft] = [last - 9_999, last - 10_000];
    const inNewest = [oldestCompared, 30_719, 30_720, last];
    const damaged = [1_023, 1_024, 16_383, 16_384, newestLeft, ...inNewest];
    await run(`DELETE FROM ${source} WHERE ordinal = ANY ('{${damaged}}')`);
    const found = await look();
    assert.deepEqual(found.completeness, { comparison: "compared", damaged: inNewest.length, missing: 0, notCopied: 0, older: unchecked });
    assert.deepEqual(places(found).slice(0, 2), [[last, "oneRecord"], last - 1]);
    const older = await look({ afterOrdinal: 16_388 });
    assert.deepEqual([places(older).slice(2, 5), older.completeness.damaged], [[16_385, [16_384, "oneRecord"], [16_383, "oneRecord"]], inNewest.length + 2], "a look reads what it shows from both records");
    await run(`DELETE FROM ${sink} WHERE ordinal = ANY ('{${damaged}}')`);
    assert.deepEqual((await look()).completeness, { comparison: "compared", damaged: 0, missing: inNewest.length, notCopied: 0, older: unchecked });
    assert.equal((await look({ afterOrdinal: 16_388 })).completeness.missing, inNewest.length, "what is gone from both records is not found by a page of one person");
    await checked();
    const known = await look({ afterOrdinal: 16_388 });
    assert.deepEqual([places(known).slice(2, 5), known.completeness.missing], [[16_385, [16_384, "missing"], [16_383, "missing"]], damaged.length]);
    assert.deepEqual({ ...known.completeness.older?.lastCheck, beganAt: null }, { state: "compared", through: last, beganAt: null, isLate: false, unmarked: 0 });
    await run(`INSERT INTO ${source} SELECT * FROM put_aside WHERE ordinal = 16383`);
    await run(`INSERT INTO ${sink} SELECT * FROM copied WHERE ordinal = 16383`);
    assert.deepEqual(places(await look({ afterOrdinal: 16_388 })).slice(2, 5), [16_385, [16_384, "missing"], 16_383], "a repaired entry loses its mark at once");

    await run(`DELETE FROM ${source} WHERE ordinal BETWEEN 2000 AND 3000`);
    assert.equal((await look()).completeness.comparison, "compared");
    await run(`DELETE FROM ${source} WHERE ordinal BETWEEN ${last - 2_000} AND ${last - 1_000}`);
    await assert.rejects(look(), AuditStreamUnavailableError);
  });

  // The last test, since it leaves tables without their keys, which alone forbid this state.
  test("an event that stands twice is marked itself, and hides none that is missing", async () => {
    const harness = await damagedBy([]);
    for (const { source, sink, first, all } of streams) {
      const isMarked = async (state: string) => {
        for (const look of [first, all]) {
          const seen = await look(harness).then(({ completeness: { damaged, missing } }) => damaged + missing, () => null);
          assert.ok(seen === null || seen > 0, `${sink}: ${state}`);
        }
      };
      const double = async (table: string) => { await run(`INSERT INTO ${table} SELECT * FROM ${table} WHERE ordinal = 1`); };
      const halve = async (table: string) => { await run(`DELETE FROM ${table} WHERE ordinal = 1 AND ctid <> (SELECT min(ctid) FROM ${table} WHERE ordinal = 1)`); };
      for (const table of [source, sink]) {
        await run(`DO $$ DECLARE name text; BEGIN
          FOR name IN SELECT conname FROM pg_constraint WHERE conrelid = '${table}'::regclass AND contype IN ('p', 'u') LOOP
            EXECUTE format('ALTER TABLE ${table} DROP CONSTRAINT %I', name);
          END LOOP; END $$`);
      }
      for (const [doubled, kind] of [[[sink], "oneRecord"], [[source], "oneRecord"], [[source, sink], "unreadable"]] as const) {
        for (const table of doubled) await double(table);
        assert.deepEqual(places(await all(harness)), [[1, kind], 2, 3], `${doubled}`);
        for (const table of doubled) await halve(table);
      }
      for (const table of [source, sink]) await run(`DELETE FROM ${table} WHERE ordinal = 2`);
      await double(sink);
      await isMarked("twice where it is delivered to");
      await double(source);
      await isMarked("twice in both");
      await halve(sink);
      await isMarked("twice where it comes from");
    }
  });
}
