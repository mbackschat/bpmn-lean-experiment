/** What the action history shows of entries that were deleted with their ended instances, by PostgreSQL's own statements. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { ActionHistoryCheck, historyRows, markedEvents, PostgresqlAuditRepository, PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import type { HistoryReading } from "@bpmn-lean/platform-audit";

import { incidentItem, workItem } from "../support/audit-repository-contract.ts";
import type { AuditRepositoryHarness } from "../support/audit-repository-contract.ts";
import { createHarness, createOwnDatabase, resetDatabase, storedStreams } from "../support/postgresql-audit-harness.ts";

const { deletedAmong, deletedBetweenSql, deletedTotalsSql, undeletedNumbers } =
  await import(new URL("../../dist/postgresql-history-marks.js", import.meta.url).href) as typeof import("../../src/postgresql-history-marks.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const wait = { limitMs: 20, intervalMs: 10 };
type Shown = HistoryReading<Readonly<{ eventId: string }>>;
const numbers = (from: number, to: number) => Array.from({ length: to - from + 1 }, (_, index) => from + index);

if (baseUrl === undefined) {
  test("the deleted entries of the action history require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  let database: Awaited<ReturnType<typeof createOwnDatabase>>;
  before(async () => { database = await createOwnDatabase(baseUrl); });
  after(async () => { await database.drop(); });
  beforeEach(async () => { await resetDatabase(database.runtime); });
  const run = async (text: string, values: readonly unknown[] = []) => (await database.runtime.query({ text, values })).rows;

  test("the marks tell of every number whether it was deleted, how many of a stretch were and the sum of all", async () => {
    // Every seventh, a stretch over the end of a thousand, a whole thousand, and the first and last bit of a row.
    const deleted = new Set([...numbers(1, 5_400).filter((ordinal) => ordinal % 7 === 0), ...numbers(980, 1_010), ...numbers(2_001, 3_000), 1, 1_000, 4_000, 4_001]);
    for (const thousand of numbers(0, 5)) {
      const bits = numbers(1, 1_000).map((place) => deleted.has(thousand * 1_000 + place) ? "1" : "0").join("");
      if (thousand !== 4) await run("INSERT INTO bpmn_platform.action_history_marks VALUES ('work', $1, $2::text::bit(1000), 1)", [thousand, bits]);
      else for (const ordinal of numbers(4_001, 5_000)) deleted.delete(ordinal);
    }
    await run("INSERT INTO bpmn_platform.action_history_marks VALUES ('incident', 4, repeat('1', 1000)::bit(1000), 1)");
    assert.deepEqual(await deletedAmong(database.runtime, "work", numbers(1, 7_000), []), new Set([...deleted].toSorted((left, right) => left - right)));
    for (const [first, last] of [[1, 1], [1, 1_000], [1_000, 1_001], [990, 2_013], [2_001, 3_000], [3_999, 4_000], [4_001, 5_000], [4_500, 5_523], [1, 7_000]] as const) {
      const [row] = await run(`SELECT ${deletedBetweenSql("work", "$1::bigint", "$2::bigint")}::text AS entries`, [first, last]);
      assert.equal(Number(row!.entries), numbers(first, last).filter((ordinal) => deleted.has(ordinal)).length, `${first} to ${last}`);
    }
    const [totals] = await run(`SELECT entries::text AS entries, sum::text AS sum FROM (${deletedTotalsSql("work")}) AS marked`);
    assert.deepEqual(totals, { entries: String(deleted.size), sum: String([...deleted].reduce((sum, ordinal) => sum + ordinal, 0)) });
    const left = numbers(1, 5_400).filter((ordinal) => !deleted.has(ordinal));
    for (const [first, last, limit] of [[1, 5_400, 6_000], [1, 5_400, 3], [985, 5_400, 900], [2_001, 3_000, 5], [1_995, 3_005, 50], [5, 4, 5]] as const) {
      const within = left.filter((ordinal) => ordinal >= first && ordinal <= last);
      assert.deepEqual(await undeletedNumbers(database.runtime, "work", { first, last, isDescending: false, limit }), within.slice(0, limit), `${first} to ${last}`);
      assert.deepEqual(await undeletedNumbers(database.runtime, "work", { first, last, isDescending: true, limit }), within.toReversed().slice(0, limit), `${last} to ${first}`);
    }
  });

  /** Ten entries of each history, of which 2, 3 and 10 belong to an instance that is deleted then. */
  const gone = [2, 3, 10];
  const filled = async (): Promise<AuditRepositoryHarness> => {
    const harness = await createHarness(database.runtime, wait);
    for (const ordinal of numbers(1, 10)) {
      const hosting = gone.includes(ordinal) ? { hostingProcessInstanceId: "gone" } : {};
      for (const [publish, record, item] of [[harness.publishWork, harness.work, workItem(ordinal, hosting)], [harness.publishIncident, harness.incident, incidentItem(ordinal, hosting)]] as const) {
        await (publish as (stored: typeof item) => Promise<void>)(item);
        await (record as Readonly<{ record: (stored: typeof item) => unknown }>).record(item);
      }
    }
    return harness;
  };
  const remove = async () => {
    await database.runtime.transaction(async (session) => {
      for (const history of historyRows) assert.equal((await history.clear(session, [Buffer.from("gone").toString("hex")], { rows: 1_000, bytes: 1_000_000 })).rows, 2 * gone.length);
    });
  };
  const streams = [
    { ...storedStreams.work, name: "task actions", key: "work", look: async (repository: PostgresqlAuditRepository): Promise<Shown> => await repository.search({ actorId: "actor", limit: 50 }) },
    { ...storedStreams.incident, name: "operator actions", key: "incident", look: async (repository: PostgresqlIncidentAuditRepository): Promise<Shown> => await repository.search({ actorId: "operator", limit: 50 }) },
  ] as const;
  const looked = async ({ key, look }: (typeof streams)[number]) => {
    const shown = key === "work" ? await look(new PostgresqlAuditRepository(database.runtime, wait)) : await look(new PostgresqlIncidentAuditRepository(database.runtime, wait));
    return { ordinals: shown.entries.map(({ ordinal, kind }) => kind === "whole" ? ordinal : [ordinal, kind]), completeness: shown.completeness };
  };
  const sound = { damaged: 0, missing: 0, notCopied: 0, hasDeleted: true };

  for (const stream of streams) {
    test(`${stream.name}: deleted entries are no damage, for both records, for one alone and for the daily check`, async () => {
      await filled();
      await remove();
      const left = [1, 4, 5, 6, 7, 8, 9];
      assert.deepEqual(await looked(stream), { ordinals: left, completeness: { comparison: "compared", ...sound } });
      const { apply, damage } = await new ActionHistoryCheck(database.runtime).step(Buffer.from(stream.key), { deadlineEpochMs: Date.now() + 10_000, signal: new AbortController().signal });
      await database.runtime.transaction(apply);
      const [result] = await run("SELECT result_entries::text AS entries, result_damaged::text AS damaged, result_missing::text AS missing FROM bpmn_platform.action_history_checks WHERE history = $1", [stream.key]);
      assert.deepEqual([damage, result], [null, { entries: "10", damaged: "0", missing: "0" }]);
      // With a head that was set back the first record is of no use.
      await run(`UPDATE ${stream.sourceHead} SET head = 1`);
      assert.deepEqual(await looked(stream), { ordinals: left, completeness: { comparison: "oneRecordUsable", ...sound } });
    });

    test(`${stream.name}: an entry without a mark is missing beside deleted ones, and one that is still there is damaged`, async () => {
      await filled();
      await remove();
      for (const table of [stream.source, stream.sink]) await run(`DELETE FROM ${table} WHERE ordinal = 5`);
      await run("UPDATE bpmn_platform.action_history_marks SET deleted = set_bit(deleted, 6, 1) WHERE history = $1", [stream.key]);
      await run(`DELETE FROM ${stream.source} WHERE ordinal = 7`);
      const { ordinals, completeness } = await looked(stream);
      assert.deepEqual([ordinals, completeness.missing, completeness.damaged], [[1, 4, [5, "missing"], 6, [7, "oneRecord"], 8, 9], 1, 1]);
    });
  }

  test("the operators' actions of everybody name how many were deleted between them, on every page and in both orders", async () => {
    await filled();
    await remove();
    const repository = new PostgresqlIncidentAuditRepository(database.runtime, wait);
    const page = async (query: Readonly<{ order?: "newestFirst"; afterOrdinal?: number; limit: number }>) => {
      const { entries, completeness } = await repository.search(query);
      assert.deepEqual(completeness, { comparison: "compared", ...sound });
      const { events, marks } = markedEvents(entries);
      return [events.map(({ eventId }) => Number(eventId.slice("incident-event-".length))), marks.map((mark) => [mark.kind, mark.position, "count" in mark && mark.count]), entries.at(-1)?.ordinal];
    };
    assert.deepEqual(await page({ limit: 50 }), [[1, 4, 5, 6, 7, 8, 9], [["deleted", 1, 2], ["deleted", 7, 1]], 10]);
    assert.deepEqual(await page({ limit: 2 }), [[1], [["deleted", 1, 2]], 3]);
    assert.deepEqual(await page({ afterOrdinal: 3, limit: 2 }), [[4, 5], [], 5]);
    assert.deepEqual(await page({ order: "newestFirst", limit: 2 }), [[9], [["deleted", 0, 1]], 10 - 1]);
    assert.deepEqual(await page({ order: "newestFirst", afterOrdinal: 5, limit: 50 }), [[4, 1], [["deleted", 1, 2]], 1]);
  });
}
