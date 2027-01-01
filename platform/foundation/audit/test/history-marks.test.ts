/** What a look shows of an entry that its two records do not hold alike, with the statements of the shared mode answered from two lists. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import { AuditSearchService, PostgresqlAuditRepository } from "@bpmn-lean/platform-audit";
import type { HistoryCompleteness, WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { workItem } from "./support/audit-repository-contract.ts";
import { workRows } from "./support/stored-audit-rows.ts";

const event = (ordinal: number): WorkAuditEvent => workItem(ordinal).event;
const idsOf = ({ events }: Readonly<{ events: readonly WorkAuditEvent[] }>) => events.map(({ eventId }) => eventId);

test("an entry that one record holds whole is shown from it and marked", async () => {
  for (const damaged of ["first", "second"] as const) for (const text of ["{", null]) {
    const { records, look } = history(3);
    damage(records[damaged], 2, text);
    const { events, marks, completeness } = await look();
    assert.deepEqual(events, [event(1), event(2), event(3)]);
    assert.deepEqual([marks, completeness.damaged, completeness.missing], [[{ kind: "oneRecord", position: 1 }], 1, 0]);
  }
});

test("an entry that both records hold whole and differently is in doubt, with both versions", async () => {
  const { records, look } = history(3);
  const other = { ...event(2), recordedAt: "2001-01-01T00:00:00.000Z" };
  damage(records.second, 2, JSON.stringify(other));
  const { events, marks, completeness } = await look();
  assert.deepEqual(events, [event(1), event(3)]);
  assert.deepEqual([marks, completeness.damaged, completeness.missing], [[{ kind: "inDoubt", position: 1, versions: [event(2), other] }], 1, 0]);
});

test("an entry that neither record holds whole is marked as unreadable", async () => {
  const { records, look } = history(3);
  for (const record of [records.first, records.second]) damage(record, 2, "{");
  const { events, marks, completeness } = await look();
  assert.deepEqual([events.length, marks, completeness.damaged, completeness.missing], [2, [{ kind: "unreadable", position: 1, count: 1 }], 1, 0]);
});

test("an entry that neither record has is marked as missing", async () => {
  const { records, look } = history(3);
  for (const record of [records.first, records.second]) damage(record, 2, null);
  const { events, marks, completeness } = await look();
  assert.deepEqual([events.length, marks, completeness.damaged, completeness.missing], [2, [{ kind: "missing", position: 1, count: 1 }], 0, 1]);
});

test("the entries stand in the order of a whole history, the marked ones among them, whichever is first", async () => {
  const { records, look } = history(5);
  for (const ordinal of [2, 4]) damage(records.second, ordinal, "{");
  const oldestFirst = ["work-event-1", "work-event-2", "work-event-3", "work-event-4", "work-event-5"];
  assert.deepEqual(idsOf(await look()), oldestFirst);
  assert.deepEqual(idsOf(await look({ order: "newestFirst" })), oldestFirst.toReversed());
});

test("damage is looked for once and told once, and what is known of it hides no other", async () => {
  const { records, look, sent, told } = history(5);
  damage(records.second, 2, null);
  const first = await look();
  assert.deepEqual([sent(), first.completeness.damaged], [["page", "search", "search", "page", "entries", "entries"], 1]);
  assert.deepEqual(await look(), first);
  assert.deepEqual(sent(), ["page", "entries", "entries"]);
  assert.equal(told.length, 1);
  damage(records.second, 4, null);
  assert.deepEqual((await look()).completeness.damaged, 2);
  assert.ok(sent().includes("search"));
  const whole = history(5).records;
  for (const record of ["first", "second"] as const) for (const [ordinal, row] of whole[record]) records[record].set(ordinal, row);
  assert.deepEqual([(await look()).marks, (await look()).completeness.damaged, told.length], [[], 0, 2]);
});

type Stored = Map<number, PostgresqlRow>;

/** A delivered history of `head` entries, its looks for the actor of all of them, and the kinds of statement that the last look sent. */
function history(head: number) {
  const second: Stored = new Map(workRows(head).map((row) => [Number(row.ordinal), row]));
  const first: Stored = new Map([...second].map(([ordinal, { event_id, action_id, action_outcome, event_json }]) =>
    [ordinal, { ordinal: String(ordinal), event_id, action_id, action_outcome, event_json }]));
  let statements: string[] = [];
  const answers = (kind: string, rows: readonly PostgresqlRow[]) => {
    statements.push(kind);
    return { rows, rowCount: rows.length };
  };
  const textOf = (record: Stored, ordinal: number) => record.get(ordinal)?.event_json;
  const ordinals = Array.from({ length: head }, (_, index) => index + 1);
  const query = async ({ text, values = [] }: PostgresqlQuery) => {
    if (/AS found\b/u.test(text)) {
      const differing = ordinals.filter((ordinal) => textOf(first, ordinal) === undefined || textOf(first, ordinal) !== textOf(second, ordinal));
      return answers("search", text.includes("LIMIT") ? differing.map((ordinal) => ({ found: String(ordinal) })) : differing.length > 0 ? [{ found: "1" }] : []);
    }
    if (!text.includes("WITH heads")) {
      const record = text.includes("action_outcome, event_json FROM") && !text.includes("AS selected") ? first : second;
      return answers("entries", (values[0] as readonly number[]).flatMap((ordinal) => record.get(ordinal) ?? []).map((row) => ({ ...row, selected: true })));
    }
    const but = text.includes("<> ALL ($2") ? values[1] as readonly number[] : [];
    const totals = (side: string, record: Stored) => {
      const left = [...record.keys()].filter((ordinal) => !but.includes(ordinal)).toSorted((one, other) => one - other);
      return {
        [`${side}_count`]: String(left.length), [`${side}_first`]: left.length === 0 ? null : String(left[0]), [`${side}_last`]: left.length === 0 ? null : String(left.at(-1)),
        [`${side}_sum`]: left.length === 0 ? null : String(left.reduce((sum, ordinal) => sum + ordinal, 0)),
      };
    };
    const asked = [...second.keys()].filter((ordinal) => !but.includes(ordinal)).toSorted((one, other) => text.includes("DESC") ? other - one : one - other);
    const status = {
      source_head: String(head), sink_head: String(head), ...totals("source", first), ...totals("sink", second), filter_contradicted: false,
      exact_coverage: ordinals.every((ordinal) => but.includes(ordinal) || textOf(first, ordinal) === textOf(second, ordinal)),
      page_ordinals: createHash("sha256").update(JSON.stringify(asked)).digest("hex"),
    };
    return answers("page", asked.length === 0 ? [{ ...status, ordinal: null }] : asked.map((ordinal) => ({ ...status, ...second.get(ordinal)! })));
  };
  const told: HistoryCompleteness[] = [];
  const service = new AuditSearchService(new PostgresqlAuditRepository(
    { query } as unknown as PostgresqlRuntime, undefined, (completeness) => { told.push(completeness); }));
  return {
    records: { first, second }, told,
    sent: () => statements,
    look: async (query: Readonly<{ order?: "newestFirst" }> = {}) => {
      statements = [];
      return await service.search({ actorId: "actor", limit: 10, ...query });
    },
  };
}

/** Gives the entry another text, or takes it away. */
function damage(record: Stored, ordinal: number, text: string | null): void {
  if (text === null) record.delete(ordinal);
  else record.set(ordinal, { ...record.get(ordinal)!, event_json: text });
}
