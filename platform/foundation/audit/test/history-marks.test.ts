/** What a look shows of an entry that its two records do not hold alike, with the statements of the shared mode answered from two lists. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { WorkAuditEvent } from "@bpmn-lean/platform-contracts";

import { damage, event, history } from "./support/two-records.ts";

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
