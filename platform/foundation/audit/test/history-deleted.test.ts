/** What the readers of the action history make of entries that were deleted with their ended instances, with the statements of the shared mode answered from two lists. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { event, history } from "./support/two-records.ts";

const { markedEvents, withDeleted } = await import(new URL("../dist/history-entry.js", import.meta.url).href) as typeof import("../src/history-entry.ts");
const numbers = (from: number, to: number) => Array.from({ length: to - from + 1 }, (_, index) => from + index);

test("a deleted entry is no damage, for a look and for the daily check", async () => {
  const h = history(10);
  h.remove(2, 3, 7);
  const { events, marks, completeness } = await h.look();
  assert.deepEqual([events, marks], [[1, 4, 5, 6, 8, 9, 10].map(event), []]);
  assert.deepEqual(completeness, { comparison: "compared", damaged: 0, missing: 0, notCopied: 0, hasDeleted: true });
  const { isOver, entries, damaged, missing } = await h.check();
  assert.deepEqual([isOver, entries, damaged, missing, h.told], [true, 10, 0, 0, []]);
  assert.equal((await history(3).look()).completeness.hasDeleted, undefined);
});

test("an entry without a mark is missing beside deleted ones, and one that a record still has although it was deleted is damaged", async () => {
  const h = history(10);
  h.remove(2, 3);
  const row = h.records.second.get(8)!;
  for (const record of [h.records.first, h.records.second]) record.delete(5);
  h.remove(8);
  h.records.second.set(8, row);
  const { marks, completeness } = await h.look();
  assert.deepEqual([marks.map(({ kind }) => kind), completeness.damaged, completeness.missing], [["missing", "oneRecord"], 1, 1]);
  const { damaged, missing } = await h.check();
  assert.deepEqual([damaged, missing], [1, 1]);
});

test("an entry that is deleted between two statements of a look or a check is not lost", async () => {
  // Found to differ by nothing, and gone when the entries are read; or read from the first record and gone in the second.
  for (const behind of ["known", "search", "shown", "entries"]) {
    const h = history(6);
    h.following.set(behind, () => { h.remove(4); });
    const { events, completeness } = await h.look();
    assert.deepEqual([events.map(({ eventId }) => eventId).includes(event(4).eventId), completeness.damaged + completeness.missing, h.following.size, h.told], [false, 0, 0, []], behind);
  }
  for (const behind of ["check", "portion"]) {
    const h = history(6);
    h.following.set(behind, () => { h.remove(4); });
    const { damaged, missing } = await h.check();
    assert.deepEqual([damaged, missing, h.following.size], [0, 0, 0], behind);
  }
});

test("a page that loses entries between its choice and their reading keeps their places, so that a next page is known", async () => {
  for (const order of [undefined, "newestFirst"] as const) {
    const h = history(40);
    h.remove(20);
    h.following.set("places", () => { h.remove(5, 6, 35, 36); });
    const query = { limit: 11, ...(order === undefined ? {} : { order }) };
    const { entries, completeness } = await h.page(query);
    const gone = order === undefined ? [5, 6] : [36, 35];
    const expected = order === undefined ? numbers(1, 11) : numbers(30, 40).toReversed();
    assert.deepEqual(entries.map(({ ordinal }) => ordinal), expected);
    assert.deepEqual(entries.filter(({ kind }) => kind === "deleted").map(({ ordinal }) => ordinal), gone);
    assert.deepEqual([markedEvents(entries).marks.map((mark) => "count" in mark && mark.count), completeness.hasDeleted], [[2], true]);
  }
  const first = history(4);
  first.following.set("places", () => { first.remove(2); });
  assert.equal((await first.page({ limit: 11 })).completeness.hasDeleted, true, "the very first deletion, after the look had asked for any");
});

test("the daily check passes over thousands that were deleted whole, and reads what lies behind", async () => {
  const h = history(12_500);
  h.remove(...numbers(1, 11_000));
  for (const record of [h.records.first, h.records.second]) record.delete(12_499);
  const before = h.sent().length;
  const { isOver, entries, missing } = await h.check();
  const portions = h.sent().slice(before).filter((kind) => kind === "portion").length;
  assert.deepEqual([isOver, entries, missing, h.known(), portions], [true, 12_500, 1, [12_499], 6], "the first thousand, the two behind, each from both records");
});

test("what is damaged and was deleted since is counted no more", async () => {
  const h = history(12_000);
  for (const record of [h.records.first, h.records.second]) record.delete(5);
  await h.check();
  assert.equal((await h.look()).completeness.missing, 1);
  h.remove(5);
  assert.equal((await h.look()).completeness.missing, 0);
});

test("one usable record is whole if its entries and the deleted ones together are all up to its head", async () => {
  const h = history(6);
  h.remove(1, 4, 6);
  h.unreadable.add(h.records.first);
  const { events, completeness } = await h.look();
  assert.deepEqual([events, completeness], [[2, 3, 5].map(event), { comparison: "oneRecordUsable", damaged: 0, missing: 0, notCopied: 0, hasDeleted: true }]);
  h.records.second.delete(3);
  await assert.rejects(h.look(), "one of its entries is gone without a mark");
});

test("entries that wait for their copy behind deleted ones are shown, where the second record was put back from an older backup", async () => {
  const h = history(6);
  h.remove(2, 5);
  for (const ordinal of [4, 6]) h.records.second.delete(ordinal);
  h.heads.second = 3;
  const { events, marks, completeness } = await h.look();
  assert.deepEqual([events, marks.map(({ kind }) => kind), completeness.missing, completeness.damaged], [[1, 3, 4, 6].map(event), ["notCopied", "notCopied"], 0, 0]);
});

test("a history without a filter tells between its entries how many were deleted there, in both orders and on every page", () => {
  const whole = (ordinal: number) => ({ ordinal, kind: "whole" as const, event: ordinal });
  const shown = (entries: readonly number[], selection: Readonly<{ order?: "newestFirst"; afterOrdinal?: number; limit: number }>, through: number) => {
    const all = withDeleted(entries.map(whole), { filters: [], isSelfOnly: false, ...selection }, through);
    return [markedEvents(all), all.at(-1)?.ordinal];
  };
  const deleted = (position: number, count: number) => ({ kind: "deleted", position, count });
  assert.deepEqual(shown([3, 4, 9], { limit: 10 }, 12), [{ events: [3, 4, 9], marks: [deleted(0, 2), deleted(2, 4), deleted(3, 3)] }, 12]);
  assert.deepEqual(shown([9, 4, 3], { order: "newestFirst", limit: 10 }, 12), [{ events: [9, 4, 3], marks: [deleted(0, 3), deleted(1, 4), deleted(3, 2)] }, 1]);
  assert.deepEqual(shown([3, 4, 9], { limit: 3 }, 12), [{ events: [3, 4], marks: [deleted(0, 2)] }, 4], "the next page goes on behind the last place");
  assert.deepEqual(shown([9], { afterOrdinal: 4, limit: 3 }, 9), [{ events: [9], marks: [deleted(0, 4)] }, 9]);
  assert.deepEqual(shown([], { order: "newestFirst", limit: 3 }, 1_000_000), [{ events: [], marks: [deleted(0, 1_000_000)] }, 1]);
  assert.deepEqual(shown([], { limit: 3 }, 0), [{ events: [], marks: [] }, undefined]);
});
