/** How the guard of the recurring statements tells one that reads more from one that is given more. Its statements run over the real database elsewhere. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { grownPages, itemsGiven, toMeasure, withItemsOf } from "./support/statement-pages.ts";

const asked = (...values: readonly unknown[]) => ({ text: "SELECT", values });

test("a statement that is given more items than before is asked with as many as then", () => {
  const before = new Map([[0, 2], [3, 9], [5, 15]]);
  assert.deepEqual(withItemsOf(asked("family", ["a", "b", "c", "d"], [1, 2, 3, 4], ["other"]), before), asked("family", ["a", "b", "c"], [1, 2, 3], ["other"]));
  assert.deepEqual(withItemsOf(asked(["a", "b"]), new Map([[0, 2]])), asked(["a"]), "one at least, as without any it reads nothing");
  for (const [query, earlier] of [[asked(["a", "b"]), new Map([[5, 15]])], [asked(["a", "b"]), undefined], [asked("family"), before], [{ text: "SELECT" }, before]] as const) assert.equal(withItemsOf(query, earlier), query);
});

test("the items of a statement are those of its longest list", () => {
  assert.deepEqual([asked("family", [1, 2, 3], [1]), asked("family", Buffer.from("key")), { text: "SELECT" }].map(itemsGiven), [3, 0, 0]);
});

test("a statement is held to what it read for as many items, or for the next smaller number", () => {
  const before = new Map([[0, 104], [3, 9]]);
  assert.equal(grownPages(before, new Map([[0, 176], [3, 33]])), null);
  assert.deepEqual(grownPages(before, new Map([[0, 104], [3, 34]])), { items: 3, pages: 34, earlier: [3, 9] });
  assert.deepEqual(grownPages(before, new Map([[0, 620]])), { items: 0, pages: 620, earlier: [0, 104] });
  assert.deepEqual(grownPages(before, new Map([[2, 500]])), { items: 2, pages: 500, earlier: [3, 9] });
  assert.deepEqual(grownPages(new Map([[1, 9], [1_000, 9_000]]), new Map([[900, 5_000]])), { items: 900, pages: 5_000, earlier: [1, 9] });
  assert.equal(grownPages(new Map([[0, 2]]), new Map([[3, 23]])), null, "without any items where nothing else is known");
  assert.deepEqual([grownPages(new Map(), new Map([[0, 20]])), grownPages(new Map(), new Map([[0, 21]]))], [null, { items: 0, pages: 21, earlier: null }]);
});

test("a statement that is given fewer items than ever before may read no more than it did for more", () => {
  const before = new Map([[1_000, 1_500]]);
  assert.deepEqual(grownPages(before, new Map([[3, 2_000]])), { items: 3, pages: 2_000, earlier: [1_000, 1_500] });
  assert.equal(grownPages(before, new Map([[3, 1_500]])), null);
});

test("a statement is measured with a single item too, so that whatever it is given later can be compared with fewer", () => {
  const many = asked("family", Array.from({ length: 1_000 }, (_, index) => index));
  const first = toMeasure(many, undefined);
  assert.deepEqual(first.map(itemsGiven), [1_000, 1]);
  for (const query of [asked("family", [7]), asked("family")]) assert.deepEqual(toMeasure(query, undefined), [query]);
  // It goes through a table of 2,000 pages by then, whatever it is given.
  const [before, few] = [new Map(first.map((query) => [itemsGiven(query), itemsGiven(query) === 1 ? 9 : 2_500])), asked("family", [1, 2, 3])];
  const [later, ...others] = toMeasure(few, before);
  assert.deepEqual([itemsGiven(later!), others], [1, []]);
  assert.deepEqual(grownPages(before, new Map([[itemsGiven(later!), 2_000]])), { items: 1, pages: 2_000, earlier: [1, 9] });
});
