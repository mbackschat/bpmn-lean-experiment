import assert from "node:assert/strict";
import { test } from "node:test";

import { useListClicks } from "../src/use-spent-press.ts";
import type { ListEntry } from "../src/use-spent-press.ts";
import { pageOf } from "./hook-page.ts";

type Shown = Readonly<{ above?: string; entries: readonly ListEntry[] }>;

const list = (...entries: readonly (string | ListEntry)[]): Shown => ({ above: "", entries: entries.map((entry) => typeof entry === "string" ? [entry] : entry) });

/** The entries whose button takes no pointer for a moment, once the list that was `before` is `after`. */
function moved(before: Shown, after: Shown): readonly string[] {
  let shown = before;
  const page = pageOf(() => useListClicks(shown.above, shown.entries));
  shown = after;
  page.draw();
  // A time long past, which a click has only on an entry that has never moved.
  const held = after.entries.map(([name]) => name).filter((name) => !page.result.takes({ detail: 1, timeStamp: 0 }, name));
  page.leave();
  return held;
}

test("only an entry that came under another place holds its click back", () => {
  assert.deepEqual(moved({ entries: [] }, list("a", "b")), [], "the first showing");
  assert.deepEqual(moved(list(), list("a")), ["a"], "into a list that was shown empty");
  assert.deepEqual(moved(list("a", "b"), list("a", "b", "c")), ["c"], "one came below");
  assert.deepEqual(moved(list("a", "b", "c"), list("a", "b")), [], "one went below");
  assert.deepEqual(moved(list("a", "b", "c"), list("b", "c")), ["b", "c"], "one went above");
  assert.deepEqual(moved(list("b", "c"), list("a", "b", "c")), ["a", "b", "c"], "one came above");
  assert.deepEqual(moved(list("a", "b"), list("x", "b")), ["x", "b"], "one above was replaced");
  assert.deepEqual(moved(list("a", "b", "c"), list("b", "a", "c")), ["b", "a"], "two above changed places among themselves");
  assert.deepEqual(moved(list(["a", "short"], "b"), list(["a", "tall"], "b")), ["a", "b"], "one above changed its shape");
  assert.deepEqual(moved(list("a", ["b", "short"]), list("a", ["b", "tall"])), ["b"], "one below changed its shape");
  assert.deepEqual(moved(list("a"), { above: "a message", entries: [["a"]] }), ["a"], "a message came above the list");
});
