/** PROBE, never merged: the judgement on slow and healthy targets. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { slowWord, type Ending, type Slow } from "./slow-rows.ts";

test("one Message that is open two minutes later refutes, one that ends otherwise does at any time, and nothing is said where too little was tried", () => {
  const well: readonly Ending[] = Array.from({ length: 100 }, (_, at) => ({ sentMs: at, endedMs: at + 500, kind: "committed" }));
  const all: Slow = { endings: well, later: well, expected: "committed", untilMs: 10_000, least: 90, sentInIt: 100, times: 3 };
  const word = (more: Partial<Slow>) => slowWord({ ...all, ...more }).word;
  assert.equal(word({}), "NOT REFUTED");
  assert.equal(word({ endings: [...well, { sentMs: 1, endedMs: null, kind: null }] }), "REFUTED");
  assert.equal(word({ endings: [...well, { sentMs: 1, endedMs: 10_001, kind: "committed" }] }), "REFUTED", "it was through, but too late");
  assert.equal(word({ later: [...well, { sentMs: 1, endedMs: 20_000, kind: "no-answer" }] }), "REFUTED");
  for (const more of [{ sentInIt: 80 }, { times: 1.5 }, { times: 9 }, { times: Number.NaN }]) assert.equal(word(more), "SAYS NOTHING", JSON.stringify(more));
});
