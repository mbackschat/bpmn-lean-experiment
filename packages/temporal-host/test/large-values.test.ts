import assert from "node:assert/strict";
import { test } from "node:test";

import { firstDisagreement } from "./large-values.ts";

test("equal values agree, however deep", () => {
  let deep: unknown = 0;
  for (let level = 0; level < 100_000; level += 1) deep = { next: deep };
  let same: unknown = 0;
  for (let level = 0; level < 100_000; level += 1) same = { next: same };
  assert.equal(firstDisagreement(deep, same), null);
  assert.equal(firstDisagreement({ a: [1, "x", null, NaN], m: new Map([["k", 1]]) }, { a: [1, "x", null, NaN], m: new Map([["k", 1]]) }), null);
});

test("each kind of difference a strict deep comparison sees is reported at its path", () => {
  const cases: ReadonlyArray<readonly [unknown, unknown, string]> = [
    [{ a: { b: [1, 2] } }, { a: { b: [1, 3] } }, "$.a.b[1]: 2 where 3 was expected"],
    [[1, 2], [1], "$: 2 entries where 1 were expected"],
    [{ a: 1 }, { a: 1, b: undefined }, "$.b: missing where undefined was expected"],
    [{ a: 1, b: 2 }, { a: 1 }, "$.b: 2 where nothing was expected"],
    [{ a: 0 }, { a: -0 }, "$.a: 0 where -0 was expected"],
    [{ a: "1" }, { a: 1 }, "$.a: \"1\" where 1 was expected"],
    [[], {}, "$: array(0) where object was expected"],
    [new Map([["k", 1]]), new Map([["k", 2]]), "$.entries[0][1]: 1 where 2 was expected"],
    [new Set([1]), new Map(), "$: Set where Map was expected"],
  ];
  for (const [actual, expected, report] of cases) assert.equal(firstDisagreement(actual, expected), report);
});
