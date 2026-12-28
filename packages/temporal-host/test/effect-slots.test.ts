/** Which effects have a slot, for how long, and in which order the others come (`effect-slots.ts`). */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Loan, Standing } from "../src/effect-slots.ts";
import { effectFailedRunDue, effectOpen } from "./fixtures/host-views.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { givenBack, lend, linedUp, loanTerms, slotsOf } = await load("effect-slots") as typeof import("../src/effect-slots.ts");
const { untakenAfterMs } = await load("untaken-steps") as typeof import("../src/untaken-steps.ts");
const { hostWork } = await load("host-machine") as typeof import("../src/host-machine.ts");
const { callerHistoryEvents } = (await load("capacity") as typeof import("../src/capacity.ts")).chainCapacity;

const { longMs, shortMs } = loanTerms;
const keys = (prefix: string, count: number): string[] => Array.from({ length: count }, (_, index) => `${prefix}${String(index)}`);
const lent = (forMs: number, count: number): Loan[] => Array.from({ length: count }, () => ({ forMs, atMs: 0 }));
const standing = (entries: readonly (readonly [string, number, number | null])[]) => new Map<string, Standing>(entries.map(([key, atMs, sinceMs]) => [key, { atMs, sinceMs }]));

test("twenty-four slots are lent for an hour and eight for ten minutes, and a step takes a long one while there is any", () => {
  const due = keys("s", 40);
  const line = standing(due.map((key) => [key, 0, null]));
  assert.deepEqual(lend(loanTerms, line, due, []).map(({ key, forMs }) => [key, forMs]), due.slice(0, 32).map((key, index) => [key, index < 24 ? 3_600_000 : 600_000]));
  assert.deepEqual(lend(loanTerms, line, due, [...lent(longMs, 23), ...lent(shortMs, 7)]).map(({ forMs }) => forMs), [longMs, shortMs]);
  assert.deepEqual(lend(loanTerms, line, due, [...lent(longMs, 22), ...lent(shortMs, 8)]).map(({ forMs }) => forMs), [longMs, longMs]);
  assert.deepEqual(lend(loanTerms, line, due, [...lent(longMs, 24), ...lent(shortMs, 8)]), []);
});

test("a step that gave its slot back goes behind newer ones for an hour and no longer, and among such the longest ago is first", () => {
  const line = standing([["back", 100, 0], ["longer", 50, 0], ["soon", 100 + longMs - 1, null], ["late", 100 + longMs + 1, null]]);
  assert.deepEqual(lend(loanTerms, line, [...line.keys()], lent(shortMs, 0)).map(({ key }) => key), ["longer", "soon", "back", "late"]);
});

test("a stream of new steps does not keep one that gave its slot back waiting for ever", () => {
  let line = standing([["back", 0, 0]]);
  // Each minute one slot comes free and two new steps want one.
  for (let minute = 0; ; minute += 1) {
    assert.ok(minute <= 180, "it never had a turn");
    line = new Map([...line, ...standing([[`a${String(minute)}`, minute * 60_000, null], [`b${String(minute)}`, minute * 60_000, null]])]);
    const [next] = lend(loanTerms, line, [...line.keys()], lent(longMs, 31));
    if (next!.key === "back") break;
    line = new Map([...line].filter(([key]) => key !== next!.key));
  }
});

test("a step is untaken since its first turn, but for one that a Worker had meanwhile", () => {
  const first = givenBack(undefined, { forMs: shortMs, atMs: 1_000 }, 1_000 + shortMs);
  assert.deepEqual(first, { atMs: 1_000 + shortMs, sinceMs: 1_000 });
  assert.equal(givenBack(first, { forMs: longMs, atMs: first.atMs }, first.atMs + longMs + 200).sinceMs, 1_000);
  // Taken at once, lost, and offered again after the shortest pause.
  assert.equal(givenBack(first, { forMs: longMs, atMs: first.atMs }, first.atMs + longMs + 1_000).sinceMs, first.atMs + 1_000);
});

test("the line keeps what is still asked for, and a step whose next run is due later does not count as waiting", () => {
  const { key } = hostWork(effectOpen.openWaits[0]!)!;
  const line = linedUp(standing([["gone", 1, 0], [key, 2, 1]]), effectOpen, [key], 9);
  assert.deepEqual([...line], [[key, { atMs: 2, sinceMs: 1 }]]);
  assert.deepEqual([...linedUp(new Map(), effectOpen, [key], 9)], [[key, { atMs: 9, sinceMs: null }]]);
  assert.deepEqual(slotsOf(line, effectOpen, () => false, 9), { waiting: 1, givenBack: [{ occurrence: effectOpen.openWaits[0]!.id, sinceMs: 1 }] });
  assert.equal(slotsOf(line, effectOpen, (held) => held === key, 9).waiting, 0);
  const later = hostWork(effectFailedRunDue.openWaits[0]!)!;
  assert.deepEqual([later.dueMs! - 1, later.dueMs!].map((nowMs) => slotsOf(new Map(), effectFailedRunDue, () => false, nowMs).waiting), [0, 1]);
});

test("a short loan outlasts the time after which a step reads as untaken, and in a long one a full Run still has room for its Timers", () => {
  assert.ok(shortMs > untakenAfterMs);
  // Temporal ends a Run at 51,200 Events; a firing writes about five.
  assert.ok((51_200 - callerHistoryEvents) / (longMs / 1_000) > 5);
});
