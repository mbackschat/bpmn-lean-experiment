/** Which effects have a slot, for how long, and in which order the others come (`effect-slots.ts`). */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { EndedLoan, Loan, Standing } from "../src/effect-slots.ts";
import { effectFailedRunDue, effectOpen } from "./fixtures/host-views.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const slots = await load("effect-slots") as typeof import("../src/effect-slots.ts");
const { LoanEnd, givenBack, linedUp, loanTerms, slotsOf } = slots;
const { untakenAfterMs } = await load("untaken-steps") as typeof import("../src/untaken-steps.ts");
const { hostWork } = await load("host-machine") as typeof import("../src/host-machine.ts");
const { callerHistoryEvents } = (await load("capacity") as typeof import("../src/capacity.ts")).chainCapacity;

const { longMs, shortMs } = loanTerms;
const keys = (prefix: string, count: number): string[] => Array.from({ length: count }, (_, index) => `${prefix}${String(index)}`);
const lent = (forMs: number, count: number, again = false): Loan[] => Array.from({ length: count }, () => ({ forMs, atMs: 0, again }));
const standing = (entries: readonly (readonly [string, number, number | null])[]) =>
  new Map<string, Standing>(entries.map(([key, atMs, sinceMs]) => [key, { atMs, back: sinceMs === null ? null : { sinceMs, handlerErrors: null } }]));
const lend = (line: ReadonlyMap<string, Standing>, due: readonly string[], loans: readonly Loan[]) =>
  slots.lend(loanTerms, line, due, loans, 7).map(({ key, loan }) => ({ key, ...loan }));

test("twenty-four slots are lent for an hour and eight for ten minutes, and a step takes a long one while there is any", () => {
  const due = keys("s", 40);
  const line = standing(due.map((key) => [key, 0, null]));
  assert.deepEqual(lend(line, due, []).map(({ key, forMs }) => [key, forMs]), due.slice(0, 32).map((key, index) => [key, index < 24 ? 3_600_000 : 600_000]));
  assert.deepEqual(lend(line, due, [...lent(longMs, 23), ...lent(shortMs, 7)]).map(({ forMs }) => forMs), [longMs, shortMs]);
  assert.deepEqual(lend(line, due, [...lent(longMs, 22), ...lent(shortMs, 8)]).map(({ forMs }) => forMs), [longMs, longMs]);
  assert.deepEqual(lend(line, due, [...lent(longMs, 24), ...lent(shortMs, 8)]), []);
});

test("a step that gave its slot back goes behind newer ones for an hour and no longer, and among such the longest ago is first", () => {
  const line = standing([["back", 100, 0], ["longer", 50, 0], ["soon", 100 + longMs - 1, null], ["late", 100 + longMs + 1, null]]);
  assert.deepEqual(lend(line, [...line.keys()], lent(shortMs, 0)).map(({ key }) => key), ["longer", "soon", "back", "late"]);
});

test("of the eight slots lent for ten minutes four at least go to new steps, however long others wait that gave one back", () => {
  const old = keys("old", 40);
  const line = standing([...old.map((key, index) => [key, index, 0] as const), ...keys("new", 3).map((key) => [key, 9 * longMs, null] as const)]);
  const next = (again: number, fresh: number, free = 1): string[] =>
    lend(line, [...line.keys()], [...lent(longMs, 24), ...lent(shortMs, again, true), ...lent(shortMs, fresh)].slice(0, 32 - free)).map(({ key }) => key);
  assert.deepEqual([next(4, 3), next(7, 0), next(3, 4)], [["new0"], ["new0"], ["old0"]]);
  assert.deepEqual(next(0, 0, 8), ["old0", "old1", "old2", "old3", "new0", "new1", "new2", "old4"], "and to the others where no new one waits");
  assert.deepEqual(lend(line, [...line.keys()], [...lent(longMs, 23), ...lent(shortMs, 8, true)]), [{ key: "old0", forMs: longMs, atMs: 7, again: true }]);
});

test("a stream of new steps does not keep one that gave its slot back waiting for ever", () => {
  let line = standing([["back", 0, 0]]);
  // Each minute one slot comes free and two new steps want one.
  for (let minute = 0; ; minute += 1) {
    assert.ok(minute <= 180, "it never had a turn");
    line = new Map([...line, ...standing([[`a${String(minute)}`, minute * 60_000, null], [`b${String(minute)}`, minute * 60_000, null]])]);
    const [next] = lend(line, [...line.keys()], lent(longMs, 31));
    if (next!.key === "back") break;
    line = new Map([...line].filter(([key]) => key !== next!.key));
  }
});

test("a step is untaken since its first turn however late its slot came back, but for one that a Worker had meanwhile, whose errors stay counted", () => {
  const loan = (forMs: number, atMs: number): Loan => ({ forMs, atMs, again: false });
  const untaken = (handlerErrors: number | null): EndedLoan => ({ by: LoanEnd.Untaken, handlerErrors });
  const first = givenBack(undefined, loan(shortMs, 1_000), 1_000 + shortMs + 5_000, untaken(null));
  assert.deepEqual(first, { atMs: 1_000 + shortMs + 5_000, back: { sinceMs: 1_000, handlerErrors: null } });
  const again = loan(longMs, first.atMs);
  assert.deepEqual(givenBack(first, again, first.atMs + 2 * longMs, untaken(null)).back, first.back);
  const taken = givenBack(first, again, first.atMs + longMs + 2_000, untaken(2));
  assert.deepEqual(taken.back, { sinceMs: first.atMs + 2_000, handlerErrors: 2 });
  assert.deepEqual(givenBack(taken, again, first.atMs + 9 * longMs, untaken(null)).back, taken.back);
  assert.equal(givenBack(taken, again, first.atMs + 9 * longMs, untaken(0)).back?.handlerErrors, 2, "a Worker that was lost left no count");
  const called = givenBack(first, again, 7 * longMs, { by: LoanEnd.Unanswered, handlerErrors: 1 });
  assert.deepEqual(called, { atMs: 7 * longMs, back: { sinceMs: null, handlerErrors: 1 } }, "a Worker had it to the end, so it is not untaken");
  assert.deepEqual(givenBack(called, loan(shortMs, 7 * longMs), 8 * longMs, untaken(null)).back, { sinceMs: 7 * longMs, handlerErrors: 1 }, "until nobody takes its next Activity");
});

test("the line keeps what is still asked for, and a step whose next run is due later does not count as waiting", () => {
  const { key } = hostWork(effectOpen.openWaits[0]!)!;
  const line = linedUp(standing([["gone", 1, 0], [key, 2, 1]]), effectOpen, [key], 9);
  assert.deepEqual([...line], [[key, { atMs: 2, back: { sinceMs: 1, handlerErrors: null } }]]);
  assert.deepEqual([...linedUp(new Map(), effectOpen, [key], 9)], [[key, { atMs: 9, back: null }]]);
  assert.deepEqual(slotsOf(line, effectOpen, () => false, 9), { waiting: 1, givenBack: [{ occurrence: effectOpen.openWaits[0]!.id, sinceMs: 1, taken: false }] });
  assert.equal(slotsOf(line, effectOpen, (held) => held === key, 9).waiting, 0);
  const called = new Map([[key, { atMs: 2, back: { sinceMs: null, handlerErrors: 0 } }]]);
  assert.deepEqual(slotsOf(called, effectOpen, () => true, 9).givenBack, [{ occurrence: effectOpen.openWaits[0]!.id, sinceMs: null, taken: true }]);
  const later = hostWork(effectFailedRunDue.openWaits[0]!)!;
  assert.deepEqual([later.dueMs! - 1, later.dueMs!].map((nowMs) => slotsOf(new Map(), effectFailedRunDue, () => false, nowMs).waiting), [0, 1]);
});

test("a short loan outlasts the time after which a step reads as untaken, and in a long one a full Run still has room for its Timers", () => {
  assert.ok(shortMs > untakenAfterMs);
  // Temporal ends a Run at 51,200 Events; a firing writes about five.
  assert.ok((51_200 - callerHistoryEvents) / (longMs / 1_000) > 5);
});
