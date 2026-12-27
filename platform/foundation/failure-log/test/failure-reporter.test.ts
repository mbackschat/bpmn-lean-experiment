import assert from "node:assert/strict";
import { test } from "node:test";

import { createFailureReporter } from "@bpmn-lean/platform-failure-log";

const minute = 60_000;

type Line = Readonly<{
  event: string;
  family: string;
  repeated?: number;
  others?: number;
  error: Readonly<{ name: string; code?: unknown; stack?: readonly string[] }>;
}>;

function reporter() {
  const lines: string[] = [];
  const clock = { now: 0 };
  const report = createFailureReporter<"a" | "b">("recoveryFailure", { writeLine: (line) => { lines.push(line); }, now: () => clock.now });
  return { clock, report, told: () => lines.splice(0).map((line) => JSON.parse(line) as Line) };
}

/** An error that was thrown at a place of its own. */
function thrownAt(line: number): Error {
  const error = new Error(`stored value ${line}`);
  error.stack = `Error: stored value ${line}\n    at file://${import.meta.filename}:${line}:1`;
  return error;
}

test("a line names family, class and place of a failure, and never its message", () => {
  const { report, told } = reporter();
  report("a", new TypeError("the customer's name"));
  const [line, ...further] = told();
  assert.deepEqual(further, []);
  assert.deepEqual([line?.event, line?.family, line?.error.name], ["recoveryFailure", "a", "TypeError"]);
  assert.match(line?.error.stack?.[0] ?? "", /failure-reporter\.test\.ts:\d+:\d+$/u);
  assert.ok(!JSON.stringify(line).includes("customer"));
});

test("the same failure is told again after five minutes, with the number that was not told", () => {
  const { clock, report, told } = reporter();
  const same = (code: number) => Object.assign(thrownAt(1), { code });
  report("a", same(14));
  clock.now = 5 * minute - 1;
  report("a", same(14));
  report("a", same(14));
  assert.deepEqual(told().map(({ repeated }) => repeated), [undefined]);

  report("a", same(7));
  report("a", thrownAt(2));
  report("b", same(14));
  assert.deepEqual(told().map(({ family, error }) => [family, error.code]), [["a", 7], ["a", undefined], ["b", 14]], "another code, place or family is another failure");

  clock.now = 5 * minute;
  report("a", same(14));
  assert.deepEqual(told().map(({ repeated }) => repeated), [2]);
  clock.now = 10 * minute;
  report("a", same(14));
  assert.deepEqual(told().map(({ repeated }) => repeated), [undefined]);
});

test("a family whose failures differ all the time writes 17 lines in five minutes and hides no other family's", () => {
  const { clock, report, told } = reporter();
  for (let place = 1; place <= 1_000; place += 1) report("a", thrownAt(place));
  report("b", thrownAt(1));
  const first = told();
  assert.deepEqual(first.map(({ family }) => family), [...Array<string>(17).fill("a"), "b"]);
  assert.deepEqual(first.map(({ others }) => others).slice(15), [undefined, 0, undefined]);

  clock.now = 5 * minute;
  for (let place = 2_001; place <= 3_000; place += 1) report("a", thrownAt(place));
  const second = told();
  assert.equal(second.length, 17);
  assert.equal(second.at(-1)?.others, 983, "what was not told is counted");
});

test("a sink or a clock that fails never reaches the caller", () => {
  const broken = () => { throw new Error("closed"); };
  assert.doesNotThrow(() => { createFailureReporter("event", { writeLine: broken })("a", new Error("cause")); });
  assert.doesNotThrow(() => { createFailureReporter("event", { writeLine: () => undefined, now: broken })("a", new Error("cause")); });
});
