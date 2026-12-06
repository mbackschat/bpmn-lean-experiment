import assert from "node:assert/strict";
import { test } from "node:test";

import { scheduleDisagreement, seededPick } from "./schedule-agreement.ts";

const run = (result: unknown, journal: unknown[], status = "running") => ({ result, hostViews: [{ status, journal }] });

test("a run whose journal only reorders its transitions agrees", () => {
  assert.equal(scheduleDisagreement(run({ a: 1 }, ["x", "y"]), run({ a: 1 }, ["y", "x"])), null);
});

test("a changed result, view field, view count or transition disagrees", () => {
  assert.equal(scheduleDisagreement(run({ a: 1 }, []), run({ a: 2 }, [])), "result");
  assert.equal(scheduleDisagreement(run(1, [], "running"), run(1, [], "completed")), "host view 0");
  assert.equal(scheduleDisagreement(run(1, ["x", "y"]), run(1, ["x", "x"])), "host view 0 journal");
  assert.equal(scheduleDisagreement(run(1, []), { result: 1, hostViews: [] }), "host view count");
});

test("a seeded pick replays and stays within its options", () => {
  const first = seededPick(3);
  const sequence = Array.from({ length: 50 }, (_, round) => first(7, round));
  const again = seededPick(3);
  assert.deepEqual(Array.from({ length: 50 }, (_, round) => again(7, round)), sequence);
  assert.ok(sequence.every((pick) => pick >= 0 && pick < 7));
  assert.ok(new Set(sequence).size > 1, "the pick varies");
});
