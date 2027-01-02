import assert from "node:assert/strict";
import { test } from "node:test";

import { foreignTo, nextRate, phaseWord, planned, releaseOf, spanOf, usedIn, type Phase } from "./silent-phases.ts";
import type { Asked } from "./silent-rows.ts";

const asks = (fromS: number, toS: number | null, kind = "refused"): Asked => ({ fromMs: fromS * 1_000, toMs: toS === null ? null : toS * 1_000, kind: toS === null ? null : kind, code: null, silent: "S", events: 0, searches: [] });
const [silence, after] = [spanOf(0, planned.silence), spanOf(0, planned.after)];

test("the release begins with the first refusal and ends with the last of a Message that waited then", () => {
  const release = releaseOf([asks(0, 610), asks(300, 700), asks(609, 705), asks(650, 900), asks(700, null)]);
  assert.deepEqual(release, { fromMs: 610_000, toMs: 705_000 });
  assert.equal(releaseOf([asks(0, null), asks(0, 20, "noMatch")]), null);
});

test("a phase that holds another event says so", () => {
  const release = { fromMs: 610_000, toMs: 705_000 };
  assert.deepEqual(foreignTo(silence, release, after, [asks(0, 610)]), []);
  assert.equal(foreignTo(silence, release, after, [asks(0, 200)]).length, 1);
  assert.equal(foreignTo(silence, null, after, []).length, 1);
  assert.equal(foreignTo(silence, { fromMs: 380_000, toMs: 790_000 }, after, []).length, 2, "as the trial before, whose measured time began with the release");
});

test("the use of a phase is that between its nearest readings, and the next rate follows from it", () => {
  const sample = (atS: number, cpuS: number) => ({ atMs: atS * 1_000, used: new Map([["worker-0", { cpuS, heldBackS: 0, memoryMiB: 0 }], ["temporal", { cpuS: 99 * atS, heldBackS: 0, memoryMiB: 0 }]]), machine: { busy: atS * 2, disk: 0, taken: 0, all: atS * 4 }, loop: null as never, ownS: 0 });
  const samples = [sample(0, 0), sample(10, 1), sample(20, 5), sample(30, 9)];
  assert.deepEqual(usedIn(samples, { fromMs: 9_000, toMs: 31_000 }), { processors: 0.4, machinePercent: 50 });
  assert.equal(usedIn(samples, { fromMs: 9_000, toMs: 11_000 }), null);
  const calm = { base: 0.18, usual: 60 };
  assert.equal(nextRate(0, 0.18, calm, 0.33), 50);
  assert.equal(nextRate(50, 0.28, calm, 0.33), 75, "each of them took less than the usual ones");
  assert.equal(nextRate(50, 0.34, calm, 0.1), 6);
});

test("a phase is judged by the limits against the calm one, and the control says whether it was the load", () => {
  const phase = (ms: number, processors = 0.3, n = 200): Phase => ({ timesMs: Array.from({ length: n }, () => ms), finishedAMinute: 60, lost: 0, use: { processors, machinePercent: 50 } });
  const none = { foundNobody: 0, silentAnswered: 0, partLostTasks: 0 };
  assert.deepEqual(phaseWord(phase(300), phase(700), phase(600), none), { word: "NOT REFUTED", why: [], against: "NO WORSE THAN THE SAME LOAD" });
  assert.equal(phaseWord(phase(300), phase(2_000), phase(1_800), none).word, "REFUTED");
  assert.equal(phaseWord(phase(300), phase(2_000), phase(1_800), none).against, "NO WORSE THAN THE SAME LOAD");
  assert.equal(phaseWord(phase(300), phase(2_000), phase(600), none).against, "SILENCE COSTS MORE THAN THE SAME LOAD");
  assert.match(phaseWord(phase(300), phase(2_000), phase(600, 0.2), none).against, /away from the same use/u);
  assert.equal(phaseWord(phase(300), phase(300, 0.3, 100), null, none).word, "SAYS NOTHING", "one release has too few Messages, so two jobs are read together");
});
