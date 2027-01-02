/** PROBE, never merged: the reading of a Worker's own words about the clean-ups of its memory. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { causeWord, cleanUpsIn, metOne, type Half } from "./clean-ups.ts";

// Written by Node 26.14.0 and 26.15.1, with the time that Docker puts before each line.
const log = [
  "2027-01-02T09:00:10.000000000Z [1:0x782680c000]       49 ms: Scavenge 8.1 (8.8) -> 7.8 (9.5) MB, pooled: 0.0 MB, 0.36 / 0.00 ms (average mu = 1.000, current mu = 1.000) allocation failure; ",
  "2027-01-02T09:00:11.500000000Z [1:0x782680c000]       98 ms: Incremental Mark-Compact 461.7 (476.2) -> 350.0 (464.7) MB, pooled: 0.0 MB, 122.14 / 0.00 ms (+ 0.1 ms in 9 steps since start of marking, biggest step 0.1 ms, walltime since start of marking 1400 ms) (average mu = 0.766, current mu = 0.766) finalize incremental marking via stack guard; GC in old space requested",
  "2027-01-02T09:00:20.000000000Z [1:0x78269a8000]     9076 ms: Mark-Compact (reduce) 86.9 (106.0) -> 75.1 (90.4) MB, pooled: 0.5 MB, 800.43 / 0.00 ms (average mu = 0.888, current mu = 0.888) last resort; GC in old space requested",
  "2027-01-02T09:00:21.000000000Z INTAKE order-paid put off, silent, 1", ""].join("\n");
const second = Date.parse("2027-01-02T09:00:00Z");

test("each clean-up of the whole heap has its thread, its time from the start of the marking on and what is left, and the short ones are none", () => {
  assert.deepEqual(cleanUpsIn(log).map(({ thread, fromMs, toMs, heapMiB }) => [thread, Math.round(fromMs - second), toMs - second, heapMiB]), [["0x782680c000", 10_100, 11_500, 350], ["0x78269a8000", 19_200, 20_000, 75.1]]);
});

test("a Message met a clean-up if it was under way at any moment of one", () => {
  const all = cleanUpsIn(log);
  const at = (fromS: number, tookMs: number) => ({ sentMs: second + fromS * 1_000, tookMs });
  assert.equal(metOne([at(9, 1_200), at(12, 500)], all, 200), 50);
  assert.equal(metOne([at(19, 900)], all, 1_000), 0, "a shorter one is not asked for");
  assert.equal(metOne([], all, 200), null);
});

test("the bundle is the cause only if the other one cures both, and nothing is said where the fault did not come", () => {
  const whole: Half = { calmP95Ms: 600, p95Ms: 2_600, longestMs: 3_000, heapMiB: 400, slow: 14, slowMetOne: 90 };
  const own: Half = { calmP95Ms: 600, p95Ms: 800, longestMs: 400, heapMiB: 110, slow: 1, slowMetOne: 0 };
  assert.equal(causeWord(whole, own).word, "IT IS THE BUNDLE");
  for (const less of [{ p95Ms: 2_000 }, { longestMs: 2_200 }, { heapMiB: 300 }]) assert.equal(causeWord(whole, { ...own, ...less }).word, "REFUTED", JSON.stringify(less));
  assert.equal(causeWord({ ...whole, slowMetOne: 30 }, own).word, "REFUTED", "slow ones that met none have another cause");
  for (const less of [{ p95Ms: 800 }, { p95Ms: null }]) assert.equal(causeWord({ ...whole, ...less }, own).word, "SAYS NOTHING");
});
