/** PROBE, never merged: the sums of the trial intake-costs-1 on readings whose answer is known, and that its program deploys no model that no test has compiled. */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { costOf, falls, idleOf, pricesOf, whyNoRate, type Span, type Tried } from "./costs-rows.ts";
import { grown, requestsDuring } from "./throughput-parts.ts";

const span = (ms: number, worker: number, server: number): Span => ({ ms, used: { worker, server } });
test("what a container uses for nothing is taken off by the time, and a cost that comes late is told", () => {
  const idle = idleOf([span(100, 1, 4), span(300, 3, 12)]);
  assert.deepEqual(idle, { worker: 0.01, server: 0.04 });
  const tried: Tried[] = [5, 6, 7, 30].map((cost) => ({ tookMs: cost, during: span(400, 4 + cost, 16 + 2 * cost), after: span(300, 3, 12 + 2) }));
  const { n, tookMs, ms } = costOf(tried, idle);
  assert.deepEqual([n, tookMs], [4, 6]);
  assert.deepEqual(ms, { worker: { median: 6, p95: 30, mean: 12, lateMs: 0 }, server: { median: 12, p95: 60, mean: 24, lateMs: 2 } });
});
test("a rate that was not held or that filled the machine says nothing of the Worker, and the others give its price", () => {
  const good = { aMinute: 150, finishedAMinute: 150, workerPercent: 25, machinePercent: 40, held: true };
  const all = [good, { aMinute: 300, finishedAMinute: 300, workerPercent: 50, machinePercent: 80, held: true }, { aMinute: 600, finishedAMinute: 400, workerPercent: 99, machinePercent: 99, held: false }];
  assert.deepEqual(all.map((rate) => whyNoRate(rate).length), [0, 0, 2]);
  const prices = pricesOf(all);
  assert.deepEqual([prices?.rates, prices?.mean, prices?.useOfOneWorkerPercent, prices?.aMinuteAt[75]], [2, 100, { 300: 50, 600: 100 }, { 1: 450, 2: 900, 4: 1_800 }]);
  assert.equal(pricesOf([{ ...good, held: false }]), null);
});
test("the first line reads each whole minute after the return", () => {
  assert.deepEqual([falls(11, [200, 90, 14, 15]), falls(11, [200, 210, 100, 11]), falls(11, [200, 90, 95, 40])], [true, false, false]);
});
test("the program deploys no model of its own", () => {
  const text = readFileSync(new URL("intake-costs.ts", import.meta.url), "utf8");
  const taken = /import \{([^}]*)\} from "\.\/throughput-model\.ts"/u.exec(text)?.[1]?.split(",").map((name) => name.trim()) ?? [];
  assert.ok(taken.includes("modelsOfCosts"));
  for (const maker of ["waiter", "ordinary", "standing", "person", "growing", "shortOne", "largeOne"]) assert.ok(!taken.includes(maker), maker);
  assert.ok(!text.includes("wireProgram") && !/\bnames:/u.test(text));
});
test("a row counts its own requests alone, though the server publishes its counts once a second", async (context) => {
  let [asked, published] = [0, 0];
  const publishing = setInterval(() => { published = asked; }, 1_000);
  context.after(() => { clearInterval(publishing); });
  context.mock.method(globalThis, "fetch", async () => new Response(`service_requests{operation="RespondQueryTaskCompleted",service_name="frontend"} ${String(published)}\n`));
  const rows: (number | undefined)[] = [];
  asked += 15;
  for (const own of [4, 3, 0]) {
    const { before, after } = await requestsDuring(async () => { asked += own; });
    rows.push(grown(before, after)["frontend RespondQueryTaskCompleted"] ?? 0);
  }
  assert.deepEqual(rows, [4, 3, 0]);
});
