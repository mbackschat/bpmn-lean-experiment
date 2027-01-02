/** PROBE, never merged: the sums of the trial intake-costs-1 on readings whose answer is known, and that its program deploys no model that no test has compiled. */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { costOf, falls, finishesOf, idleOf, pricesOf, whyNoCourse, whyNoRate, type Span, type Tried } from "./costs-rows.ts";
import { grown, refusals, requestsDuring, useOf, writeMsOf, type Sample } from "./throughput-parts.ts";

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
test("above its capacity a Worker is held against what it could do, and below it against the wanted use", () => {
  // 300 a minute at 110 % is 273 that it could do. Ten a minute end in the window of three minutes, and those before and behind it do not count.
  const ended = [59_000, ...Array.from({ length: 30 }, (_, at) => 60_000 + at * 6_000), 240_000, Infinity];
  assert.deepEqual(finishesOf(ended, 60_000, 240_000, 300, 1.1), { aMinute: 10, couldAMinute: 273, sharePercent: 4, isEnough: false });
  assert.equal(finishesOf(Array.from({ length: 546 }, (_, at) => 60_000 + at), 60_000, 240_000, 300, 1.1).isEnough, true);
  const course = (wantedPercent: number, usedBeforeTheStopPercent: number, machinePercent = 50) => whyNoCourse({ wantedPercent, usedBeforeTheStopPercent, machinePercent }).length;
  assert.deepEqual([course(85, 80), course(85, 70), course(85, 85, 90), course(110, 99), course(110, 85)], [0, 1, 1, 0, 1]);
});
test("a use tells the time that the machine waited for its disk and the time that its host took away", () => {
  const sample = (atMs: number, busy: number, disk: number, taken: number, all: number): Sample => ({ atMs, used: new Map([["worker-1", { cpuS: atMs / 2_000, heldBackS: 0, memoryMiB: 1 }]]), machine: { busy, disk, taken, all }, loop: { idle: 0, active: 0, utilization: 0 }, ownS: 0 });
  const { machinePercent, waitingForDiskPercent, takenByTheHostPercent } = useOf(sample(0, 0, 0, 0, 0), sample(1_000, 50, 20, 5, 100), 1);
  assert.deepEqual([machinePercent, waitingForDiskPercent, takenByTheHostPercent], [50, 20, 5]);
});
test("the time of one of the server's writes is read from its own counters, in seconds there", async (context) => {
  let [seconds, count] = [2, 400];
  const line = (what: string, value: number): string => `persistence_latency_${what}{operation="UpdateWorkflowExecution",service_name="history"} ${String(value)}\npersistence_latency_${what}{operation="GetWorkflowExecution",service_name="history"} 999\n`;
  context.mock.method(globalThis, "fetch", async () => new Response(line("sum", seconds) + line("count", count)));
  const before = await refusals();
  assert.equal(writeMsOf(grown(before, await refusals())), null);
  [seconds, count] = [2.5, 500];
  assert.equal(writeMsOf(grown(before, await refusals())), 5);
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
