/** What the engine tells of an instance that somebody names and that the platform has no record of. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { EnginePopulationLook } from "@bpmn-lean/platform-contracts";
import { InstanceWithoutRecord } from "@bpmn-lean/platform-operate";
import type { EnginePopulationFinding, KnownEnginePopulation } from "@bpmn-lean/platform-operate";

const hour = 3_600_000;
const known: KnownEnginePopulation = {
  firstRunId: "run", recordedAtEpochMs: 0, sameSinceEpochMs: 0, seenRunStartedAtEpochMs: 0, seenHistoryLength: 1, seenAtEpochMs: hour, olderSinceEpochMs: null,
};
const found = (change: Partial<KnownEnginePopulation> = {}, look: EnginePopulationFinding["look"] = EnginePopulationLook.Same): EnginePopulationFinding =>
  ({ look, bound: true, known: { ...known, ...change }, failure: null });
const missing = { status: "missing" } as const;

type Start = Awaited<ReturnType<ConstructorParameters<typeof InstanceWithoutRecord>[0]["engine"]["instanceStart"]>>;

function asking(start: Start | ((id: string) => Promise<Start>), population: () => Promise<EnginePopulationFinding> = async () => found(), sharedForMs = 60_000) {
  const asked: string[] = [];
  let looks = 0;
  const instances = new InstanceWithoutRecord({
    engine: { instanceStart: async (id) => { asked.push(id); return typeof start === "function" ? await start(id) : start; } },
    population: { look: async () => { looks += 1; return await population(); } }, refuseDeleted: async () => undefined, sharedForMs,
  });
  return { instances, asked, looks: () => looks };
}

test("an instance that the engine never had, or that is over, has nothing open, and one that runs is still to be recorded", async () => {
  assert.equal(await asking(missing).instances.ask("mistyped"), "none");
  assert.equal(await asking({ status: "notCommitted" }).instances.ask("a"), "none");
  assert.equal(await asking({ status: "committed", directIntent: null, ended: true }).instances.ask("a"), "none");
  const running = asking({ status: "committed", directIntent: null, ended: false });
  assert.equal(await running.instances.ask("a"), "running");
  assert.equal(running.looks(), 0);
});

test("an engine that is undecided or has another instance of that identity tells nothing", async () => {
  for (const status of ["undecided", "otherInstance"] as const) assert.equal(await asking({ status }).instances.ask("a"), "unknown", status);
});

test("a question without an answer ends with the limit of a silent engine", async (context) => {
  context.mock.timers.enable({ apis: ["setTimeout"] });
  const answer = asking(() => new Promise(() => undefined)).instances.ask("a");
  for (let turn = 0; turn < 10; turn += 1) await new Promise(setImmediate);
  context.mock.timers.tick(5_000);
  assert.equal(await answer, "unknown");
});

test("what Temporal does not know is gone only where it has shown the engine of the store for a while, and no older state of it", async () => {
  const tells = async (finding: EnginePopulationFinding) => await asking(missing, async () => finding).instances.ask("a");
  assert.equal(await tells(found({ sameSinceEpochMs: 1 })), "tooEarly", "found for less than an hour");
  assert.equal(await tells(found({ sameSinceEpochMs: null })), "unknown");
  assert.equal(await tells(found({ olderSinceEpochMs: 1 })), "unknown", "put back");
  assert.equal(await tells(found({ sameSinceEpochMs: 1, olderSinceEpochMs: 2 })), "unknown", "put back within the first hour");
  for (const look of [EnginePopulationLook.Other, EnginePopulationLook.Absent, EnginePopulationLook.Ended, EnginePopulationLook.Unanswered]) {
    assert.equal(await tells(found({ sameSinceEpochMs: 1 }, look)), "unknown", look);
  }
  assert.equal(await tells({ ...found(), known: null }), "unknown");
});

test("one answer serves all who ask for the same instance until its time is over", async () => {
  const { instances, asked, looks } = asking(missing, undefined, 20);
  assert.deepEqual(await Promise.all([instances.ask("a"), instances.ask("a"), instances.ask("b")]), ["none", "none", "none"]);
  assert.equal(await instances.ask("a"), "none");
  assert.deepEqual(asked, ["a", "b"]);
  assert.ok(looks() <= 2);
  await new Promise((resolve) => setTimeout(resolve, 60));
  await instances.ask("a");
  assert.deepEqual(asked, ["a", "b", "a"]);
});

test("a failure is told to those who waited for it, and the next one asks anew", async () => {
  let broken = true;
  const { instances, asked } = asking(missing, async () => { if (broken) throw new Error("no database"); return found(); });
  await assert.rejects(Promise.all([instances.ask("a"), instances.ask("a")]), /no database/u);
  broken = false;
  assert.equal(await instances.ask("a"), "none");
  assert.deepEqual(asked, ["a", "a"]);
});

test("addresses typed at random get ten questions at a time and a hundred answers kept, and no more", async () => {
  const answers: ((start: Start) => void)[] = [];
  const { instances, asked } = asking(() => new Promise((resolve) => { answers.push(resolve); }));
  const first = Array.from({ length: 10 }, (_, index) => instances.ask(`first-${String(index)}`));
  assert.equal(await instances.ask("eleventh"), "unknown");
  for (const answer of answers) answer({ status: "notCommitted" });
  assert.deepEqual(new Set(await Promise.all(first)), new Set(["none"]));

  const many = asking({ status: "notCommitted" });
  for (let index = 0; index < 100; index += 1) assert.equal(await many.instances.ask(`typed-${String(index)}`), "none");
  assert.equal(await many.instances.ask("one more"), "unknown");
  assert.equal(await many.instances.ask("typed-0"), "none");
  assert.deepEqual([asked.length, many.asked.length], [10, 100]);
});
