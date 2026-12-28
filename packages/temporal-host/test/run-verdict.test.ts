/**
 * What the Worker does with each answer about a Run's program (docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md, "Capacity and
 * Continue-As-New"): a refusal ends a start and never a running instance, a check that did not finish for the program's own
 * sake lets the instance go on, and one that failed for the engine's sake fails the Workflow Task, which Temporal repeats.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { AdmissionVerdict } from "../src/admission-service.ts";
import type { Judges, RunToBuild } from "../src/run-verdict.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { AdmissionNotReached, AdmissionOutOfMemory, AdmissionThreadFailed, AdmissionTookTooLong, admissionLimits } =
  await load("admission-service") as typeof import("../src/admission-service.ts");
const { RunKind } = await load("host-contract") as typeof import("../src/host-contract.ts");
const { RefusedWhileRunning, programVerdict, verdictWaitMs } = await load("run-verdict") as typeof import("../src/run-verdict.ts");
const { instanceTaskTimeout } = await load("capacity") as typeof import("../src/capacity.ts");

const program = { some: "program" };
const run = (over: Partial<RunToBuild> & { readonly kind?: string } = {}): RunToBuild =>
  ({ workflowId: "W", args: { kind: over.kind ?? RunKind.Start, program }, replaying: false, taskTimeoutMs: 30_000, ...over });
const refusal: AdmissionVerdict = { skipped: [], refusals: [{ code: "flow.x", element: "E", related: [], property: null }, { code: "flow.y", element: "F", related: [], property: null }] };

/** Judges that answer `verdict`, with what the log was told. */
function judging(verdict: AdmissionVerdict, open: Judges["open"] = () => assert.fail("nobody asks whether the Run is open")) {
  const told: Readonly<Record<string, unknown>>[] = [];
  const judges: Judges = { admit: async () => verdict, open, warn: (_message, about) => { told.push(about); }, stopping: new AbortController().signal };
  return { judges, told };
}

test("a Run whose program is admitted, or that the codec cannot read, goes on, whatever Run it is", async () => {
  for (const verdict of [{ refusals: [], skipped: [] }, "undecodable"] as const) {
    for (const kind of Object.values(RunKind)) {
      for (const replaying of [false, true]) assert.deepEqual(await programVerdict(run({ kind, replaying }), judging(verdict).judges), { refused: null });
    }
  }
});

test("a refusal goes to a starting Run and to a continued one with the kernel's first code", async () => {
  for (const kind of [RunKind.Start, RunKind.PopulationStart]) assert.deepEqual(await programVerdict(run({ kind }), judging(refusal).judges), { refused: "flow.x" });
  // The Workflow of a continued Run throws it itself, whether the Run is open or a Query reads a closed one.
  for (const replaying of [false, true]) assert.deepEqual(await programVerdict(run({ kind: RunKind.Continue, replaying }), judging(refusal).judges), { refused: "flow.x" });
});

test("a first Run that is running keeps its instance when its program is refused, and a closed one answers for its refused start", async () => {
  for (const kind of [RunKind.Start, RunKind.PopulationStart]) {
    await assert.rejects(programVerdict(run({ kind, replaying: true }), judging(refusal, async () => true).judges), (error) =>
      error instanceof RefusedWhileRunning && /flow\.x/u.test(error.message));
    assert.deepEqual(await programVerdict(run({ kind, replaying: true }), judging(refusal, async () => false).judges), { refused: "flow.x" });
    await assert.rejects(programVerdict(run({ kind, replaying: true }), judging(refusal, async () => { throw new Error("no server"); }).judges), /no server/u);
  }
});

test("a program whose own check takes too long or too much memory runs, and the log names the instance each time", async () => {
  for (const unfinished of [new AdmissionTookTooLong(admissionLimits), new AdmissionOutOfMemory(admissionLimits, null)]) {
    const { judges, told } = judging({ unfinished });
    for (const replaying of [false, true]) assert.deepEqual(await programVerdict(run({ replaying }), judges), { refused: null });
    assert.deepEqual(told, [0, 1].map(() => ({ workflowId: "W", reason: unfinished.message })));
  }
});

test("a check that nobody got to or that broke fails the Workflow Task, which is repeated", async () => {
  for (const unfinished of [new AdmissionNotReached(), new AdmissionThreadFailed()]) {
    await assert.rejects(programVerdict(run(), judging({ unfinished }).judges), (error) => error === unfinished);
  }
});

test("a Run that carries no program is not checked: its Workflow says what is wrong with it", async () => {
  const judges: Judges = { ...judging("undecodable").judges, admit: () => assert.fail("asked for a program that is not there") };
  for (const args of [null, undefined, 7, "text", {}]) assert.deepEqual(await programVerdict({ ...run(), args }, judges), { refused: null });
});

test("a Worker that is told to stop waits for no verdict, neither one under way nor a new one", async () => {
  const stopping = new AbortController();
  const judges: Judges = { ...judging("undecodable").judges, admit: () => new Promise(() => undefined), stopping: stopping.signal };
  const waiting = programVerdict(run(), judges);
  stopping.abort();
  await assert.rejects(waiting, /the Worker stops/u);
  await assert.rejects(programVerdict(run(), judges), /the Worker stops/u);
});

test("the wait leaves time of the Workflow Task and holds the longest check there is", async () => {
  assert.equal(instanceTaskTimeout, "30s");
  assert.equal(verdictWaitMs(30_000), 20_000);
  assert.ok(verdictWaitMs(30_000) > admissionLimits.quickMs + admissionLimits.runMs);
  assert.deepEqual([verdictWaitMs(10_000), verdictWaitMs(1_000)], [5_000, 500]);
  let asked = 0;
  await programVerdict(run(), { ...judging("undecodable").judges, admit: async (_program, waitMs) => { asked = waitMs; return "undecodable"; } });
  assert.equal(asked, 20_000);
});
