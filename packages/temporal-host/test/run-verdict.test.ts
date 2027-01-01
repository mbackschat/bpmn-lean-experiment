/**
 * What the Worker does with each answer about a Run's program (docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md, "Verdict
 * before the Workflow"): a refusal ends a start and never a running instance, a check that did not finish for the program's own
 * sake lets an instance that was judged before go on, and one that failed for the engine's sake fails the Workflow Task, which Temporal repeats.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Client } from "@temporalio/client";

import type { AdmissionVerdict } from "../src/admission-service.ts";
import type { Judges, RunEnd, RunToBuild } from "../src/run-verdict.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { AdmissionNotReached, AdmissionOutOfMemory, AdmissionProcessFailed, AdmissionRepeated, AdmissionTookTooLong, admissionLimits } =
  await load("admission-service") as typeof import("../src/admission-service.ts");
const { runEnd } = await load("closed-chain") as typeof import("../src/closed-chain.ts");
const { RunKind } = await load("host-contract") as typeof import("../src/host-contract.ts");
const { UnfitRelease, judgedDeployment, programVerdict, verdictWaitMs } = await load("run-verdict") as typeof import("../src/run-verdict.ts");
const { instanceTaskTimeout } = await load("capacity") as typeof import("../src/capacity.ts");

const program = { some: "program" };
const run = ({ kind = RunKind.Start, population = null, ...over }: Partial<RunToBuild> & { readonly kind?: string; readonly population?: object | null } = {}): RunToBuild =>
  ({ workflowId: "W", args: { kind, program, population }, replaying: false, taskTimeoutMs: 30_000, ...over });
const refusal: AdmissionVerdict = { skipped: [], refusals: [{ code: "flow.x", element: "E", related: [], property: null }, { code: "flow.y", element: "F", related: [], property: null }] };
const inPopulation = { population: { population: "P", deploymentId: 1 } };

/** Judges that answer `verdict`, and `end` where they may be asked how the Run ended, with what the log was told. */
function judging(verdict: AdmissionVerdict, end: RunEnd | "open" | "unknown" | (() => never) = () => assert.fail("nobody asks how the Run ended")) {
  const told: Readonly<Record<string, unknown>>[] = [];
  const judges: Judges = { admit: async () => verdict, end: async () => typeof end === "function" ? end() : end,
    warn: (_message, about) => { told.push(about); }, stopping: new AbortController().signal };
  return { judges, told };
}

test("a Run whose program is admitted goes on, whatever Run it is, and nobody asks the server", async () => {
  for (const kind of Object.values(RunKind)) {
    for (const replaying of [false, true]) assert.deepEqual(await programVerdict(run({ kind, replaying }), judging({ refusals: [], skipped: [] }).judges), { refused: null });
  }
});

test("a refusal goes to a starting Run and to a continued one with the kernel's first code, and both tell by themselves of a program nobody can read", async () => {
  for (const kind of [RunKind.Start, RunKind.PopulationStart]) {
    assert.deepEqual(await programVerdict(run({ kind }), judging(refusal).judges), { refused: "flow.x" });
    assert.deepEqual(await programVerdict(run({ kind }), judging("undecodable").judges), { refused: null });
  }
  // The Workflow of a continued Run throws, whether the Run is open or a Query reads a closed one.
  for (const replaying of [false, true]) {
    assert.deepEqual(await programVerdict(run({ kind: RunKind.Continue, replaying }), judging(refusal).judges), { refused: "flow.x" });
    assert.deepEqual(await programVerdict(run({ kind: RunKind.Continue, replaying }), judging("undecodable").judges), { refused: null });
  }
});

test("a first Run that goes on keeps its instance when this release refuses its program or cannot read it", async () => {
  for (const kind of [RunKind.Start, RunKind.PopulationStart]) {
    for (const [verdict, said] of [[refusal, /flow\.x/u], ["undecodable", /cannot be read/u]] as const) {
      await assert.rejects(programVerdict(run({ kind, replaying: true }), judging(verdict, "open").judges), (error) => error instanceof UnfitRelease && said.test(error.message));
      await assert.rejects(programVerdict(run({ kind, replaying: true }), judging(verdict, () => { throw new Error("no server"); }).judges), /no server/u);
    }
  }
});

test("a first Run that closed answers as it ended: refused with its own code, and otherwise as the instance it was, or not at all once nobody can read its program", async () => {
  const tooLong: AdmissionVerdict = { unfinished: new AdmissionTookTooLong(admissionLimits) };
  for (const verdict of [refusal, "undecodable", tooLong] as const) {
    assert.deepEqual(await programVerdict(run({ replaying: true }), judging(verdict, { refused: "as.recorded" }).judges), { refused: "as.recorded" });
  }
  assert.deepEqual(await programVerdict(run({ replaying: true }), judging(refusal, { refused: null }).judges), { refused: null });
  await assert.rejects(programVerdict(run({ replaying: true }), judging("undecodable", { refused: null }).judges), UnfitRelease);
});

test("a replay Worker, which has no server to ask, hands the refusal over", async () => {
  assert.deepEqual(await programVerdict(run({ replaying: true }), judging(refusal, "unknown").judges), { refused: "flow.x" });
  assert.deepEqual(await programVerdict(run({ replaying: true }), judging("undecodable", "unknown").judges), { refused: null });
});

test("a program whose own check takes too long or too much memory goes on where somebody judged it before, and the log names the instance each time", async () => {
  for (const unfinished of [new AdmissionTookTooLong(admissionLimits), new AdmissionOutOfMemory(admissionLimits, null)]) {
    const { judges, told } = judging({ unfinished }, "open");
    const before = [run({ replaying: true }), run({ kind: RunKind.Continue }), run(inPopulation), run({ kind: RunKind.PopulationStart, ...inPopulation })];
    for (const known of before) assert.deepEqual(await programVerdict(known, judges), { refused: null });
    assert.deepEqual(told, before.map(() => ({ workflowId: "W", reason: unfinished.message })));
    assert.deepEqual(await programVerdict(run(), judging({ unfinished }).judges), { refused: "host.admission.noVerdict" }, "a start that no registration vouches for");
  }
});

test("a check that nobody got to or that broke fails the Workflow Task, which is repeated", async () => {
  for (const unfinished of [new AdmissionNotReached(), new AdmissionProcessFailed()]) {
    await assert.rejects(programVerdict(run(), judging({ unfinished }).judges), (error) => error === unfinished);
  }
});

test("a check that V8 broke off once and that answered at its repeat is a line of the Worker's log, and every other report is none", async () => {
  const told: [string, unknown][] = [];
  const warn: Judges["warn"] = (message, about) => { told.push([message, about]); };
  const admit: Judges["admit"] = async (_program, _waitMs, report) => {
    report(new AdmissionNotReached());
    report(new AdmissionRepeated(new Error("a helper process ended by SIGTRAP")));
    return { refusals: [], skipped: [] };
  };
  assert.deepEqual(await programVerdict(run(), { ...judging("undecodable").judges, admit, warn }), { refused: null });
  assert.deepEqual(await judgedDeployment(program, admit, warn), { refused: null });
  const message = "V8 ended the process of an admission by a failed check of its own, and the repeat answered";
  assert.deepEqual(told, [[message, { workflowId: "W", reason: "a helper process ended by SIGTRAP" }], [message, { reason: "a helper process ended by SIGTRAP" }]]);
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

test("a program to be registered is refused with its first code, or since its check did not finish, and a check nobody got to is asked again", async () => {
  const asked = (verdict: AdmissionVerdict) => judgedDeployment(program, async () => verdict, assert.fail);
  assert.deepEqual(await asked({ refusals: [], skipped: [] }), { refused: null });
  assert.deepEqual(await asked(refusal), { refused: "flow.x" });
  for (const unfinished of [new AdmissionTookTooLong(admissionLimits), new AdmissionOutOfMemory(admissionLimits, null)]) {
    assert.deepEqual(await asked({ unfinished }), { refused: "host.admission.noVerdict" });
  }
  const notReached = new AdmissionNotReached();
  await assert.rejects(asked({ unfinished: notReached }), (error) => error === notReached);
});

test("the server's records tell how a Run ended: open while it may go on, a paused one too, and refused by its result alone", async () => {
  const ended = (name: string, code: number, result: unknown = null) => runEnd({ workflow: { getHandle: (_id: string, runId: string) => {
    assert.equal(runId, "r");
    return { describe: async () => ({ status: { name, code } }), result: async () => result };
  } } } as unknown as Client, "W", "r");
  // `temporal.api.enums.v1.WorkflowExecutionStatus`, by the SDK's names; the last is one it does not know.
  for (const [name, code] of [["RUNNING", 1], ["PAUSED", 8], ["UNKNOWN", 99]] as const) assert.equal(await ended(name, code), "open", name);
  for (const [name, code] of [["FAILED", 3], ["CANCELLED", 4], ["TERMINATED", 5], ["CONTINUED_AS_NEW", 6], ["TIMED_OUT", 7]] as const) {
    assert.deepEqual(await ended(name, code), { refused: null }, name);
  }
  const completed = (result: unknown) => ended("COMPLETED", 2, result);
  assert.deepEqual(await completed({ kind: "refused", code: "flow.x", populationStart: null }), { refused: "flow.x" });
  assert.deepEqual(await completed({ kind: "ended", status: "completed", revision: 3 }), { refused: null });
});
