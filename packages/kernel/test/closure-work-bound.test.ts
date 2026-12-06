/**
 * The closure bounds bound a closure's cost as well as its length. `Step.closureWorkBound` caps the identities a closure
 * issues (KD8), which, unlike the size of the state each micro-step sees, are the same in every schedule; it no longer caps
 * a closure that grows its state by a few entries a micro-step, which runs until `Step.closureBound`. So each micro-step and
 * the commit must cost no more than a logarithm of the state's size (DC21): a growing closure four times as long must take
 * well under sixteen times as long, timed in one process, since elapsed time is the oracle and a ratio is what survives a
 * slower or busier machine. Before DC21, 100000 micro-steps of the self-feeding split below took 77 s (measured
 * 2026-11-10); before the commit read each occurrence by its activation once, 12000 passes of the growing loop took 34 s
 * against 2.6 s for 3000 in the TypeScript kernel and 166 s in `kernelRun` (measured 2026-12-06).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { runScenario } from "./lean-paired.ts";

import {
  activity, base, envelope, flow, gateway, juel, mapping, scope, start, userWork, withOptions,
} from "./admission-refusal-support.ts";

type Json = Record<string, any>;

const begin = (outgoing: string): Json => {
  const element = start("Start");
  (element.start as Json).payload.outgoing = [outgoing];
  return element;
};

const startOutcome = (program: Json): Json => {
  const result = runScenario(program, { stimuli: [{ kind: "start", commandId: "s", instanceId: "I", variables: [] }] }) as Json;
  return result.trace.find((entry: Json) => entry.kind === "command");
};

const refused = { kind: "command", commandId: "s", outcome: "unsupported", code: "closure-bound" };

/** `Loop` (manual) leaves through `Back` to itself and through `To_Wait` to `wait`, so every pass leaves one more wait. */
function selfFeeding(wait: Json[], waitFlowTarget: string): Json {
  return {
    ...base(),
    elements: [
      begin("To_Loop"),
      activity("Loop", "manual", envelope({ incoming: ["To_Loop", "Back"], outgoing: ["Back", "To_Wait"] })),
      ...wait,
    ],
    flows: [flow("To_Loop", "Start", "Loop"), flow("Back", "Loop", "Loop"), flow("To_Wait", "Loop", waitFlowTarget)],
  };
}

test("a closure that leaves a waiting User Task at every pass answers closure-bound", () => {
  assert.deepEqual(startOutcome(selfFeeding([activity("Wait", userWork(), { incoming: ["To_Wait"], outgoing: [] })], "Wait")), refused);
});

test("a closure that leaves a waiting Sub-Process at every pass answers closure-bound", () => {
  const inner = start("SubStart", null, [], "Sub");
  (inner.start as Json).payload.outgoing = ["To_SubWait"];
  const program = selfFeeding([
    scope("Sub", "embedded", { children: ["SubStart", "SubWait"] }, { incoming: ["To_Wait"], outgoing: [] }),
    inner,
    activity("SubWait", userWork(), { incoming: ["To_SubWait"], outgoing: [] }, "Sub"),
  ], "Sub");
  assert.deepEqual(startOutcome({ ...program, flows: [...program.flows, flow("To_SubWait", "SubStart", "SubWait")] }), refused);
});

const n = { identifier: { name: "n" } };

/**
 * The retained `automatic-loop` cycle (`LoopStart → Count → More`, `Count` raising `n` by one, `More` looping while
 * `n < limit`), whose loop flow passes the manual `Again`, which also opens the User Task `Pending` (a plain Task reading
 * its own scope, CIB-EXT-0031): a finite closure of about five micro-steps a pass whose state grows by two entries a pass.
 */
function growingLoop(): Json {
  return withOptions({
    ...base(),
    elements: [
      begin("Flow_Started"),
      gateway("LoopStart", { exclusive: { candidates: ["Flow_LoopStarted"], default: null } },
        { incoming: ["Flow_Started", "Flow_Again"], outgoing: ["Flow_LoopStarted"] }),
      activity("Count", "none", envelope({ incoming: ["Flow_LoopStarted"], outgoing: ["Flow_Counted"],
        outputs: [mapping("n", juel(n, { integer: { digits: "1" } }, { binary: { payload: { op: "add", left: 0, right: 1 } } }))] })),
      gateway("More", { exclusive: { candidates: ["Flow_More"], default: "Flow_Done" } },
        { incoming: ["Flow_Counted"], outgoing: ["Flow_More", "Flow_Done"] }),
      activity("Again", "manual", envelope({ incoming: ["Flow_More"], outgoing: ["Flow_Again", "Flow_Pend"] })),
      activity("Pending", userWork(), { incoming: ["Flow_Pend"], outgoing: [] }),
      activity("Report", userWork(), { incoming: ["Flow_Done"], outgoing: [] }),
    ],
    flows: [
      flow("Flow_Started", "Start", "LoopStart"), flow("Flow_LoopStarted", "LoopStart", "Count"),
      flow("Flow_Counted", "Count", "More"),
      flow("Flow_More", "More", "Again", juel(n, { identifier: { name: "limit" } }, { binary: { payload: { op: "lt", left: 0, right: 1 } } })),
      flow("Flow_Done", "More", "Report"), flow("Flow_Again", "Again", "LoopStart"), flow("Flow_Pend", "Again", "Pending"),
    ],
  }, { evaluator: "juel", outputContext: "activityScope" });
}

/** The start's outcome of `growingLoop` run to `limit`, and how long the synchronous run took, in milliseconds. */
const timedLoop = (limit: number): readonly [Json, number] => {
  const integer = (value: number): Json => ({ kind: "integer", value });
  const began = performance.now();
  const result = runScenario(growingLoop(), { stimuli: [{ kind: "start", commandId: "s", instanceId: "I",
    variables: [{ name: "limit", value: integer(limit) }, { name: "n", value: integer(0) }] }] }) as Json;
  return [result.trace.find((entry: Json) => entry.kind === "command"), performance.now() - began];
};

// 12000 passes are about 60000 micro-steps, inside both bounds. A cost linear in the state's size per micro-step or per
// activation at commit made the longer run 13 times the shorter, a logarithmic one makes it 3.7 (measured 2026-12-06).
test("a closure that grows its state commits in time near-linear in its length", () => {
  const [short, shortMs] = timedLoop(3000);
  const [long, longMs] = timedLoop(12000);
  assert.equal(short.outcome, "committed", JSON.stringify(short));
  assert.equal(long.outcome, "committed", JSON.stringify(long));
  assert.ok(longMs < 8 * shortMs, `12000 passes took ${Math.round(longMs)} ms against ${Math.round(shortMs)} ms for 3000`);
});
