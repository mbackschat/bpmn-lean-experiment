/**
 * The closure bound bounds a closure's cost, not only its length. A micro-step scans the state's lists, and a closure
 * can grow them at every micro-step, so a bound on micro-steps alone let a growing closure run for minutes before it
 * answered `closure-bound` (measured 2026-11-10: 77 s for the self-feeding split below, more than 120 s for its Sub-Process
 * variant). `Step.closureWorkBound` caps the state entries a closure's micro-steps run over together, and the idle
 * scope search computes the busy scope occurrences once per micro-step. Elapsed time is the oracle for the unbounded
 * closures, measured around the synchronous run because a `node:test` timeout cannot interrupt one: with both in place
 * each answers in well under a second, without them in 56 s and 84 s (measured 2026-11-10).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson, runScenario } from "./lean-paired.ts";

import {
  activity, base, boundary, end, envelope, flow, gateway, juel, mapping, replace, scope, signal, signalThrow, start, terminateThrow, throwing, userWork,
  withEventEnvelope, withOptions, wired,
} from "./admission-refusal-support.ts";

type Json = Record<string, any>;

const begin = (outgoing: string): Json => {
  const element = start("Start");
  (element.start as Json).payload.outgoing = [outgoing];
  return element;
};

/** The End Event `id` in `parent`, entered by `incoming`: every level with a start Event holds one (`start.withoutEnd`). */
const finish = (id: string, incoming: string, parent: string | null = null): Json => {
  const element = end(id, "none", parent);
  (element.event as Json).payload.incoming = [incoming];
  return element;
};

const startOutcome = (program: Json): Json => {
  const result = runScenario(program, { stimuli: [{ kind: "start", commandId: "s", instanceId: "I", variables: [] }] }) as Json;
  return result.trace.find((entry: Json) => entry.kind === "command");
};

const refused = { kind: "command", commandId: "s", outcome: "unsupported", code: "closure-bound" };

/** The start's outcome and how long the synchronous run took, in milliseconds. */
const timed = (program: Json): readonly [Json, number] => {
  const began = performance.now();
  const outcome = startOutcome(program);
  return [outcome, performance.now() - began];
};

const promptly = 10_000;

/**
 * `Loop` (manual) leaves through `Back` to itself and through `To_Wait` to `wait`, so every pass leaves one more wait,
 * which leaves through `To_Done` to the End `Done`.
 */
function selfFeeding(wait: Json[], waitFlowTarget: string): Json {
  return {
    ...base(),
    elements: [
      begin("To_Loop"),
      activity("Loop", "manual", envelope({ incoming: ["To_Loop", "Back"], outgoing: ["Back", "To_Wait"] })),
      ...wait,
      finish("Done", "To_Done"),
    ],
    flows: [flow("To_Loop", "Start", "Loop"), flow("Back", "Loop", "Loop"), flow("To_Wait", "Loop", waitFlowTarget),
      flow("To_Done", waitFlowTarget, "Done")],
  };
}

test("a closure that leaves a waiting User Task at every pass answers closure-bound promptly", () => {
  const [outcome, elapsed] = timed(selfFeeding([activity("Wait", userWork(), { incoming: ["To_Wait"], outgoing: ["To_Done"] })], "Wait"));
  assert.deepEqual(outcome, refused);
  assert.ok(elapsed < promptly, `answered after ${Math.round(elapsed)} ms`);
});

test("a closure that leaves a waiting Sub-Process at every pass answers closure-bound promptly", () => {
  const inner = start("SubStart", null, [], "Sub");
  (inner.start as Json).payload.outgoing = ["To_SubWait"];
  const program = selfFeeding([
    scope("Sub", "embedded", { children: ["SubStart", "SubWait", "SubEnd"] }, { incoming: ["To_Wait"], outgoing: ["To_Done"] }),
    inner,
    activity("SubWait", userWork(), { incoming: ["To_SubWait"], outgoing: ["To_SubEnd"] }, "Sub"),
    finish("SubEnd", "To_SubEnd", "Sub"),
  ], "Sub");
  const [outcome, elapsed] = timed({ ...program, flows: [...program.flows, flow("To_SubWait", "SubStart", "SubWait"), flow("To_SubEnd", "SubWait", "SubEnd")] });
  assert.deepEqual(outcome, refused);
  assert.ok(elapsed < promptly, `answered after ${Math.round(elapsed)} ms`);
});

/**
 * `Thrower` throws the Signal the non-interrupting boundary `Heard` of `Listener` hears, whose way on leads to `Thrower` again.
 * Every throw asked every transition of the closure for a transaction boundary, although this program can cross none
 * (`crossable`): 214 s until the program itself answers (measured 2026-12-24).
 */
test("a closure whose Signal throw starts itself answers closure-bound promptly under orderInvariant", () => {
  const program = wired(withOptions({
    ...base(),
    elements: [start("S"), gateway("Split", "parallel"), activity("Listener", userWork(), { boundaries: [boundary("Heard", signal(), { interrupting: false })] }),
      activity("Trigger", userWork()), throwing("Thrower", signalThrow), end("E")],
    flows: [["S", "Split"], ["Split", "Listener"], ["Split", "Trigger"], ["Listener", "E"], ["Heard", "Thrower"], ["Trigger", "Thrower"], ["Thrower", "E"]]
      .map(([source, target]) => flow(`${source!}_${target!}`, source!, target!)),
  }, { branchSchedule: "orderInvariant" }));
  const began = performance.now();
  const result = runScenario(program, { stimuli: [{ kind: "start", commandId: "s", instanceId: "I", variables: [] },
    { kind: "command", commandId: "c", occurrence: { processInstanceId: "I", elementId: "Trigger", activation: 1 }, action: { kind: "completeUserTask", values: [] } }] }) as Json;
  const elapsed = performance.now() - began;
  assert.deepEqual(result.trace.find((entry: Json) => entry.commandId === "c"), { ...refused, commandId: "c" });
  assert.ok(elapsed < promptly, `answered after ${Math.round(elapsed)} ms`);
});

const n = { identifier: { name: "n" } };

/**
 * The retained `automatic-loop` cycle (`LoopStart → Count → More`, `Count` raising `n` by one, `More` looping while
 * `n < limit`), whose loop flow passes the manual `Again`, which also opens the User Task `Pending` (a plain Task reading its own scope, CIB-EXT-0031): a finite closure
 * of about five micro-steps a pass whose state grows by two entries a pass, so its work grows with the square of
 * `limit` while its length stays far inside `closureBound`. `Report` leads to the End `End`.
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
      activity("Report", userWork(), { incoming: ["Flow_Done"], outgoing: ["Flow_Reported"] }),
      finish("End", "Flow_Reported"),
    ],
    flows: [
      flow("Flow_Started", "Start", "LoopStart"), flow("Flow_LoopStarted", "LoopStart", "Count"),
      flow("Flow_Counted", "Count", "More"),
      flow("Flow_More", "More", "Again", juel(n, { identifier: { name: "limit" } }, { binary: { payload: { op: "lt", left: 0, right: 1 } } })),
      flow("Flow_Done", "More", "Report"), flow("Flow_Again", "Again", "LoopStart"), flow("Flow_Pend", "Again", "Pending"),
      flow("Flow_Reported", "Report", "End"),
    ],
  }, { evaluator: "juel", outputContext: "activityScope" });
}

const loopOutcome = (limit: number, program: Json = growingLoop()): Json => {
  const integer = (value: number): Json => ({ kind: "integer", value });
  const result = runScenario(program, { stimuli: [{ kind: "start", commandId: "s", instanceId: "I",
    variables: [{ name: "limit", value: integer(limit) }, { name: "n", value: integer(0) }] }] }) as Json;
  return result.trace.find((entry: Json) => entry.kind === "command");
};

test("a finite closure inside closureBound micro-steps but beyond closureWorkBound is refused", () => {
  assert.deepEqual(loopOutcome(3000), refused, "about 15000 micro-steps over about 4.5e7 state entries");
});

test("the same closure that opens 500 waits commits", () => {
  const outcome = loopOutcome(500);
  assert.equal(outcome.outcome, "committed", JSON.stringify(outcome));
});

/** `growingLoop` under its program's own closure budget (O-T65): its `Bounds` with `over` in place. */
const budgeted = (over: Json): Json => {
  const program = growingLoop();
  return withOptions(program, { bounds: { ...program.options.bounds, ...over } });
};

test("the closure budget is the program's: lowered step or work bounds refuse the closure the defaults commit", () => {
  assert.deepEqual(loopOutcome(500, budgeted({ closureSteps: 100 })), refused, "about 2500 micro-steps past 100");
  assert.deepEqual(loopOutcome(500, budgeted({ closureWork: 1000 })), refused, "far more than 1000 state entries");
  assert.equal(loopOutcome(500, budgeted({})).outcome, "committed");
});

/** The start of `program` under its bounds with `over` in place: the committed journal's length, or the failure. */
function started(program: Json, over: Json = {}): Readonly<{ journal: number } | { failure: unknown }> {
  const json = structuredClone(wired(program));
  Object.assign((json as { options: { bounds: Json } }).options.bounds, over);
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, JSON.stringify(decoded));
  const input = stimulusFromJson({ commandId: "s", kind: "start", instanceId: "I", variables: [] });
  assert.ok(input.ok, JSON.stringify(input));
  const outcome = step(decoded.value, null, input.value[1]);
  return outcome.ok ? { journal: outcome.value.journal.length } : { failure: outcome.failure };
}

const boundRefusal = { failure: { tag: "unsupported", code: "closure-bound" } };

test("a closure with no unit to run commits whatever its step and work bounds", () => {
  // The start's own micro-step leaves only the start Event's job waiting, so nothing is left for the closure to run.
  const waiting = replace(base(), "S", withEventEnvelope(start("S"), { asyncBefore: true }));
  assert.deepEqual(started(waiting, { closureSteps: 0 }), { journal: 1 });
  assert.deepEqual(started(waiting, { closureWork: 0 }), { journal: 1 });
});

/**
 * The closure bound counts the units a closure runs after the input's own micro-step, each one journal transition, so a
 * closure of `units` commits at exactly `units` steps and is refused at one fewer, however it ends: at rest with its
 * root busy, by the instance's completion unit, or with a unit that ends the instance.
 */
for (const [shape, program] of [
  ["at rest", replace(base(), "T", activity("T", userWork()))],
  ["by the instance's completion unit", base()],
  ["by a Terminate End", replace(base(), "E", end("E", terminateThrow))],
] as const) {
  test(`a closure that ends ${shape} meets the step bound at exactly its units`, () => {
    const settled = started(program);
    assert.ok("journal" in settled, JSON.stringify(settled));
    const units = settled.journal - 1;
    assert.ok(units > 0);
    assert.deepEqual(started(program, { closureSteps: units }), settled);
    assert.deepEqual(started(program, { closureSteps: units - 1 }), boundRefusal);
  });
}
