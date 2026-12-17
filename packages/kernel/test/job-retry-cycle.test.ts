/**
 * A `camunda:failedJobRetryTimeCycle` read as CIB's `DefaultJobRetryCmd` reads it: a job's first failure takes the
 * cycle's retries, each failed run moves the job's due time by the interval its retries select, the last for every run
 * past the list, and the run that leaves none opens the incident. It holds for a Timer's job, whose deadline is its due
 * date, and for an effect's, whose next run the host starts no earlier than its due time; the profile's
 * `defaultRetryCycle` stands for an element that states none. The witnesses fail a Timer's firing through a Task none of
 * whose conditioned outgoing flows holds (CIB-INT-0012).
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { decodeProgram, runScenario, runStimuli, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import { activity, base, eventEnvelope, serviceWork, task, withOptions, wired } from "./admission-refusal-support.ts";

type Json = Record<string, unknown>;

const slice = JSON.parse(readFileSync(new URL("./fixtures/simple-boolean.program.json", import.meta.url), "utf8")) as Json;

const header = (id: string, sourceType: string): Json => ({ id, origin: { definition: null, sourceId: id }, sourceType, parent: null });
const end = (id: string, incoming: string): Json => ({
  event: { header: header(id, "endEvent"), payload: { role: { throw: { record: "none" } }, placement: "finish", incoming: [incoming], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: eventEnvelope() } },
});
const flow = (id: string, source: string, target: string, condition: Json | null = null): Json => ({ id, source, target, condition, immediate: true });

/** `Start → Timer → Check`: a Timer due after two seconds, with `retryCycles`, before a Task that cannot go on. */
function timerProgram(retryCycles: string[], defaultRetryCycle: string | null = null): Json {
  return {
    ...slice,
    options: { ...(slice.options as Json), branchSchedule: "declarationDepthFirst", continuationFailure: "incident", incidentProcessCancellation: true, defaultRetryCycle },
    elements: [
      { start: { header: header("Start", "startEvent"), payload: { subscription: null, outgoing: ["To_Timer"], initiator: null, form: { key: null, fields: [], ref: null }, envelope: eventEnvelope() } } },
      {
        event: {
          header: header("Timer", "intermediateCatchEvent"),
          payload: {
            role: { catch: { subscription: { trigger: { timer: { payload: { schedule: { duration: { value: { literal: { value: "PT2S" } } } }, exclusive: null } } }, outputs: [], alternatives: [], parallelMultiple: false, definitionRefs: [], dataOutputs: [] } } },
            placement: "intermediate", incoming: ["To_Timer"], outgoing: ["To_Check"], alternativeThrows: [], definitionRefs: [], envelope: eventEnvelope({ retryCycles }),
          },
        },
      },
      activity("Check", "none", { incoming: ["To_Check"], outgoing: ["To_Go", "To_Never"] }),
      end("End_Go", "To_Go"),
      end("End_Never", "To_Never"),
    ],
    flows: [
      flow("To_Timer", "Start", "Timer"), flow("To_Check", "Timer", "Check"),
      flow("To_Go", "Check", "End_Go", { simpleBoolean: { body: { isPresent: { name: "go" } } } }),
      flow("To_Never", "Check", "End_Never", { simpleBoolean: { body: { literal: { value: false } } } }),
    ],
  };
}

const timer = { processInstanceId: "I", elementId: "Timer", activation: 1 };
const fire = (commandId: string, logicalTimeMs: number): Json => ({ kind: "timerFire", commandId, occurrence: timer, logicalTimeMs, at: logicalTimeMs });

/** Each firing's outcome and the Timer's published deadline, or its incident's, after it. */
function firings(program: Json, stimuli: readonly Json[]): Array<[string, unknown, unknown]> {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const begin = { kind: "start", commandId: "start", instanceId: "I", variables: [] };
  const trace = (runScenario(program, { kind: "scenario", id: "job-retry-cycle", stimuli: [begin, ...stimuli] }) as { trace: Json[] }).trace;
  const rows: Array<[string, unknown, unknown]> = [];
  for (const [index, entry] of trace.entries()) {
    if (entry["kind"] !== "command" || entry["commandId"] === "start") continue;
    const state = trace[index + 1];
    const waits = (state?.["kind"] === "state" ? state["openWaits"] as Json[] : []).filter((wait) => (wait["id"] as Json)["elementId"] === "Timer");
    const detail = (waits[0]?.["detail"] ?? {}) as Json;
    const deadline = detail["kind"] === "incident" ? ["incident", (detail["timer"] as Json)["deadlineMs"]] : detail["deadlineMs"];
    rows.push([entry["commandId"] as string, entry["code"] === undefined ? entry["outcome"] : `${entry["outcome"] as string} ${entry["code"] as string}`, deadline]);
  }
  return rows;
}

test("a retry cycle's list gives a job one retry more than its intervals, each failure moving it by the interval its retries select", () => {
  assert.deepEqual(firings(timerProgram(["PT10S, PT20S"]), [fire("f1", 2000), fire("early", 2000), fire("f2", 12000), fire("f3", 32000)]), [
    ["f1", "committed", 12000],
    ["early", "rejected timer-not-due", 12000],
    ["f2", "committed", 32000],
    // The run past the list waits the last interval again, and its incident keeps the due time the run set.
    ["f3", "committed", ["incident", 52000]],
  ]);
});

test("a repeating retry cycle gives a job its repetitions as retries and its period as every interval", () => {
  assert.deepEqual(firings(timerProgram(["R2/PT5S"]), [fire("f1", 2000), fire("f2", 7000)]), [
    ["f1", "committed", 7000],
    ["f2", "committed", ["incident", 12000]],
  ]);
});

test("an element without a retry cycle reads the profile's default, and without either a job keeps its due time for three runs", () => {
  assert.deepEqual(firings(timerProgram([], "PT1S"), [fire("f1", 2000), fire("f2", 3000)]), [
    ["f1", "committed", 3000],
    ["f2", "committed", ["incident", 4000]],
  ]);
  assert.deepEqual(firings(timerProgram([""], "PT1S"), [fire("f1", 2000)]), [["f1", "committed", 3000]]);
  assert.deepEqual(firings(timerProgram([]), [fire("f1", 2000), fire("f2", 2000), fire("f3", 2000)]), [
    ["f1", "committed", 2000], ["f2", "committed", 2000], ["f3", "committed", ["incident", 2000]],
  ]);
});

test("a failed run leaves its code and time on its Timer, which a later failure replaces and a retry of its incident keeps", () => {
  const decoded = decodeProgram(timerProgram(["PT10S"]));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const retry = { kind: "command", commandId: "retry", occurrence: timer, action: { kind: "retryIncident", generation: 1 } };
  const run = runStimuli(decoded.value, [{ kind: "start", commandId: "start", instanceId: "I", variables: [] }, fire("f1", 2000), fire("f2", 12000), retry]) as Json;
  assert.deepEqual((run["hostViews"] as Json[]).map((view) => (view["openWaits"] as Json[])[0]?.["lastFailure"]), [
    undefined, { code: "activity-no-outgoing-flow", atMs: 2000 }, { code: "activity-no-outgoing-flow", atMs: 12000 }, { code: "activity-no-outgoing-flow", atMs: 12000 },
  ]);
});

/** `T`, a Service Task whose effect's job has `retryCycles`, under the incident reading of a technical failure. */
/** `Start → T → End` with `T` an effect host carrying `retryCycles`, marked `asyncBefore` unless `asynchronous` is false. */
function effectProgram(retryCycles: string[], asynchronous = true): Program {
  const decoded = decodeProgram(wired(withOptions(task(activity("T", serviceWork(), { retryCycles, asyncBefore: asynchronous }))(base()), {
    technicalFailure: "incident", incidentProcessCancellation: true, branchSchedule: "declarationDepthFirst",
  })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

const occurrence = { processInstanceId: "I", elementId: "T", activation: 1 };

/** The retries and due time of `T`'s effect after each failure delivered at the given logical time. */
function effectRuns(program: Program, failuresAt: readonly number[]): unknown[] {
  let state: State | null = null;
  const rows: unknown[] = [];
  for (const raw of [{ kind: "start", instanceId: "I", variables: [] }, ...failuresAt.map((at) =>
    ({ kind: "effectResult", occurrence, outcome: { kind: "technicalFailure" }, at }))]) {
    const stimulus = stimulusFromJson({ commandId: "c", ...raw });
    assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
    const outcome = step(program, state, stimulus.value[1]);
    assert.ok(outcome.ok, JSON.stringify(outcome));
    state = outcome.value;
    const [item] = valuesOf(state.openItems).filter((entry) => entry.element === "T");
    if (raw.kind === "start") continue;
    rows.push(item!.kind.tag === "effect" ? [item!.kind.detail.retries, item!.kind.detail.dueMs] : "incident");
  }
  return rows;
}

test("an effect's job under a retry cycle takes its retries and publishes its next run's due time to the host", () => {
  assert.deepEqual(effectRuns(effectProgram(["PT1M"]), [1000, 61000]), [[1, 61000], "incident"]);
  assert.deepEqual(effectRuns(effectProgram([]), [1000, 2000]), [[2, null], [1, null]]);
});

test("a retry cycle on an effect host without an asynchronous mark is ignored, and the standard strategy applies", () => {
  // CIB's parse listener sets a cycle only on an asynchronous activity (`DefaultFailedJobParseListener.java:161-179`),
  // so not even the engine's default cycle reaches a synchronous one.
  assert.deepEqual(effectRuns(effectProgram(["PT1M"], false), [1000, 2000, 3000]), [[2, null], [1, null], "incident"]);
});

test("an effect's result before its moved run is due is refused as a job's early firing is, and accepted once it is due", () => {
  // CIB's job executor acquires the effect's job only once due (`DefaultJobRetryCmd` sets its due date), so no result
  // can exist earlier; the oracle is `jobDue`'s refusal of a Timer or job firing before its due time.
  const program = effectProgram(["PT1M"]);
  const answer = (at: number): unknown => {
    let state: State | null = null;
    for (const raw of [
      { kind: "start", instanceId: "I", variables: [] },
      { kind: "effectResult", occurrence, outcome: { kind: "technicalFailure" }, at: 1000 },
      { kind: "effectResult", occurrence, outcome: { kind: "success", outputs: [] }, at },
    ]) {
      const stimulus = stimulusFromJson({ commandId: "c", ...raw });
      assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
      const outcome = step(program, state, stimulus.value[1]);
      if (!outcome.ok) return outcome.failure;
      state = outcome.value;
    }
    return "committed";
  };
  assert.deepEqual(answer(60999), { tag: "rejected", code: "job-not-due" });
  assert.equal(answer(61000), "committed");
});

test("without a retry cycle a job's runs are the profile's default job retries, CIB's three", () => {
  const once = (program: Json): Json => ({ ...program, options: { ...(program.options as Json), defaultJobRetries: 1 } });
  assert.deepEqual(firings(once(timerProgram([])), [fire("f1", 2000)]), [["f1", "committed", ["incident", 2000]]]);
  const effect = (options: Json): Program => {
    const decoded = decodeProgram(wired(withOptions(task(activity("T", serviceWork()))(base()), {
      technicalFailure: "incident", incidentProcessCancellation: true, branchSchedule: "declarationDepthFirst", ...options,
    })));
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    return decoded.value;
  };
  assert.deepEqual(effectRuns(effect({ defaultJobRetries: 2 }), [0, 0]), [[1, null], "incident"]);
  assert.deepEqual(effectRuns(effect({}), [0, 0, 0]), [[2, null], [1, null], "incident"]);
});
