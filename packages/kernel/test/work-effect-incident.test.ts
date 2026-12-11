/**
 * Repeated technical failures of one effect occurrence under `TechnicalFailure.incident` (CIB-EXT-0013): each failure is
 * one run of the effect's job, which lowers its retries from CIB's three; the run that leaves none opens a new incident
 * generation on the same occurrence, a retry reopens the effect with its failure count and one run left, and a command
 * naming an earlier generation is stale. The oracle is the retained CIB answer of
 * `automation-incident-composition/fulfilment-repeated-incident`, where the second failure after a retry opens
 * generation 2 and the effect republishes with `failures` 1 and then 2.
 *
 * `Start → T → End`, `T` a Service Task.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, runScenario, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import { activity, base, serviceWork, task, withOptions, wired } from "./admission-refusal-support.ts";

function incidentProgram(incidentProcessCancellation: boolean): Program {
  const decoded = decodeProgram(wired(withOptions(task(activity("T", serviceWork()))(base()), {
    technicalFailure: "incident", incidentProcessCancellation,
  })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

const program = incidentProgram(true);

const occurrence = { processInstanceId: "I", elementId: "T", activation: 1 };
const fail = { kind: "effectResult", occurrence, outcome: { kind: "technicalFailure" } };
/** The three runs of a fresh effect's job, the last of which opens its incident. */
const exhausted = [fail, fail, fail];
const retry = (generation: number) => ({ kind: "command", occurrence, action: { kind: "retryIncident", generation } });

function apply(state: State | null, raw: Record<string, unknown>, on: Program = program): Outcome {
  const stimulus = stimulusFromJson({ commandId: "c", ...raw });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  return step(on, state, stimulus.value[1]);
}

function run(...stimuli: Record<string, unknown>[]): State {
  return runOn(program, ...stimuli);
}

function runOn(on: Program, ...stimuli: Record<string, unknown>[]): State {
  let state: State | null = null;
  for (const raw of stimuli) {
    const outcome = apply(state, raw, on);
    assert.ok(outcome.ok, JSON.stringify(outcome));
    state = outcome.value;
  }
  return state!;
}

/** The open item of `T`: an incident's generation and failure count, or an effect's failure count. */
function itemOfT(state: State): Readonly<{ incident: number | null; failures: number | null }> {
  const [item] = valuesOf(state.openItems).filter((entry) => entry.element === "T");
  assert.ok(item !== undefined, "T has no open item");
  const { tag, detail } = item.kind as unknown as { tag: string; detail: Record<string, unknown> };
  const effect = (tag === "incident" ? (detail["subject"] as { detail: unknown }).detail : detail) as { failures: number };
  return { incident: tag === "incident" ? detail["generation"] as number : null, failures: effect.failures };
}

const start = { kind: "start", instanceId: "I", variables: [] };

/** The retries left on `T`'s effect, `null` before its first failure. */
const retriesOfT = (state: State): unknown => {
  const [item] = valuesOf(state.openItems).filter((entry) => entry.element === "T");
  return item!.kind.tag === "effect" ? item!.kind.detail.retries : "incident";
};

test("a technical failure is one run of the effect's job, whose third failure opens the incident", () => {
  assert.deepEqual([[start], [start, fail], [start, fail, fail], [start, ...exhausted]].map((stimuli) => retriesOfT(run(...stimuli))),
    [null, 2, 1, "incident"]);
  assert.deepEqual(itemOfT(run(start, fail, fail)), { incident: null, failures: 0 });
  assert.equal(retriesOfT(run(start, ...exhausted, retry(1))), 1);
});

test("a failure after a retry opens the next incident generation on the same occurrence", () => {
  assert.deepEqual(itemOfT(run(start, ...exhausted)), { incident: 1, failures: 1 });
  assert.deepEqual(itemOfT(run(start, ...exhausted, retry(1))), { incident: null, failures: 1 });
  assert.deepEqual(itemOfT(run(start, ...exhausted, retry(1), fail)), { incident: 2, failures: 2 });
  assert.deepEqual(itemOfT(run(start, ...exhausted, retry(1), fail, retry(2))), { incident: null, failures: 2 });
});

test("a retry naming an earlier incident generation is stale", () => {
  const outcome = apply(run(start, ...exhausted, retry(1), fail), retry(1));
  assert.deepEqual(outcome, { ok: false, failure: { tag: "rejected", code: "incident-generation-stale" } });
});

test("cancelling an incident's process is rejected under a profile that does not select the cancellation", () => {
  const uncancellable = incidentProgram(false);
  const cancel = { kind: "command", occurrence, action: { kind: "cancelIncidentProcess", generation: 1 } };
  const outcome = apply(runOn(uncancellable, start, ...exhausted), cancel, uncancellable);
  assert.deepEqual(outcome, { ok: false, failure: { tag: "rejected", code: "incident-process-cancellation-unavailable" } });
});

test("a retry setting more than one retry or a due date is rejected, as the kernel holds no job retry count or due date", () => {
  const failed = run(start, ...exhausted);
  const retrying = (extra: Record<string, unknown>) =>
    ({ kind: "command", occurrence, action: { kind: "retryIncident", generation: 1, ...extra } });
  assert.deepEqual(apply(failed, retrying({ retries: 3 })), { ok: false, failure: { tag: "rejected", code: "incident-retry-count" } });
  assert.deepEqual(apply(failed, retrying({ retries: 0 })), { ok: false, failure: { tag: "rejected", code: "incident-retry-count" } });
  assert.deepEqual(apply(failed, retrying({ dueMs: 5000 })), { ok: false, failure: { tag: "rejected", code: "incident-retry-due" } });
  assert.deepEqual(itemOfT(runOn(program, start, ...exhausted, retrying({ retries: 1 }))), { incident: null, failures: 1 });
});

test("an incident keeps the message its host reported with the technical failure as its cause", () => {
  const causeOf = (state: State): unknown => {
    const [item] = valuesOf(state.openItems).filter((entry) => entry.element === "T");
    return (item!.kind as unknown as { detail: { cause: unknown } }).detail.cause;
  };
  assert.equal(causeOf(run(start, fail, fail, { ...fail, outcome: { kind: "technicalFailure", message: "connection refused" } })), "connection refused");
  assert.equal(causeOf(run(start, ...exhausted)), null);
});

/** The last command's outcome and `T`'s published detail after three failures, the last reporting `message`. */
function published(message?: string): unknown {
  const json = wired(withOptions(task(activity("T", serviceWork()))(base()), { technicalFailure: "incident", incidentProcessCancellation: true }));
  const last = { ...fail, outcome: message === undefined ? { kind: "technicalFailure" } : { kind: "technicalFailure", message } };
  const stimuli = [start, fail, fail, last].map((stimulus, index) => ({ commandId: `c${index}`, ...stimulus }));
  const trace = (runScenario(json, { kind: "scenario", id: "incident-cause", stimuli }) as { trace: Record<string, unknown>[] }).trace;
  const command = trace.findLast((entry) => entry["kind"] === "command")!;
  const state = trace.findLast((entry) => entry["kind"] === "state")!;
  const waits = (state["openWaits"] as Record<string, unknown>[]).filter((wait) => (wait["id"] as Record<string, unknown>)["elementId"] === "T");
  return [command["outcome"], command["code"] ?? null, (waits[0]?.["detail"] as Record<string, unknown> | undefined)?.["cause"] ?? null];
}

test("an incident publishes its cause, cut to the whole characters within CIB's first 666 UTF-16 units", () => {
  assert.deepEqual(published("connection refused"), ["committed", null, "connection refused"]);
  assert.deepEqual(published(), ["committed", null, null]);
  assert.deepEqual(published("x".repeat(666)), ["committed", null, "x".repeat(666)]);
  assert.deepEqual(published("x".repeat(700)), ["committed", null, "x".repeat(666)]);
  assert.deepEqual(published("😀".repeat(333)), ["committed", null, "😀".repeat(333)]);
  assert.deepEqual(published(`${"😀".repeat(333)}x`), ["committed", null, "😀".repeat(333)], "two UTF-16 units per astral character");
  // CIB keeps the first unit of a pair straddling unit 666 (CIB-LIM-0171); the kernel's text holds only whole characters.
  assert.deepEqual(published(`${"x".repeat(665)}😀y`), ["committed", null, "x".repeat(665)]);
});
