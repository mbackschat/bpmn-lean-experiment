/**
 * An asynchronous continuation of an Activity stands as a job (PLAN:J design D), so an input whose closure would fail
 * after it commits the part before the boundary and leaves the job, as CIB does (CIB-EXT-0027 in
 * docs/CIB-BPMN-RELATION-REGISTER.md); the job's run then meets the failure, which rolls that run back alone, and a
 * failure on a concurrent branch rolls back the whole input, the job's creation with it. The failure is an Exclusive
 * Gateway with no true condition and no default, which rolls a synchronous closure back (CIB-INT-0003); the controls show
 * the marks alone change nothing and a failure before the boundary still rolls back.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import {
  activity, base, catchEvent, duration, end, flow, gateway, loop, mapping, model, replace, scope, serviceWork, signal, signalThrow, simpleBoolean,
  start, text, throwing, wired, withOptions,
} from "./admission-refusal-support.ts";
import { decodeProgram, hostView, runScenario, step, stimulusFromJson } from "./lean-paired.ts";

type Json = Record<string, unknown>;

const slice = JSON.parse(readFileSync(new URL("./fixtures/simple-boolean.program.json", import.meta.url), "utf8")) as Json;
const scenario = JSON.parse(readFileSync(
  new URL("../../../scenarios/exclusive-gateway-simple-boolean/scenario.json", import.meta.url), "utf8")) as Json & { stimuli: unknown[] };

const header = (id: string, sourceType: string): Json => ({ id, origin: { definition: null, sourceId: id }, sourceType, parent: null });

/** `Start → first → second → End`, where `Task` is an abstract Task and `Choice` an Exclusive Gateway whose two
 * candidates' conditions are false; the second, `Spare`, also reaches `End`. */
function program(order: readonly ["Task" | "Choice", "Task" | "Choice"], marks: Readonly<{ before: boolean; after: boolean }>): Json {
  const flowInto = (element: string): string => `To_${element}`;
  const [first, second] = order;
  const outOf = (element: string): string => (element === first ? flowInto(second) : flowInto("End"));
  const task = {
    activity: {
      header: header("Task", "task"),
      payload: {
        work: "none",
        envelope: {
          incoming: [flowInto("Task")], outgoing: [outOf("Task")], inputs: [], outputs: [], boundaries: [], multiInstance: null,
          compensationHandlers: [], compensationAssociations: [], forCompensation: false, defaultFlow: null, asyncBefore: marks.before, asyncAfter: marks.after, exclusive: null, retryCycles: [], standardLoop: null, priorities: { job: null, task: null }, listeners: [],
        },
      },
    },
  };
  const choice = {
    gateway: {
      header: header("Choice", "exclusiveGateway"),
      payload: {
        kind: { exclusive: { candidates: [outOf("Choice"), "Spare"], default: null } },
        incoming: [flowInto("Choice")], outgoing: [outOf("Choice"), "Spare"],
        envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] },
      },
    },
  };
  const condition = (source: string): unknown => (source === "Choice" ? { simpleBoolean: { body: { literal: { value: false } } } } : null);
  return {
    ...slice,
    elements: [
      { start: { header: header("Start", "startEvent"), payload: { subscription: null, outgoing: [flowInto(first)], initiator: null, form: { key: null, fields: [], ref: null }, envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
      task,
      choice,
      { event: { header: header("End", "endEvent"), payload: { role: { throw: { record: "none" } }, placement: "finish", incoming: [flowInto("End"), "Spare"], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } } } },
    ],
    flows: [
      { id: flowInto(first), source: "Start", target: first, condition: null, immediate: true, listeners: [] },
      { id: flowInto(second), source: first, target: second, condition: condition(first), immediate: true, listeners: [] },
      { id: flowInto("End"), source: second, target: "End", condition: condition(second), immediate: true, listeners: [] },
      { id: "Spare", source: "Choice", target: "End", condition: condition("Choice"), immediate: true, listeners: [] },
    ],
  };
}

function startFailure(json: Json): unknown {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stimulus = stimulusFromJson(scenario.stimuli[0]);
  assert.ok(stimulus.ok);
  const outcome = step(decoded.value, null, stimulus.value[1]);
  return outcome.ok ? "committed" : outcome.failure;
}

const startOnly = { ...scenario, stimuli: [scenario.stimuli[0]] };
const commandOutcome = (json: Json): unknown =>
  (runScenario(json, startOnly) as { trace: ReadonlyArray<Json> }).trace.find((entry) => entry["kind"] === "command")?.["outcome"];

test("a closure that would fail after an asyncBefore Activity commits up to its job", () => {
  const marked = program(["Task", "Choice"], { before: true, after: false });
  assert.equal(startFailure(marked), "committed");
  assert.equal(commandOutcome(marked), "committed");
});

test("a closure that would fail after an asyncAfter Activity commits up to its job", () => {
  assert.equal(startFailure(program(["Task", "Choice"], { before: false, after: true })), "committed");
});

test("without a mark, or failing before the boundary, the closure still rolls back", () => {
  const rolledBack = { tag: "rolledBack", code: "exclusive-gateway-no-outgoing-flow" };
  assert.deepEqual(startFailure(program(["Task", "Choice"], { before: false, after: false })), rolledBack);
  assert.deepEqual(startFailure(program(["Choice", "Task"], { before: true, after: true })), rolledBack);
  assert.equal(commandOutcome(program(["Choice", "Task"], { before: true, after: true })), "rolledBack");
});

/** The outcome of firing the job of `phase` that the start left on `Task`, the start committed first. */
function jobRunFailure(json: Json): unknown {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const start = stimulusFromJson(scenario.stimuli[0]);
  assert.ok(start.ok);
  const started = step(decoded.value, null, start.value[1]);
  assert.ok(started.ok, JSON.stringify(started));
  const fire = stimulusFromJson({
    kind: "timerFire", commandId: "job", logicalTimeMs: 0,
    occurrence: { processInstanceId: "SimpleBooleanInstance_1", elementId: "Task", activation: 1, role: "job" },
  });
  assert.ok(fire.ok, fire.ok ? "" : fire.refusal);
  const outcome = step(decoded.value, started.value, fire.value[1]);
  return outcome.ok ? "committed" : outcome.failure;
}

test("the run of an asyncBefore job is the job's own transaction, so the failure it meets rolls that run back", () => {
  const rolledBack = { tag: "rolledBack", code: "exclusive-gateway-no-outgoing-flow" };
  assert.deepEqual(jobRunFailure(program(["Task", "Choice"], { before: true, after: false })), rolledBack);
  assert.deepEqual(jobRunFailure(program(["Task", "Choice"], { before: false, after: true })), rolledBack);
});

/** `Start → Fork`, whose branches reach `Task`, which leaves by `Done` to `End`, and `Choice`, which fails. */
function forked(marks: Readonly<{ before: boolean; after: boolean }>): Json {
  const base = program(["Task", "Choice"], marks) as Json & { elements: Json[]; flows: Json[] };
  const gateway = { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] };
  const elements = base.elements.map((element) => {
    const json = JSON.parse(JSON.stringify(element)) as Json & Record<string, { payload: Json & { envelope: Json } }>;
    if (json["start"] !== undefined) json["start"].payload["outgoing"] = ["To_Fork"];
    if (json["activity"] !== undefined) json["activity"].payload.envelope["outgoing"] = ["Done"];
    if (json["event"] !== undefined) json["event"].payload["incoming"] = ["To_End", "Spare", "Done"];
    return json;
  });
  const fork = { gateway: { header: header("Fork", "parallelGateway"), payload: { kind: "parallel", incoming: ["To_Fork"], outgoing: ["To_Task", "To_Choice"], envelope: gateway } } };
  const flows = base.flows.map((flow) => (flow["id"] === "To_Task" || flow["id"] === "To_Choice" ? { ...flow, source: "Fork", condition: null } : flow));
  return {
    ...base,
    elements: [...elements, fork],
    flows: [...flows, { id: "To_Fork", source: "Start", target: "Fork", condition: null, immediate: true, listeners: [] },
      { id: "Done", source: "Task", target: "End", condition: null, immediate: true, listeners: [] }],
  };
}

test("a branch's failure beside a completion that leaves its asyncAfter jobs rolls the whole closure back, as CIB does", () => {
  const rolledBack = { tag: "rolledBack", code: "exclusive-gateway-no-outgoing-flow" };
  assert.deepEqual(startFailure(forked({ before: false, after: true })), rolledBack);
  assert.deepEqual(startFailure(forked({ before: false, after: false })), rolledBack);
});

/**
 * `json` under the job-failure reading (`ContinuationFailure.incident`, CIB-EXT-0026), where a job's failed run fails
 * the job (K2), and with the incident's process cancellation selected as `cancellable` says.
 */
const failingJobs = (json: Json, cancellable = true): Json =>
  ({ ...json, options: { ...(json["options"] as Json), branchSchedule: "declarationDepthFirst", continuationFailure: "incident", incidentProcessCancellation: cancellable } });

const instance = "SimpleBooleanInstance_1";
const job = { processInstanceId: instance, elementId: "Task", activation: 1, role: "job" };
const fire = (commandId: string): Json => ({ kind: "timerFire", commandId, logicalTimeMs: 0, occurrence: job });
const incidentCommand = (commandId: string, action: Json): Json => ({ kind: "command", commandId, occurrence: job, action });

/** Each command's outcome and, after it, `Task`'s open wait as the host view publishes it. */
function jobJourney(json: Json, stimuli: readonly Json[]): Array<[string, unknown, Json | undefined]> {
  const trace = (runScenario(json, { ...scenario, stimuli: [scenario.stimuli[0], ...stimuli] }) as { trace: Json[] }).trace;
  const rows: Array<[string, unknown, Json | undefined]> = [];
  for (const [index, entry] of trace.entries()) {
    if (entry["kind"] !== "command" || entry["commandId"] === "start-simple-boolean-choice") continue;
    const state = trace[index + 1];
    const waits = state?.["kind"] === "state" ? (state["openWaits"] as Json[]) : [];
    rows.push([entry["commandId"] as string, entry["outcome"], waits.find((wait) => (wait["id"] as Json)["elementId"] === "Task")]);
  }
  return rows;
}

const detailOf = (wait: Json | undefined): Json | undefined => wait?.["detail"] as Json | undefined;

const marked = (): Json => failingJobs(program(["Task", "Choice"], { before: true, after: false }));

test("a job's failed run fails the job, whose third failure opens its incident in place of its firing", () => {
  const rows = jobJourney(marked(), [fire("run-1"), fire("run-2"), fire("run-3")]);
  assert.deepEqual(rows.map(([id, outcome, wait]) => [id, outcome, detailOf(wait)?.["kind"], wait?.["input"]]), [
    ["run-1", "committed", "job", "timerFire"],
    ["run-2", "committed", "job", "timerFire"],
    ["run-3", "committed", "incident", "command"],
  ]);
  assert.deepEqual(rows[2]![2], {
    id: job, definition: null, input: "command", detail: { kind: "incident", job: { phase: "before", flow: null, dueMs: 0 }, generation: 1, cancellable: true },
  });
});

const exhausted = [fire("run-1"), fire("run-2"), fire("run-3")];
const rejected = (code: string) => ({ tag: "rejected", code });

/** The outcome of `last` after the start and the three failed runs that exhaust the job's retries. */
function afterExhausted(json: Json, last: Json): unknown {
  const decoded = decodeProgram(json);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  let state = null;
  for (const raw of [scenario.stimuli[0], ...exhausted]) {
    const stimulus = stimulusFromJson(raw);
    assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
    const next = step(decoded.value, state, stimulus.value[1]);
    assert.ok(next.ok, JSON.stringify(next));
    state = next.value;
  }
  const stimulus = stimulusFromJson(last);
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  const outcome = step(decoded.value, state, stimulus.value[1]);
  return outcome.ok ? "committed" : outcome.failure;
}

test("a job without retries is never fired, and a retry of its incident resolves it for one more run", () => {
  assert.deepEqual(afterExhausted(marked(), fire("run-4")), rejected("job-retries-exhausted"));
  const retried = jobJourney(marked(), [...exhausted, incidentCommand("retry", { kind: "retryIncident", generation: 1 }), fire("run-4")]);
  assert.deepEqual(retried.slice(-2).map(([id, outcome, wait]) => [id, outcome, detailOf(wait)?.["kind"], detailOf(wait)?.["generation"]]), [
    ["retry", "committed", "job", undefined],
    ["run-4", "committed", "incident", 2],
  ]);
});

test("a failed job's incident takes the commands an effect's does, with the same refusals", () => {
  const outcome = (json: Json, action: Json): unknown => afterExhausted(json, incidentCommand("probe", action));
  assert.deepEqual(outcome(marked(), { kind: "retryIncident", generation: 2 }), rejected("incident-generation-stale"));
  assert.deepEqual(outcome(marked(), { kind: "retryIncident", generation: 1, retries: 2 }), rejected("incident-retry-count"));
  assert.deepEqual(outcome(marked(), { kind: "retryIncident", generation: 1, retries: 0 }), rejected("incident-retry-count"));
  assert.deepEqual(outcome(marked(), { kind: "retryIncident", generation: 1, dueMs: 5 }), rejected("incident-retry-due"));
  assert.deepEqual(outcome(marked(), { kind: "cancelIncidentProcess", generation: 1 }), "committed");
  assert.deepEqual(outcome(failingJobs(program(["Task", "Choice"], { before: true, after: false }), false),
    { kind: "cancelIncidentProcess", generation: 1 }), rejected("incident-process-cancellation-unavailable"));
});

test("under the rollback reading a job's failed run rolls back and leaves the job as it was", () => {
  const rows = jobJourney(program(["Task", "Choice"], { before: true, after: false }), [fire("run-1")]);
  assert.deepEqual(rows.map(([id, outcome, wait]) => [id, outcome, detailOf(wait)?.["kind"]]), [["run-1", "rolledBack", "job"]]);
});

test("a failed job's incident publishes the record an effect's incident does, at its place", () => {
  const service = program(["Task", "Choice"], { before: false, after: false }) as Json & { elements: Json[] };
  const effectProgram = failingJobs({
    ...service,
    options: { ...(service["options"] as Json), technicalFailure: "incident" },
    elements: service.elements.map((element) => {
      const activity = element["activity"] as Json | undefined;
      return activity === undefined ? element
        : { activity: { ...activity, payload: { ...(activity["payload"] as Json), work: serviceWork() } } };
    }),
  });
  const effect = { processInstanceId: instance, elementId: "Task", activation: 1 };
  const effectFailure = (commandId: string): Json => ({ kind: "effectResult", commandId, occurrence: effect, outcome: { kind: "technicalFailure" } });
  const effectWait = jobJourney(effectProgram, [effectFailure("fail-1"), effectFailure("fail-2"), effectFailure("fail-3")])[2]?.[2];
  const jobWait = jobJourney(marked(), [fire("run-1"), fire("run-2"), fire("run-3")])[2]?.[2];
  const shape = (wait: Json | undefined, subject: string): Json => {
    const { [subject]: failed, ...rest } = detailOf(wait) ?? {};
    assert.ok(failed !== undefined, `the incident publishes no ${subject}`);
    return { input: wait?.["input"], ...rest };
  };
  assert.deepEqual(shape(effectWait, "effect"), shape(jobWait, "job"));
});

test("an asyncAfter job's incident stands on the ended, marked Activity's job, as CIB's job definition names it", () => {
  const after = failingJobs(program(["Task", "Choice"], { before: false, after: true }));
  const rows = jobJourney(after, exhausted);
  assert.deepEqual(rows.map(([id, outcome, wait]) => [id, outcome, wait?.["id"], detailOf(wait)?.["kind"]]), [
    ["run-1", "committed", job, "job"], ["run-2", "committed", job, "job"], ["run-3", "committed", job, "incident"],
  ]);
});

test("an effect result whose continuation fails with a model cause fails the effect under the job-failure reading, as a rollback does", () => {
  // `Task`'s output parameter writes `nowhere`, which no scope declares, under `UndeclaredWrite.refused`:
  // `undeclared-write`, a `model` cause, which CIB's job executor treats as any other exception of the job
  // (`ExecuteJobHelper.java:56-64`).
  const service = program(["Task", "Choice"], { before: false, after: false }) as Json & { elements: Json[] };
  const absent = mapping("nowhere", simpleBoolean());
  const external = { service: { payload: { ...(serviceWork() as { service: { payload: Json } }).service.payload,
    declared: { family: "externalTask", text: "topic", topic: text("topic"), errorDefinitions: [] } } } };
  const reading = (continuationFailure: string, work: Json = serviceWork()): Json => ({
    ...service,
    options: { ...(service["options"] as Json), branchSchedule: "declarationDepthFirst", technicalFailure: "incident", errorPathOutputs: "mapped", continuationFailure, incidentProcessCancellation: true },
    elements: service.elements.map((element) => {
      const activity = element["activity"] as Json | undefined;
      if (activity === undefined) return element;
      const payload = activity["payload"] as Json;
      return { activity: { ...activity, payload: { ...payload, work, envelope: { ...(payload["envelope"] as Json), outputs: [absent] } } } };
    }),
  });
  const effect = { processInstanceId: instance, elementId: "Task", activation: 1 };
  /** After `runs` results, one per run of `Task`'s job, the last one's trace entry and `Task`'s open wait's detail kind. */
  const answer = (json: Json, outcome: Json, runs = 3): unknown[] => {
    const results = Array.from({ length: runs }, (_, run) => ({ kind: "effectResult", commandId: `result-${run}`, occurrence: effect, outcome }));
    const trace = (runScenario(json, { ...scenario, stimuli: [scenario.stimuli[0], ...results] }) as { trace: Json[] }).trace;
    const at = trace.findIndex((entry) => entry["commandId"] === `result-${runs - 1}`);
    const waits = trace[at + 1]?.["kind"] === "state" ? (trace[at + 1]!["openWaits"] as Json[]) : [];
    return [trace[at]?.["outcome"], trace[at]?.["code"], detailOf(waits.find((wait) => (wait["id"] as Json)["elementId"] === "Task"))?.["kind"]];
  };
  const success = { kind: "success", outputs: [] };
  const business = { kind: "businessFailure", code: "E", message: "e", outputs: [] };
  assert.deepEqual(answer(reading("incident"), success), ["committed", undefined, "incident"]);
  assert.deepEqual(answer(reading("incident"), business), ["committed", undefined, "incident"]);
  assert.deepEqual(answer(reading("incident"), success, 2), ["committed", undefined, "effect"]);
  assert.deepEqual(answer(reading("rolledBack"), success, 1), ["semanticFailure", "undeclared-write", "effect"]);
  // An external task's result is its worker's client command, which CIB rolls back with the task still locked and no
  // retry spent (CIB-DEV-0018), and the scenario ends at that command.
  assert.deepEqual(answer(reading("incident", external), success, 1), ["rolledBack", "undeclared-write", "effect"]);
  assert.deepEqual(answer(reading("incident", external), business, 1), ["rolledBack", "undeclared-write", "effect"]);
});

test("a job fires only at its due time, as a Timer does: another time is not due, a later wake commits", () => {
  // The CIB runner executes a job only at its due date (`CibSevenCommandExecutor.java:326`); the kernel refuses the rest.
  const at = (logicalTimeMs: number, wake?: number): Json =>
    ({ ...fire("run"), logicalTimeMs, ...(wake === undefined ? {} : { at: wake }) });
  const outcomes = (stimulus: Json): unknown[] => jobJourney(marked(), [stimulus]).map(([, outcome]) => outcome);
  assert.deepEqual(outcomes(at(5)), ["rejected"]);
  assert.deepEqual(outcomes(at(0, 5)), ["committed"]);
});

test("an instance's effect failing in its asyncBefore Multi-Instance body's job fails on the effect's own wait, where CIB fails the body's job", () => {
  // The body's job stands at the arrival, and its run begins the instances, whose delegates CIB runs inside it, so CIB
  // fails the body's job; the kernel keeps the first instance's completion and the second's effect wait, one retry
  // fewer (CIB-EXT-0049), as for an instance marked `asyncBefore` with its own job (the control).
  const looped = (instanceMarked: boolean) => {
    const json = withOptions(replace(base(), "T", activity("T", serviceWork(), {
      asyncBefore: true, multiInstance: loop({ outputDataItem: null, asyncBefore: instanceMarked }),
    })), { branchSchedule: "declarationDepthFirst", technicalFailure: "incident", continuationFailure: "incident" });
    const decoded = decodeProgram(wired(json));
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    return decoded.value;
  };
  const answers = (instanceMarked: boolean): unknown[] => {
    const program = looped(instanceMarked);
    const result = (activation: number, outcome: Json): Json => ({
      kind: "effectResult", commandId: `result-${activation}`, outcome,
      occurrence: { processInstanceId: "I", elementId: "T", activation },
    });
    let state = null;
    const out: unknown[] = [];
    for (const stimulus of [
      { kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }] },
      { kind: "timerFire", commandId: "body-job", logicalTimeMs: 0, occurrence: { processInstanceId: "I", elementId: "T", activation: 1, role: "job" } },
      result(1, { kind: "success", outputs: [] }),
      result(2, { kind: "technicalFailure" }),
    ]) {
      const input = stimulusFromJson(stimulus);
      assert.ok(input.ok, input.ok ? "" : input.refusal);
      const outcome = step(program, state, input.value[1]);
      out.push(outcome.ok ? "committed" : outcome.failure);
      if (outcome.ok) state = outcome.value;
    }
    return [...out, effectWaits(program, state)];
  };
  assert.deepEqual(answers(false), ["committed", "committed", "committed", "committed", [[2, 2, false]]]);
  assert.deepEqual(answers(true), ["committed", "committed", "committed", "committed", [[2, 2, false]]]);
});

/** The answers of `json`'s start, the job of `job` when named, and then a technical failure of `T`'s effect, activation 1. */
function failingRun(json: Json, job?: string): unknown[] {
  return failingRunAfter(json, job === undefined ? [] : [
    { kind: "timerFire", commandId: "job", logicalTimeMs: 0, occurrence: { processInstanceId: "I", elementId: job, activation: 1, role: "job" } },
  ]);
}

/** The answers of `json`'s start, then `between`, then a technical failure of `T`'s effect, activation 1, under the CIB options. */
function failingRunAfter(json: Json, between: readonly Json[]): unknown[] {
  const decoded = decodeProgram(wired(withOptions(json,
    { branchSchedule: "declarationDepthFirst", technicalFailure: "incident", continuationFailure: "incident" })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  let state = null;
  const out: unknown[] = [];
  for (const stimulus of [
    { kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "stringList", value: ["a"] } }] },
    ...between,
    { kind: "effectResult", commandId: "fails", outcome: { kind: "technicalFailure" }, occurrence: { processInstanceId: "I", elementId: "T", activation: 1 } },
  ]) {
    const input = stimulusFromJson(stimulus);
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    const outcome = step(decoded.value, state, input.value[1]);
    out.push(outcome.ok ? "committed" : outcome.failure);
    if (outcome.ok) state = outcome.value;
  }
  return [...out, effectWaits(decoded.value, state)];
}

/** `T`'s open waits after the run: activation, the effect's retries left and whether an incident stands. */
function effectWaits(program: Parameters<typeof hostView>[0], state: Parameters<typeof hostView>[1] | null): unknown[] {
  if (state === null) return [];
  return [...hostView(program, state).openWaits].filter((wait) => wait.id.element === "T")
    .map((wait) => [wait.id.activation, wait.view.effect?.retries ?? null, wait.view.incident !== null]);
}

/** `T`, a Service Task, inside the Sub-Process `P` whose envelope `env` sets, between the start `S` and the End `E`. */
const nestedIn = (env: Json): Json => model([
  start("S"), scope("P", "embedded", {}, env), start("PS", null, [], "P"), activity("T", serviceWork(), {}, "P"),
  end("PE", "none", "P"), end("E"),
], [flow("f1", "S", "P"), flow("f2", "P", "E"), flow("g1", "PS", "T"), flow("g2", "T", "PE")])(base());

test("an effect nested in an instance of an asyncBefore Multi-Instance Sub-Process fails on its own wait as unmarked, where CIB fails the body's job", () => {
  // CIB's body job begins the instance Sub-Process and runs `T`'s delegate in the same run, so `T`'s failure fails the
  // job; the kernel, having committed the run up to `T`'s wait, answers as the unmarked control does.
  const looped = (marked: boolean): Json => nestedIn({ asyncBefore: marked, multiInstance: loop({ outputDataItem: null }) });
  assert.deepEqual(failingRun(looped(true), "P"), ["committed", "committed", "committed", [[1, 2, false]]]);
  assert.deepEqual(failingRun(looped(false)), ["committed", "committed", [[1, 2, false]]]);
});

test("an effect nested in an asyncBefore Sub-Process fails on its own wait as unmarked, where CIB fails the Sub-Process's job", () => {
  // The Sub-Process stands its own job (PLAN:J design D), whose run reaches `T`'s delegate; the control marks nothing,
  // and its failure is CIB-EXT-0049's, outside any job's run.
  assert.deepEqual(failingRun(nestedIn({ asyncBefore: true }), "P"), ["committed", "committed", "committed", [[1, 2, false]]]);
  assert.deepEqual(failingRun(nestedIn({})), ["committed", "committed", [[1, 2, false]]]);
});

test("an effect an asyncAfter job's run reaches fails on its own wait as unmarked, where CIB fails that job", () => {
  // `M`'s `asyncAfter` job leaves it and runs on into `T`'s delegate; the control marks nothing.
  const later = (marked: boolean): Json => model([
    start("S"), activity("M", "manual", { asyncAfter: marked }), activity("T", serviceWork()), end("E"),
  ], [flow("f1", "S", "M"), flow("f2", "M", "T"), flow("f3", "T", "E")])(base());
  assert.deepEqual(failingRun(later(true), "M"), ["committed", "committed", "committed", [[1, 2, false]]]);
  assert.deepEqual(failingRun(later(false)), ["committed", "committed", [[1, 2, false]]]);
});

test("an effect a Timer's firing or an asynchronous effect's continuation reaches fails on its own wait, where CIB fails that job", () => {
  // A Timer fires in CIB's job executor, and an effect host's `asyncBefore` job runs its delegate and what follows it,
  // so CIB fails the Timer's job or `A`'s; the kernel answers as the unmarked control does.
  const timed = model([
    start("S"), catchEvent("W", duration("PT1M")), activity("T", serviceWork()), end("E"),
  ], [flow("f1", "S", "W"), flow("f2", "W", "T"), flow("f3", "T", "E")])(base());
  const fireTimer = { kind: "timerFire", commandId: "timer", logicalTimeMs: 60000, occurrence: { processInstanceId: "I", elementId: "W", activation: 1 } };
  const chained = (marked: boolean): Json => model([
    start("S"), activity("A", serviceWork(), { asyncBefore: marked }), activity("T", serviceWork()), end("E"),
  ], [flow("f1", "S", "A"), flow("f2", "A", "T"), flow("f3", "T", "E")])(base());
  const succeedA = { kind: "effectResult", commandId: "a", outcome: { kind: "success", outputs: [] }, occurrence: { processInstanceId: "I", elementId: "A", activation: 1 } };
  assert.deepEqual(failingRunAfter(timed, [fireTimer]), ["committed", "committed", "committed", [[1, 2, false]]]);
  assert.deepEqual(failingRunAfter(chained(true), [succeedA]), ["committed", "committed", "committed", [[1, 2, false]]]);
  assert.deepEqual(failingRunAfter(chained(false), [succeedA]), ["committed", "committed", "committed", [[1, 2, false]]]);
});

test("under orderInvariant a nested effect's technical failure keeps CIB-EXT-0049's answer, the profile's effect-technical-failure", () => {
  // The standards profile selects `TechnicalFailure.hostFailure`, so every technical failure answers its own code there.
  const standard = withOptions(nestedIn({ asyncBefore: true }), { branchSchedule: "orderInvariant", technicalFailure: "hostFailure" });
  const decoded = decodeProgram(wired(standard));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  let state = null;
  const out: unknown[] = [];
  for (const stimulus of [
    { kind: "start", commandId: "start", instanceId: "I", variables: [] },
    { kind: "timerFire", commandId: "job", logicalTimeMs: 0, occurrence: { processInstanceId: "I", elementId: "P", activation: 1, role: "job" } },
    { kind: "effectResult", commandId: "fails", outcome: { kind: "technicalFailure" }, occurrence: { processInstanceId: "I", elementId: "T", activation: 1 } },
  ]) {
    const input = stimulusFromJson(stimulus);
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    const outcome = step(decoded.value, state, input.value[1]);
    out.push(outcome.ok ? "committed" : outcome.failure);
    if (outcome.ok) state = outcome.value;
  }
  assert.deepEqual(out, ["committed", "committed", { tag: "unsupported", code: "effect-technical-failure" }]);
});

test("a Signal thrown beside an asyncBefore Multi-Instance body reaches no instance, as CIB throws it before the body's job runs", () => {
  // The parallel split reaches the Multi-Instance Sub-Process first, whose body's job stands there; the second branch
  // throws the Signal to no receiver, and the job's run begins the instances, which then wait for it (CIB-LIM-0139's
  // probe). The control marks nothing, and its instances catch the Signal in both engines.
  const split = (marked: boolean): unknown => {
    const json = model([
      start("S"), gateway("P", "parallel"),
      scope("M", "embedded", {}, { asyncBefore: marked, multiInstance: loop({ outputDataItem: null }) }),
      start("MS", null, [], "M"), catchEvent("C", signal(), [], "M"), end("ME", "none", "M"), end("E1"),
      throwing("X", signalThrow), end("E2"),
    ], [flow("f1", "S", "P"), flow("f2", "P", "M"), flow("f3", "P", "X"), flow("f4", "M", "E1"), flow("f5", "X", "E2"),
      flow("g1", "MS", "C"), flow("g2", "C", "ME")])(base());
    const decoded = decodeProgram(wired(withOptions(json, { branchSchedule: "declarationDepthFirst" })));
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    const input = stimulusFromJson(
      { kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }] });
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    const outcome = step(decoded.value, null, input.value[1]);
    if (!outcome.ok) return outcome.failure;
    if (!marked) return [...hostView(decoded.value, outcome.value).openWaits].map((wait) => wait.id.element).sort();
    const job = stimulusFromJson({ kind: "timerFire", commandId: "job", logicalTimeMs: 0,
      occurrence: { processInstanceId: "I", elementId: "M", activation: 1, role: "job" } });
    assert.ok(job.ok, job.ok ? "" : job.refusal);
    const ran = step(decoded.value, outcome.value, job.value[1]);
    return ran.ok ? [...hostView(decoded.value, ran.value).openWaits].map((wait) => wait.id.element).sort() : ran.failure;
  };
  assert.deepEqual(split(true), ["C", "C"]);
  assert.deepEqual(split(false), []);
});

/** `Task`'s open wait as the host view publishes it once the start committed. */
function startedWait(json: Json): Json | undefined {
  const trace = (runScenario(json, startOnly) as { trace: Json[] }).trace;
  const state = trace.findLast((entry) => entry["kind"] === "state");
  return (state?.["openWaits"] as Json[] | undefined)?.find((wait) => (wait["id"] as Json)["elementId"] === "Task");
}

test("a job wait publishes its side and an asyncAfter job's flow, as CIB's job definition and configuration name them", () => {
  // CIB stores an arrival transition only on the `asyncBefore` job of an element also marked `asyncAfter`
  // (`MessageJobDeclaration.java:74-81` keys on `isAsyncAfter`), which the runner does not read, so a `before` job
  // publishes none.
  assert.deepEqual(detailOf(startedWait(program(["Task", "Choice"], { before: true, after: false }))),
    { kind: "job", phase: "before", flow: null, dueMs: 0 });
  assert.deepEqual(detailOf(startedWait(program(["Task", "Choice"], { before: false, after: true }))),
    { kind: "job", phase: "after", flow: "To_Choice", dueMs: 0 });
});

test("a copied element's job publishes the flow its author wrote, as its wait publishes the element", () => {
  // A called process's copy renames its elements and flows alike, `<id>@<deploymentId>` (`carriedId`, `assembly.ts`;
  // `Admission.Data.origin`); the element keeps its author's identifier in `origin.sourceId`.
  const copied = JSON.parse(JSON.stringify(program(["Task", "Choice"], { before: false, after: true }))
    .replaceAll('"Task"', '"Task@2"').replaceAll('"To_Choice"', '"To_Choice@2"')
    .replace('"sourceId":"Task@2"', '"sourceId":"Task"')) as Json;
  const decoded = decodeProgram(copied);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const start = stimulusFromJson(scenario.stimuli[0]);
  assert.ok(start.ok);
  const started = step(decoded.value, null, start.value[1]);
  assert.ok(started.ok, JSON.stringify(started));
  const wait = hostView(decoded.value, started.value).openWaits.find((open) => open.id.element === "Task");
  assert.deepEqual(wait?.view.job?.phase, { tag: "after", flow: "To_Choice" });
});
