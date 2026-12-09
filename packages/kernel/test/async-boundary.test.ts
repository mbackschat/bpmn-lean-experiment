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

import { decodeProgram, runScenario, step, stimulusFromJson } from "./lean-paired.ts";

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
          compensationHandlers: [], compensationAssociations: [], forCompensation: false, defaultFlow: null, asyncBefore: marks.before, asyncAfter: marks.after, exclusive: null, retryCycles: [], standardLoop: null,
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
        envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [] },
      },
    },
  };
  const condition = (source: string): unknown => (source === "Choice" ? { simpleBoolean: { body: { literal: { value: false } } } } : null);
  return {
    ...slice,
    elements: [
      { start: { header: header("Start", "startEvent"), payload: { subscription: null, outgoing: [flowInto(first)], initiator: null, form: { key: null, fields: [], ref: null }, envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [] } } } },
      task,
      choice,
      { event: { header: header("End", "endEvent"), payload: { role: { throw: { record: "none" } }, placement: "finish", incoming: [flowInto("End"), "Spare"], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [] } } } },
    ],
    flows: [
      { id: flowInto(first), source: "Start", target: first, condition: null, immediate: true },
      { id: flowInto(second), source: first, target: second, condition: condition(first), immediate: true },
      { id: flowInto("End"), source: second, target: "End", condition: condition(second), immediate: true },
      { id: "Spare", source: "Choice", target: "End", condition: condition("Choice"), immediate: true },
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
  const gateway = { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [] };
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
    flows: [...flows, { id: "To_Fork", source: "Start", target: "Fork", condition: null, immediate: true },
      { id: "Done", source: "Task", target: "End", condition: null, immediate: true }],
  };
}

test("a branch's failure beside a completion that leaves its asyncAfter jobs rolls the whole closure back, as CIB does", () => {
  const rolledBack = { tag: "rolledBack", code: "exclusive-gateway-no-outgoing-flow" };
  assert.deepEqual(startFailure(forked({ before: false, after: true })), rolledBack);
  assert.deepEqual(startFailure(forked({ before: false, after: false })), rolledBack);
});
