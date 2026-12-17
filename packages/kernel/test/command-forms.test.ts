/**
 * The command forms carried in the shape and refused until their stage: a command addressed to a process instance
 * instead of an occurrence, a local variable command (CIB's `setVariablesLocal`), and a User Task's raised Error or
 * Escalation (CIB's `TaskService.handleBpmnError`/`handleEscalation`), each until H3; suspending or activating an
 * instance or a job until the owner scopes suspension; and modifying an instance until its instructions run. Each runs through lean-paired.ts, so the Lean kernel answers it
 * too. `Start → T → End`, `T` a User Task, under the standards profile of `base()`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, runScenario, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";

import {
  activity, base, catchEvent, duration, literalValue, mapping, serviceWork, task, userWork, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const occurrence = { processInstanceId: "I", elementId: "T", activation: 1 };
const values = [{ name: "x", value: { kind: "integer", value: 1 } }];
const start: Json = { kind: "start", commandId: "start", instanceId: "I", variables: values };

const plainTask = task(activity("T", userWork()))(base());
// An input parameter gives the task a scope occurrence of its own, as CIB's `camunda:inputOutput` makes it a scope.
const mappedTask = task(activity("T", userWork(), { inputs: [mapping("local", literalValue({ kind: "integer", value: 0 }))] }))(base());

/** Each command's outcome and code. */
function outcomes(program: Json, ...stimuli: Json[]): unknown[] {
  const scenario = { kind: "scenario", id: "forms", profile: "p", stimuli: [start, ...stimuli] };
  const { trace } = runScenario(wired(program), scenario) as { trace: Json[] };
  return trace.filter((entry) => entry["kind"] === "command").map((entry) => [entry["outcome"], entry["code"] ?? null]);
}

const command = (action: Json, subject: Json = { occurrence }): Json => ({ kind: "command", commandId: "c", ...subject, action });

test("a User Task's raised Error and Escalation are unsupported until H3, after the task is found", () => {
  assert.deepEqual(outcomes(plainTask, command({ kind: "raiseError", code: "E", message: "m", variables: values })),
    [["committed", null], ["unsupported", "user-task-raise-error"]]);
  assert.deepEqual(outcomes(plainTask, command({ kind: "raiseEscalation", code: "X" })),
    [["committed", null], ["unsupported", "user-task-raise-escalation"]]);
  const elsewhere = { occurrence: { ...occurrence, activation: 2 } };
  assert.deepEqual(outcomes(plainTask, command({ kind: "raiseError", code: "E" }, elsewhere)),
    [["committed", null], ["rejected", "unknown-user-task"]]);
});

test("a variable command addressed to a process instance is unsupported until H3; another action names an occurrence", () => {
  const instance = { processInstanceId: "I" };
  assert.deepEqual(outcomes(plainTask, command({ kind: "setVariables", values }, instance)),
    [["committed", null], ["unsupported", "variable-subject-instance"]]);
  assert.deepEqual(outcomes(plainTask, command({ kind: "removeVariables", names: ["x"], local: true }, instance)),
    [["committed", null], ["unsupported", "variable-subject-instance"]]);
  assert.deepEqual(outcomes(plainTask, command({ kind: "completeUserTask", values: [] }, instance)),
    [["committed", null], ["rejected", "command-subject-instance"]]);
  assert.deepEqual(outcomes(plainTask, command({ kind: "raiseEscalation", code: "X" }, instance)),
    [["committed", null], ["rejected", "command-subject-instance"]]);
});

test("a local variable command targets the occurrence's own scope occurrence: unsupported until H3, and for good without one", () => {
  for (const action of [{ kind: "setVariables", values, local: true }, { kind: "removeVariables", names: ["x"], local: true }]) {
    assert.deepEqual(outcomes(mappedTask, command(action)), [["committed", null], ["unsupported", "variable-local"]]);
    assert.deepEqual(outcomes(plainTask, command(action)), [["committed", null], ["unsupported", "variable-local-without-scope"]]);
  }
  // The current form, and `local: false` spelled out, still write from the occurrence outward.
  assert.deepEqual(outcomes(plainTask, command({ kind: "setVariables", values }), command({ kind: "setVariables", values, local: false })),
    [["committed", null], ["committed", null], ["committed", null]]);
});

test("suspending or activating an instance is unsupported until the owner scopes it; an occurrence no job holds is rejected", () => {
  for (const kind of ["suspend", "activate"]) {
    assert.deepEqual(outcomes(plainTask, command({ kind }, { processInstanceId: "I" })),
      [["committed", null], ["unsupported", "suspension-instance"]]);
    assert.deepEqual(outcomes(plainTask, command({ kind })), [["committed", null], ["rejected", "unknown-job"]]);
  }
});

test("suspending or activating a Timer's or an effect's job is unsupported until the owner scopes it, as a continuation job's is", () => {
  const timerWait = task(catchEvent("T", duration("PT1M")))(base());
  const effectWait = task(activity("T", serviceWork()))(base());
  for (const kind of ["suspend", "activate"]) {
    for (const program of [timerWait, effectWait]) {
      assert.deepEqual(outcomes(program, command({ kind })), [["committed", null], ["unsupported", "suspension-job"]]);
    }
  }
});

const instructions: Json[] = [
  { kind: "start", site: { kind: "before", elementId: "T" }, ancestor: { ...occurrence, elementId: "Sub" }, variables: values, localVariables: values },
  { kind: "start", site: { kind: "after", elementId: "T" } },
  { kind: "start", site: { kind: "flow", flowId: "toT" } },
  { kind: "cancel", occurrence },
  { kind: "cancelAll", elementId: "T" },
  { kind: "cancelAll", elementId: "T", current: true },
];

test("modifying an instance is unsupported whatever its instructions; an occurrence is no subject of it", () => {
  for (const listed of [[], instructions]) {
    assert.deepEqual(outcomes(plainTask, command({ kind: "modify", instructions: listed }, { processInstanceId: "I" })),
      [["committed", null], ["unsupported", "instance-modification"]]);
    assert.deepEqual(outcomes(plainTask, command({ kind: "modify", instructions: listed })),
      [["committed", null], ["rejected", "command-subject-occurrence"]]);
  }
});

test("an active instance stores no suspension member", () => {
  const decoded = decodeProgram(wired(plainTask));
  assert.ok(decoded.ok);
  const input = stimulusFromJson(start);
  assert.ok(input.ok);
  const started = step(decoded.value, null, input.value[1]);
  assert.ok(started.ok);
  const [record] = valuesOf(started.value.slots.instances);
  assert.ok(record !== undefined && !("suspension" in record));
});

const refusal = (stimulus: Json): string => {
  const decoded = stimulusFromJson(stimulus);
  return decoded.ok ? "accepted" : decoded.refusal.split(":")[0] ?? decoded.refusal;
};

test("a command names exactly one subject, and a variable command's `local` is a Boolean", () => {
  assert.equal(refusal(command({ kind: "setVariables", values }, { occurrence, processInstanceId: "I" })), "codec.malformed");
  assert.equal(refusal(command({ kind: "setVariables", values }, {})), "codec.missingField");
  assert.equal(refusal(command({ kind: "setVariables", values, local: "yes" })), "codec.malformed");
  assert.equal(refusal(command({ kind: "raiseError", code: "E", payload: 1 })), "codec.unknownField");
  assert.equal(refusal(command({ kind: "raiseError", code: "E" }, { processInstanceId: "I" })), "accepted");
  assert.equal(refusal(command({ kind: "suspend", cascade: true })), "codec.unknownField");
});

test("each instruction of a modification is read strictly", () => {
  const modify = (instruction: Json): string => refusal(command({ kind: "modify", instructions: [instruction] }, { processInstanceId: "I" }));
  for (const instruction of instructions) assert.equal(modify(instruction), "accepted");
  assert.equal(refusal(command({ kind: "modify" })), "codec.missingField");
  assert.equal(modify({ kind: "start" }), "codec.missingField");
  assert.equal(modify({ kind: "start", site: { kind: "flow", elementId: "T" } }), "codec.unknownField");
  assert.equal(modify({ kind: "cancel", elementId: "T" }), "codec.unknownField");
  assert.equal(modify({ kind: "cancelAll", elementId: "T", current: "yes" }), "codec.malformed");
});
