/**
 * A variable command addressed to a process instance instead of an occurrence, and the command forms carried in the shape
 * and refused until their stage: a local variable command (CIB's `setVariablesLocal`), and a User Task's raised Error or
 * Escalation (CIB's `TaskService.handleBpmnError`/`handleEscalation`), each until H3; suspending or activating an
 * instance or a job until the owner scopes suspension; modifying an instance until its instructions run; and an operator's
 * job and incident operations (R-32), the forms that stay limits refused under their CIB-LIM. Each runs through lean-paired.ts, so the Lean kernel answers it
 * too. `Start → T → End`, `T` a User Task, under the standards profile of `base()`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, runScenario, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";
import type { State } from "@bpmn-lean/kernel";

import {
  activity, append, base, boundary, callWork, catchEvent, cycle, definitionRef, duration, end, flow, literalValue, mapping, serviceWork, start as startEvent,
  task, text, userWork, wired, withFlows, withOptions,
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

/** Each frame's integers after `actions`, addressed to the process instance `id`; `root` is the root instance's top level. */
function integersAfter(program: Json, id: string, ...actions: Json[]): Record<string, Record<string, unknown>> {
  const decoded = decodeProgram(wired(program));
  assert.ok(decoded.ok, JSON.stringify(decoded));
  let state: State | null = null;
  for (const [index, raw] of [start, ...actions.map((action) => command(action, { processInstanceId: id }))].entries()) {
    const input = stimulusFromJson({ ...raw, commandId: `c${String(index)}` });
    assert.ok(input.ok, JSON.stringify(input));
    const outcome = step(decoded.value, state, input.value[1]);
    assert.ok(outcome.ok, JSON.stringify(outcome));
    state = outcome.value;
  }
  const scopes = valuesOf(state!.scopes);
  return Object.fromEntries(variablesOf(state!.variables).map(([scope, bindings]) => {
    const holder = scopes.find((entry) => entry.id === scope);
    return [holder?.calledInstance == null ? holder?.element ?? "root" : "called",
      Object.fromEntries(bindings.map(([name, value]) => [name, (value as { value?: unknown }).value]))];
  }));
}

test("a variable command addressed to a process instance acts at its top level, a local one alike, and passes an inner variable by", () => {
  const program = withOptions(mappedTask, { undeclaredWrite: "atInstanceRoot" });
  const set = (name: string, value: number, form: Json = {}): Json =>
    ({ kind: "setVariables", values: [{ name, value: { kind: "integer", value } }], ...form });
  const remove = (names: string[], form: Json = {}): Json => ({ kind: "removeVariables", names, ...form });
  for (const form of [{}, { local: true }]) {
    assert.deepEqual(integersAfter(program, "I", set("local", 5, form)), { root: { local: 5, x: 1 }, T: { local: 0 } });
    assert.deepEqual(integersAfter(program, "I", set("x", 2, form), set("new", 3, form)), { root: { new: 3, x: 2 }, T: { local: 0 } });
    assert.deepEqual(integersAfter(program, "I", remove(["local", "x", "x"], form)), { root: {}, T: { local: 0 } });
  }
});

test("a variable command addressed to a called instance never reaches its caller", () => {
  const program = withOptions({
    ...withFlows(append(task(activity("T", callWork({ calledElement: text("Q") })))(base()), startEvent("QS"), activity("QT", userWork()), end("QE")),
      flow("q1", "QS", "QT"), flow("q2", "QT", "QE")),
    processes: [{ definition: definitionRef("Q"), children: ["QS", "QT", "QE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, { undeclaredWrite: "atInstanceRoot" });
  const called = "call:1:I:1:T:1";
  assert.deepEqual(integersAfter(program, called, { kind: "setVariables", values }), { root: { x: 1 }, called: { x: 1 } });
  assert.deepEqual(integersAfter(program, called, { kind: "removeVariables", names: ["x"] }), { root: { x: 1 }, called: {} });
});

test("a variable command names a standing instance and, under the standards reading, a declared variable; another action names an occurrence", () => {
  const instance = { processInstanceId: "I" };
  assert.deepEqual(outcomes(plainTask, command({ kind: "setVariables", values }, { processInstanceId: "J" })),
    [["committed", null], ["rejected", "unknown-process-instance"]]);
  assert.deepEqual(outcomes(plainTask, command({ kind: "removeVariables", names: ["x"] }, { processInstanceId: "J" })),
    [["committed", null], ["rejected", "unknown-process-instance"]]);
  assert.deepEqual(outcomes(plainTask, command({ kind: "setVariables", values: [{ name: "new", value: { kind: "integer", value: 1 } }], local: true }, instance)),
    [["committed", null], ["semanticFailure", "undeclared-write"]]);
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

test("a modification that would skip custom listeners or input/output mappings is refused by its own code (R-26)", () => {
  // CIB's `ProcessInstanceModificationBuilder#execute(skipCustomListeners, skipIoMappings)` (`:174`).
  const modify = (flags: Json, subject: Json = { processInstanceId: "I" }): unknown[] =>
    outcomes(plainTask, command({ kind: "modify", instructions, ...flags }, subject));
  assert.deepEqual(modify({ skipCustomListeners: true }), [["committed", null], ["unsupported", "instance-modification-skip-custom-listeners"]]);
  assert.deepEqual(modify({ skipIoMappings: true }), [["committed", null], ["unsupported", "instance-modification-skip-io-mappings"]]);
  assert.deepEqual(modify({ skipCustomListeners: true, skipIoMappings: true }),
    [["committed", null], ["unsupported", "instance-modification-skip-custom-listeners"]]);
  assert.deepEqual(modify({ skipCustomListeners: false, skipIoMappings: false }), [["committed", null], ["unsupported", "instance-modification"]]);
  assert.deepEqual(modify({ skipIoMappings: true }, { occurrence }), [["committed", null], ["rejected", "command-subject-occurrence"]]);
});

test("an external modification is refused by its own code, after the skip options (R-18)", () => {
  // CIB's `ProcessInstanceModificationBuilder#cancellationSourceExternal(true)` (`:143`), passed as `externallyTerminated`.
  const modify = (flags: Json, subject: Json = { processInstanceId: "I" }): unknown[] =>
    outcomes(plainTask, command({ kind: "modify", instructions, ...flags }, subject));
  assert.deepEqual(modify({ cancellationSourceExternal: true }),
    [["committed", null], ["unsupported", "instance-modification-cancellation-source-external"]]);
  assert.deepEqual(modify({ skipIoMappings: true, cancellationSourceExternal: true }),
    [["committed", null], ["unsupported", "instance-modification-skip-io-mappings"]]);
  assert.deepEqual(modify({ cancellationSourceExternal: false }), [["committed", null], ["unsupported", "instance-modification"]]);
  assert.deepEqual(modify({ cancellationSourceExternal: true }, { occurrence }), [["committed", null], ["rejected", "command-subject-occurrence"]]);
});

test("modifying an instance is unsupported whatever its instructions; an occurrence is no subject of it", () => {
  for (const listed of [[], instructions]) {
    assert.deepEqual(outcomes(plainTask, command({ kind: "modify", instructions: listed }, { processInstanceId: "I" })),
      [["committed", null], ["unsupported", "instance-modification"]]);
    assert.deepEqual(outcomes(plainTask, command({ kind: "modify", instructions: listed })),
      [["committed", null], ["rejected", "command-subject-occurrence"]]);
  }
});

/** The outcome and code of a start stimulus carrying `form` besides its plain fields, the only stimulus of its run. */
function startOutcome(form: Json): unknown {
  const scenario = { kind: "scenario", id: "forms", profile: "p", stimuli: [{ ...start, ...form }] };
  const { trace } = runScenario(wired(plainTask), scenario) as { trace: Json[] };
  return trace.filter((entry) => entry["kind"] === "command").map((entry) => [entry["outcome"], entry["code"] ?? null])[0];
}

test("a start at chosen activities is unsupported until R-N1, a skip flag first by its own code, and a flag without one rejected", () => {
  // CIB's `ProcessInstantiationBuilder#startBeforeActivity`, `startAfterActivity` and `startTransition`, which a restart
  // also builds (`RestartProcessInstancesCmd.java:102-116`), executed with `execute(skipCustomListeners, skipIoMappings)`;
  // without an instruction CIB refuses either flag (`ProcessInstantiationBuilderImpl.java:152-156`).
  const placed: Json[] = [
    { kind: "start", site: { kind: "before", elementId: "T" }, variables: values, localVariables: values },
    { kind: "start", site: { kind: "after", elementId: "T" } },
    { kind: "start", site: { kind: "flow", flowId: "toT" } },
  ];
  assert.deepEqual(startOutcome({ instructions: placed }), ["unsupported", "start-instructions"]);
  assert.deepEqual(startOutcome({ instructions: placed, skipCustomListeners: true }), ["unsupported", "start-skip-custom-listeners"]);
  assert.deepEqual(startOutcome({ instructions: placed, skipIoMappings: true }), ["unsupported", "start-skip-io-mappings"]);
  assert.deepEqual(startOutcome({ instructions: placed, skipCustomListeners: true, skipIoMappings: true }),
    ["unsupported", "start-skip-custom-listeners"]);
  assert.deepEqual(startOutcome({ skipCustomListeners: true }), ["rejected", "start-skip-without-instructions"]);
  assert.deepEqual(startOutcome({ skipIoMappings: true }), ["rejected", "start-skip-without-instructions"]);
  assert.deepEqual(startOutcome({ instructions: [], skipCustomListeners: false, skipIoMappings: false }), ["committed", null]);
});

const timerJob = task(catchEvent("T", duration("PT1M")))(base());
const effectJob = task(activity("T", serviceWork()))(base());
const instance = { processInstanceId: "I" };

/** The answer to the last of `stimuli` after the start, each run on its own since an unsupported answer ends a run. */
const answer = (program: Json, ...stimuli: Json[]): unknown => outcomes(program, ...stimuli).at(-1);

test("an operator's due date on a job is unsupported: for good without a date or on an effect, otherwise until stage G", () => {
  assert.deepEqual(answer(timerJob, command({ kind: "setJobDuedate" })), ["unsupported", "job-due-null"]);
  assert.deepEqual(answer(timerJob, command({ kind: "setJobDuedate", dueMs: 5000 })), ["unsupported", "job-due-date"]);
  assert.deepEqual(answer(timerJob, command({ kind: "setJobDuedate", dueMs: 5000, cascade: true })), ["unsupported", "job-due-date"]);
  assert.deepEqual(answer(effectJob, command({ kind: "setJobDuedate", dueMs: 5000 })), ["unsupported", "job-due-effect"]);
  assert.deepEqual(answer(plainTask, command({ kind: "setJobDuedate", dueMs: 5000 })), ["rejected", "unknown-job"]);
  assert.deepEqual(answer(timerJob, command({ kind: "setJobDuedate", dueMs: 5000 }, instance)), ["rejected", "command-subject-instance"]);
});

test("an interval cycle's due date without cascade is unsupported for good, since the kernel's successor counts from the moved deadline", () => {
  // A non-interrupting boundary Timer on a cycle repeats; an intermediate one fires once and keeps no recurrence.
  const host = task(activity("T", userWork(), { boundaries: [boundary("B", cycle("R3/PT1M"), { interrupting: false, outgoing: ["fb"] })] }))(base());
  const handlerEnd = end("EB");
  ((handlerEnd["event"] as Json)["payload"] as Json)["incoming"] = ["fb"];
  const cycled = withFlows({ ...host, elements: [...(host["elements"] as Json[]), handlerEnd] }, flow("fb", "B", "EB"));
  const timer = { occurrence: { ...occurrence, elementId: "B" } };
  assert.deepEqual(answer(cycled, command({ kind: "setJobDuedate", dueMs: 5000 }, timer)), ["unsupported", "job-due-cascade"]);
  assert.deepEqual(answer(cycled, command({ kind: "setJobDuedate", dueMs: 5000, cascade: true }, timer)), ["unsupported", "job-due-date"]);
});

test("recalculating a due date applies to a Timer alone: from its creation unsupported for good, otherwise until stage G", () => {
  assert.deepEqual(answer(timerJob, command({ kind: "recalculateJobDuedate" })), ["unsupported", "job-due-recalculate"]);
  assert.deepEqual(answer(timerJob, command({ kind: "recalculateJobDuedate", creationDateBased: true })), ["unsupported", "job-due-creation"]);
  assert.deepEqual(answer(effectJob, command({ kind: "recalculateJobDuedate" })), ["rejected", "job-not-timer"]);
  assert.deepEqual(answer(plainTask, command({ kind: "recalculateJobDuedate" })), ["rejected", "unknown-job"]);
});

test("deleting a job is unsupported for every job kind; an occurrence no job holds is rejected", () => {
  for (const program of [timerJob, effectJob]) assert.deepEqual(answer(program, command({ kind: "deleteJob" })), ["unsupported", "job-delete"]);
  assert.deepEqual(answer(plainTask, command({ kind: "deleteJob" })), ["rejected", "unknown-job"]);
});

test("creating or resolving an incident by hand is unsupported, after its occurrence or incident is found", () => {
  const created = { kind: "createIncident", incidentType: "custom", configuration: "c", message: "m" };
  assert.deepEqual(answer(plainTask, command(created)), ["unsupported", "incident-create"]);
  assert.deepEqual(answer(plainTask, command(created, instance)), ["unsupported", "incident-create-instance"]);
  assert.deepEqual(answer(plainTask, command(created, { occurrence: { ...occurrence, activation: 2 } })), ["rejected", "unknown-occurrence"]);
  assert.deepEqual(answer(plainTask, command({ kind: "resolveIncident", generation: 1 })), ["rejected", "unknown-incident"]);
  const failing = withOptions(effectJob, { technicalFailure: "incident" });
  const fail = { kind: "effectResult", commandId: "f", occurrence, outcome: { kind: "technicalFailure" } };
  assert.deepEqual(answer(failing, fail, fail, fail, command({ kind: "resolveIncident", generation: 1 })), ["unsupported", "incident-resolve"]);
});

const plan: Json = {
  kind: "migrate", source: { key: "P", version: 1 }, target: { key: "P", version: 2, tenant: "t" },
  instructions: [{ sourceElementId: "T", targetElementId: "T2" }, { sourceElementId: "B", targetElementId: "B", updateEventTrigger: true }],
  variables: values, skipCustomListeners: true, skipIoMappings: true,
};

test("migrating an instance is unsupported whatever its plan; an occurrence is no subject of it (R-N5)", () => {
  for (const action of [{ kind: "migrate", source: { key: "P" }, target: { key: "P" }, instructions: [] }, plan]) {
    assert.deepEqual(outcomes(plainTask, command(action, { processInstanceId: "I" })),
      [["committed", null], ["unsupported", "instance-migration"]]);
    assert.deepEqual(outcomes(plainTask, command(action)), [["committed", null], ["rejected", "command-subject-occurrence"]]);
  }
});

test("a migration plan is read strictly", () => {
  const migrate = (action: Json): string => refusal(command(action, { processInstanceId: "I" }));
  assert.equal(migrate(plan), "accepted");
  assert.equal(migrate({ kind: "migrate", source: { key: "P" }, instructions: [] }), "codec.missingField");
  assert.equal(migrate({ ...plan, target: { key: "P", id: "x" } }), "codec.unknownField");
  assert.equal(migrate({ ...plan, instructions: [{ sourceElementId: "T" }] }), "codec.missingField");
  assert.equal(migrate({ ...plan, instructions: [{ sourceElementId: "T", targetElementId: "T", updateEventTrigger: "yes" }] }),
    "codec.malformed");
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

test("an operator's job and incident operations are read strictly", () => {
  assert.equal(refusal(command({ kind: "setJobDuedate", dueMs: 1, cascade: true })), "accepted");
  assert.equal(refusal(command({ kind: "setJobDuedate", dueMs: -1 })), "codec.malformed");
  assert.equal(refusal(command({ kind: "deleteJob", cascade: true })), "codec.unknownField");
  assert.equal(refusal(command({ kind: "createIncident" })), "codec.missingField");
  assert.equal(refusal(command({ kind: "resolveIncident" })), "codec.missingField");
});
