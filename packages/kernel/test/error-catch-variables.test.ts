/**
 * An Error boundary's catch variables under `ErrorCatchVariables.eventScope` (CIB-EXT-0028) and the output mappings of
 * the Sub-Process it interrupts under `ErrorPathOutputs.mapped` (CIB-EXT-0016). CIB sets the catch variables on the
 * host before it destroys the host and runs its output parameters (`BpmnExceptionHandler#propagateError:146-154`), so
 * an output mapping reads the caught values. The host is the Sub-Process `T`, `PS -> PT -> PE`, whose boundary `B`
 * catches `FAIL` into `failMessage` and leads to the User Task `W`; `T` maps the output `reason` from `failMessage`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, rootScope, step, stimulusFromJson, valuesOf, variablesOf } from "./lean-paired.ts";

import {
  activity, append, base, boundary, end, errorTrigger, escalationTrigger, eventSubProcess, externalWork, flow, juel, literalValue, mapping, refusalOf, scope,
  serviceWork, start, task, userWork, variable, withEventSubProcessStart, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const cib = { errorCatchVariables: "eventScope", errorPathOutputs: "mapped", undeclaredWrite: "atInstanceRoot" };

function program(inputs: Json[], outputs: Json[] = [mapping("reason", variable("failMessage"))], over: Json = {}): Json {
  const host = scope("T", "embedded", {}, {
    inputs,
    outputs,
    boundaries: [boundary("B", errorTrigger({ code: "FAIL", messageVariable: "failMessage" }))],
  });
  const json = append(task(host)(base()), start("PS", null, [], "T"), activity("PT", serviceWork(), {}, "T"), end("PE", "none", "T"),
    activity("W", userWork()));
  return withOptions(withFlows(json, flow("pf1", "PS", "PT"), flow("pf2", "PT", "PE"), flow("fb", "B", "W"), flow("fw", "W", "E")),
    { ...cib, ...over });
}

const stimulus = (json: Json) => {
  const decoded = stimulusFromJson({ commandId: "c", ...json });
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value[1];
};

/** Start, fail `PT` with `FAIL` and the message `boom`, and return the root variables by name. */
function rootAfterCatch(json: Json): Record<string, unknown> {
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const started = step(decoded.value, null, stimulus({ kind: "start", instanceId: "I", variables: [] }));
  assert.ok(started.ok, JSON.stringify(started));
  const caught = step(decoded.value, started.value, stimulus({
    kind: "effectResult",
    occurrence: { processInstanceId: "I", elementId: "PT", activation: 1 },
    outcome: { kind: "businessFailure", code: "FAIL", message: "boom", outputs: [] },
  }));
  assert.ok(caught.ok, JSON.stringify(caught));
  assert.deepEqual(valuesOf(caught.value.openItems).map((item) => item.element), ["W"]);
  return Object.fromEntries(variablesOf(caught.value.variables).flatMap(([, entries]) => entries));
}

const boom = { tag: "string", value: "boom" };

test("the interrupted host's output mapping reads the caught message", () => {
  assert.deepEqual(rootAfterCatch(program([])), { failMessage: boom, reason: boom });
});

test("the catch variable updates the host's same-named local, which the host's output mapping then reads", () => {
  const local = [mapping("failMessage", literalValue({ kind: "string", value: "initial" }))];
  assert.deepEqual(rootAfterCatch(program(local)), { reason: boom });
});

// CIB sets the caught value with `setVariable` on the host's execution (`BpmnExceptionHandler.java:148-152`), so it
// reaches the root unless the host holds a local of its name, and the first output's write of that name replaces it
// before the second output reads it (CIB-EXT-0031).
const chainedOverCaught = [mapping("failMessage", literalValue({ kind: "string", value: "mapped" })), mapping("reason", variable("failMessage"))];
const mapped = { tag: "string", value: "mapped" };

test("under the CIB output context a later output reads an earlier one's write of the caught name", () => {
  assert.deepEqual(rootAfterCatch(program([], chainedOverCaught, { outputContext: "activityScope" })), { failMessage: mapped, reason: mapped });
});

test("a caught value the host holds as a local shadows an earlier output's write", () => {
  const local = [mapping("failMessage", literalValue({ kind: "string", value: "initial" }))];
  assert.deepEqual(rootAfterCatch(program(local, chainedOverCaught, { outputContext: "activityScope" })), { failMessage: mapped, reason: boom });
});

// A Service Task host leaves only once its boundary catches: CIB sets the catch variable on the task's execution and
// then runs its output parameters as `deleteCascade` destroys it (`BpmnExceptionHandler.java:146-154`,
// `PvmAtomicOperationCancelActivity.java:60`, `ExecutionEntity.java:521-525`).
function serviceHost(inputs: Json[], outputs: Json[]): Json {
  const host = activity("T", serviceWork(), {
    inputs, outputs, boundaries: [boundary("B", errorTrigger({ code: "FAIL", codeVariable: "code" }))],
  });
  return withOptions(withFlows(append(task(host)(base()), activity("W", userWork())), flow("fb", "B", "W"), flow("fw", "W", "E")),
    { ...cib, outputContext: "activityScope" });
}

/** Start, fail `T` with `FAIL`, and return the root variables by name, or the failure. */
function rootAfterTaskCatch(json: Json): unknown {
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const started = step(decoded.value, null, stimulus({ kind: "start", instanceId: "I", variables: [] }));
  assert.ok(started.ok, JSON.stringify(started));
  const caught = step(decoded.value, started.value, stimulus({
    kind: "effectResult",
    occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
    outcome: { kind: "businessFailure", code: "FAIL", message: "boom", outputs: [] },
  }));
  return caught.ok ? Object.fromEntries(variablesOf(caught.value.variables).flatMap(([, entries]) => entries)) : caught.failure;
}

const fail = { tag: "string", value: "FAIL" };

test("a task host's output named like its catch variable is written after it", () => {
  const outputs = [mapping("code", literalValue({ kind: "string", value: "mapped" })), mapping("seen", variable("code"))];
  assert.deepEqual(rootAfterTaskCatch(serviceHost([], outputs)), { code: mapped, seen: mapped });
});

test("a task host's output reads its catch variable", () => {
  assert.deepEqual(rootAfterTaskCatch(serviceHost([], [mapping("seen", variable("code"))])), { code: fail, seen: fail });
});

test("a catch variable a task host holds as a local updates that local, which ends with the task", () => {
  const local = [mapping("code", literalValue({ kind: "string", value: "inner" }))];
  assert.deepEqual(rootAfterTaskCatch(serviceHost(local, [mapping("seen", variable("code"))])), { seen: fail });
});

// The task's frame holds the values its handler reported as locals (CIB-EXT-0015), so CIB's `setVariable` of a caught
// code or message meets the reported value of its name there, replaces it and leaves with the task: the outputs read the
// caught value, and the process keeps what it held (`BpmnExceptionHandler.java:146-154`,
// `AbstractVariableScope.java:327-346`; CIB-EXT-0028). `Lost` is the definition of an external task that holds on `lost`.
const reportOptions = {
  ...cib, outputContext: "activityScope", localValues: "activityLocals", evaluator: "juel", technicalFailure: "incident",
};
const lost = { errorRef: "Lost", code: "FAIL", expression: { variable: { name: "lost" } }, codeVariable: null, messageVariable: null };
const string = (name: string, value: string): Json => ({ name, value: { kind: "string", value } });
const isLost: Json = { name: "lost", value: { kind: "boolean", value: true } };

type Reported = Readonly<{ work?: Json; inputs?: Json[]; outputs?: Json[]; held?: Json[]; outcome: Json }>;

/** Start the task `T`, whose own boundary sets `code` and `text`, with the variables `held`, answer its effect with
 * `outcome`, and return the root scope's variables by name, or the failure. */
function rootAfterReport({ work = serviceWork(), inputs = [], outputs = [], held = [], outcome }: Reported): unknown {
  const host = activity("T", work, {
    inputs, outputs, boundaries: [boundary("B", errorTrigger({ code: "FAIL", codeVariable: "code", messageVariable: "text" }))],
  });
  const json = withFlows(append(task(host)(base()), activity("W", userWork())), flow("fb", "B", "W"), flow("fw", "W", "E"));
  const decoded = decodeProgram(wired(withOptions(json, reportOptions)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const started = step(decoded.value, null, stimulus({ kind: "start", instanceId: "I", variables: held }));
  assert.ok(started.ok, JSON.stringify(started));
  const caught = step(decoded.value, started.value, stimulus({
    kind: "effectResult", occurrence: { processInstanceId: "I", elementId: "T", activation: 1 }, outcome,
  }));
  if (!caught.ok) return caught.failure;
  assert.deepEqual(valuesOf(caught.value.openItems).map((item) => item.element), ["W"]);
  return Object.fromEntries(new Map(variablesOf(caught.value.variables)).get(rootScope) ?? []);
}

const failed = (...outputs: Json[]): Json => ({ kind: "businessFailure", code: "FAIL", message: "boom", outputs });
const seen = mapping("seen", variable("code"));

test("a caught code replaces the value the handler reported under its name, which the task's output reads and the process never gets", () => {
  assert.deepEqual(rootAfterReport({ outputs: [seen], outcome: failed(string("code", "reported")) }), { seen: fail, text: boom });
});

test("a caught message replaces the value the handler reported under its name", () => {
  assert.deepEqual(rootAfterReport({ outputs: [mapping("seen", variable("text"))], outcome: failed(string("text", "reported")) }),
    { code: fail, seen: boom });
});

test("a process variable of the name keeps its value while the caught code replaces the reported one", () => {
  assert.deepEqual(rootAfterReport({ outputs: [seen], held: [string("code", "outer")], outcome: failed(string("code", "reported")) }),
    { code: { tag: "string", value: "outer" }, seen: fail, text: boom });
});

test("an output's write of the name reaches the process while a later output reads the caught code the task holds", () => {
  const outputs = [mapping("code", literalValue({ kind: "string", value: "mapped" })), seen];
  assert.deepEqual(rootAfterReport({ outputs, outcome: failed(string("code", "reported")) }), { code: mapped, seen: fail, text: boom });
});

test("an input parameter and a reported value of the name are one local, which the caught code replaces", () => {
  const inputs = [mapping("code", literalValue({ kind: "string", value: "inner" }))];
  assert.deepEqual(rootAfterReport({ inputs, outputs: [seen], outcome: failed(string("code", "reported")) }), { seen: fail, text: boom });
});

test("a caught code replaces a worker's local of its name when the worker's completion meets an error definition that holds", () => {
  const outcome = { kind: "success", outputs: [isLost], locals: [string("code", "reported")] };
  assert.deepEqual(rootAfterReport({ work: externalWork([lost]), outputs: [seen], outcome }),
    { lost: { tag: "bool", value: true }, seen: fail, text: { tag: "null" } });
});

test("a caught code replaces a worker's local of its name when the worker's failure report meets an error definition that holds", () => {
  const outcome = { kind: "technicalFailure", message: "down", worker: { retries: 2, variables: [isLost], locals: [string("code", "reported")] } };
  assert.deepEqual(rootAfterReport({ work: externalWork([lost]), outputs: [seen], outcome }),
    { lost: { tag: "bool", value: true }, seen: fail, text: { tag: "string", value: "down" } });
});

test("a worker's variable of the name stays at the process when the worker also reports a local of it", () => {
  const outcome = { kind: "success", outputs: [string("code", "variable"), isLost], locals: [string("code", "reported")] };
  assert.deepEqual(rootAfterReport({ work: externalWork([lost]), outputs: [seen], outcome }),
    { code: { tag: "string", value: "variable" }, lost: { tag: "bool", value: true }, seen: fail, text: { tag: "null" } });
});

test("a worker's variable of the name is replaced at the process, where no local of the task hides it", () => {
  const outcome = { kind: "success", outputs: [string("code", "variable"), isLost], locals: [] };
  assert.deepEqual(rootAfterReport({ work: externalWork([lost]), outputs: [seen], outcome }),
    { code: fail, lost: { tag: "bool", value: true }, seen: fail, text: { tag: "null" } });
});

// An interrupting Error catcher's catch variable meets the Conditional subscriptions only at the catcher's begin, after
// the interrupt or cancel removed the interrupted scope's: CIB sets it at once but delays its dispatch
// (`VariableListenerInvocationListener.java:74-80`), interrupts `T` (`ExecutionEntity.java:575-588`) or cancels it
// (`PvmAtomicOperationCancelActivity.java:37-68`), and dispatches at the catcher's activity start
// (`PvmAtomicOperationActivityStart.java:30-34`). `T`, `TS -> ERR`, ends in the Error End `C`; every Conditional reads
// `${tag}`, Boolean `false` at the start, which the code variable `tag` makes the String `C`. The B2 probe's models.
const tagCondition: Json = { condition: { payload: { condition: variable("tag"), variableName: "tag", variableEvents: [] } } };
const caughtC = (code: boolean): Json => errorTrigger({ code: "C", codeVariable: code ? "tag" : null });
const escalatedC = (code: boolean): Json => escalationTrigger({ code: "C", codeVariable: code ? "tag" : null });

type Catcher = "eventSubProcess" | "errorBoundary" | "escalationSubProcess";
type Reader = "sibling" | "boundary" | "outer";

/** `T` caught by `catcher` and read by the Conditional `reader`: a non-interrupting Event Sub-Process `R` in `T`, an
interrupting boundary `B` on `T`, or one on the Sub-Process `O` around `T`. */
function catchRead(catcher: Catcher, reader: Reader, code: boolean): Json {
  const outer = reader === "outer";
  const escalated = catcher === "escalationSubProcess";
  const caught = escalated ? escalatedC : caughtC;
  const thrown: Json = escalated ? { escalation: { payload: { code: "C" } } } : { error: { payload: { code: "C", message: null } } };
  const parent = outer ? "O" : null;
  const boundaries = [
    ...(catcher === "errorBoundary" ? [boundary("EB", caughtC(code))] : []),
    ...(reader === "boundary" ? [boundary("B", tagCondition)] : []),
  ];
  const elements: Json[] = [
    scope("T", "embedded", {}, { boundaries }, parent), start("TS", null, [], "T"), end("ERR", thrown, "T"),
  ];
  const flows: Json[] = [flow("ts", "TS", "ERR")];
  if (catcher !== "errorBoundary") {
    elements.push(scope("X", eventSubProcess(caught(code), true), {}, {}, "T"), start("XS", caught(code), [], "X"),
      activity("Handle", userWork(), {}, "X"), end("XE", "none", "X"));
    flows.push(flow("x1", "XS", "Handle"), flow("x2", "Handle", "XE"));
  } else {
    elements.push(activity("Handle", userWork()), end("HE"));
    flows.push(flow("h1", "EB", "Handle"), flow("h2", "Handle", "HE"));
  }
  if (reader === "sibling") {
    elements.push(scope("R", eventSubProcess(tagCondition, false), {}, {}, "T"), start("RS", tagCondition, [], "R"), end("RE", "none", "R"));
    flows.push(flow("rs", "RS", "RE"));
  } else {
    elements.push(end("BE"));
    flows.push(flow("b1", "B", "BE"));
  }
  if (outer) {
    elements.push(scope("O", "embedded", {}, { boundaries: [boundary("B", tagCondition)] }), start("OS", null, [], "O"), end("OE", "none", "O"));
    flows.push(flow("o1", "OS", "T"), flow("o2", "T", "OE"));
  }
  const root = outer ? "O" : "T";
  const json = { ...base(), elements: [start("S"), ...elements, end("E")], flows: [flow("f1", "S", root), flow("f2", root, "E"), ...flows] };
  return withOptions(json, { ...cib, localValues: "activityLocals", conditionalRetrigger: "eachWrite", evaluator: "juel", interruptedScopeEnd: "completed" });
}

/** Start an admitted model with `tag` false: the root variables and the open items' elements, or the failure. */
function caughtAtStart(json: Json): unknown {
  assert.equal(refusalOf(json), null);
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const started = step(decoded.value, null, stimulus({
    kind: "start", instanceId: "I", variables: [{ name: "tag", value: { kind: "boolean", value: false } }],
  }));
  if (!started.ok) return started.failure;
  return {
    variables: Object.fromEntries(variablesOf(started.value.variables).flatMap(([, entries]) => entries)),
    open: valuesOf(started.value.openItems).map((item) => item.element).sort(),
  };
}

const caughtCode = { variables: { tag: { tag: "string", value: "C" } }, open: ["Handle"] };
const untouched = (open: string[]) => ({ variables: { tag: { tag: "bool", value: false } }, open });

const labels: Record<Catcher, string> = {
  eventSubProcess: "interrupting Event Sub-Process", errorBoundary: "interrupting Error boundary",
  escalationSubProcess: "interrupting Escalation Event Sub-Process",
};

for (const catcher of ["eventSubProcess", "errorBoundary", "escalationSubProcess"] as const) {
  for (const reader of ["sibling", "boundary"] as const) {
    test(`an ${labels[catcher]} catch's code variable is offered after the interrupt, so the ${reader} Conditional it removed reads none`, () => {
      assert.deepEqual(caughtAtStart(catchRead(catcher, reader, true)), caughtCode);
    });
    test(`without a code variable the ${labels[catcher]} catch leaves the ${reader} Conditional's tag false`, () => {
      assert.deepEqual(caughtAtStart(catchRead(catcher, reader, false)), untouched(["Handle"]));
    });
  }
}

test("a Conditional boundary on a Sub-Process around the interrupted one still reads the caught code and rolls back", () => {
  assert.deepEqual(caughtAtStart(catchRead("eventSubProcess", "outer", true)), { tag: "rolledBack", code: "condition-not-boolean" });
});

test("without a code variable the outer Conditional boundary stays open beside the handler", () => {
  assert.deepEqual(caughtAtStart(catchRead("eventSubProcess", "outer", false)), untouched(["B", "Handle"]));
});

// An Event Sub-Process catching a raise begins carrying the raise's unoffered writes, which a hold would not keep, so
// admission refuses one that may hold (`flow.heldFrame`) under every `localValues`, not only under `activityLocals`
// where its frame already refuses it. The reviewer's witness: `T` throws `C`, the interrupting `X` catches it into `tag`
// and reads `x` through a Data Input Association, and the root's non-interrupting Conditional `R` reads `${tag}`.
function heldCatcher(input: boolean): Json {
  const juelTag: Json = { condition: { payload: { condition: juel({ identifier: { name: "tag" } }), variableName: "tag", variableEvents: [] } } };
  const inputs = input ? [mapping("ix", variable("x"), "dataAssociation")] : [];
  const json = withFlows(append(task(scope("T", "embedded"))(base()), start("TS", null, [], "T"),
    end("ERR", { error: { payload: { code: "C", message: null } } }, "T"),
    scope("X", eventSubProcess(caughtC(true), true), {}, { inputs }, "T"), scope("R", eventSubProcess(juelTag, false))),
  flow("ts", "TS", "ERR"));
  return withOptions({ ...withEventSubProcessStart(json, "X", "R"), variables: ["x", "tag"] }, {
    branchSchedule: "declarationDepthFirst", interruptedScopeEnd: "completed", conditionalRetrigger: "eachWrite", evaluator: "juel",
    errorCatchVariables: "eventScope", localValues: "outputSet",
  });
}

test("an Event Sub-Process catching a raise that may hold for its input is refused under outputSet too", () => {
  assert.equal(refusalOf(heldCatcher(true)), "flow.heldFrame");
});

test("its twin without the input is admitted, and the root's surviving Conditional reads the carried code at its begin", () => {
  assert.deepEqual(caughtAtStart(heldCatcher(false)), { tag: "rolledBack", code: "condition-not-boolean" });
});

/** A Service Task `T` whose own boundary `EB` catches its business Error `C`, `code` naming `tag`, beside a Conditional boundary `B` on `T` reading `tag`. */
function hostCatch(code: boolean): Json {
  const host = activity("T", serviceWork(), { boundaries: [boundary("EB", caughtC(code)), boundary("B", tagCondition)] });
  const json = withFlows(append(task(host)(base()), activity("Handle", userWork()), end("HE"), end("BE")),
    flow("h1", "EB", "Handle"), flow("h2", "Handle", "HE"), flow("b1", "B", "BE"));
  return withOptions(json, { ...cib, localValues: "activityLocals", conditionalRetrigger: "eachWrite", evaluator: "juel" });
}

/** Start `hostCatch`'s model with `tag` false and fail `T` with `C`: the root variables and the open items, or the failure. */
function caughtAtFailure(json: Json): unknown {
  assert.equal(refusalOf(json), null);
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const started = step(decoded.value, null, stimulus({
    kind: "start", instanceId: "I", variables: [{ name: "tag", value: { kind: "boolean", value: false } }],
  }));
  assert.ok(started.ok);
  const failed = step(decoded.value, started.value, stimulus({
    kind: "effectResult",
    occurrence: { processInstanceId: "I", elementId: "T", activation: 1 },
    outcome: { kind: "businessFailure", code: "C", message: "m", outputs: [] },
  }));
  if (!failed.ok) return failed.failure;
  return {
    variables: Object.fromEntries(variablesOf(failed.value.variables).flatMap(([, entries]) => entries)),
    open: valuesOf(failed.value.openItems).map((item) => item.element).sort(),
  };
}

test("a raising Service Task's own Error boundary offers its code variable after the interrupt, so its Conditional boundary reads none", () => {
  assert.deepEqual(caughtAtFailure(hostCatch(true)), caughtCode);
});

test("without a code variable a raising Service Task's own Error boundary leaves its Conditional boundary's tag false", () => {
  assert.deepEqual(caughtAtFailure(hostCatch(false)), untouched(["Handle"]));
});
