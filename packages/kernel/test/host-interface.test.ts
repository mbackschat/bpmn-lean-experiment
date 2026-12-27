/**
 * The host interface a platform builds on: a Timer start offers its resolved schedule, a Message start its channel and
 * literal name, a correlated catch publishes its channel, element and criteria, and an incident command names the
 * generation it resolves.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  admit,
  decodeProgram,
  definitionCapabilities,
  hostRequirements,
  hostViewJson,
  publishedNames,
  publishedReferences,
  refusesSignalVariables,
  rootStarts,
  step,
  stimulusFromJson,
  valuesOf,
} from "./lean-paired.ts";

import {
  activity,
  compensationTrigger,
  eventEnvelope,
  gateway,
  withEventEnvelope,
  elementId,
  append,
  base,
  boundary,
  callWork,
  catchEvent,
  channel,
  computed,
  condition,
  criterion,
  cycle,
  date,
  definitionRef,
  duration,
  end,
  eventSubProcess,
  flow,
  loop,
  message,
  model,
  qName,
  receiveWork,
  replace,
  scope,
  scriptWork,
  serviceWork,
  signal,
  signalThrow,
  start,
  task,
  text,
  throwing,
  userWork,
  variable,
  withEventSubProcessStart,
  withFlows,
  withOptions,
  wired,
  type Json,
} from "./admission-refusal-support.ts";
import { chain, compensateAll, handlerScope, userTask } from "./compensation-support.ts";

function admitted(json: Json): Program {
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

function run(program: Program, state: State | null, stimulus: Json): Outcome {
  const input = stimulusFromJson(stimulus);
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  return step(program, state, input.value[1]);
}

function committed(outcome: Outcome): State {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const string = (value: string): Json => ({ kind: "string", value });
const begin = (variables: Json[] = []): Json => ({ kind: "start", commandId: "start", instanceId: "Instance_1", variables });

type Requirements = ReturnType<typeof hostRequirements>;

const serves = (served: Partial<Requirements>, maxConcurrentWaits: number | null): Requirements =>
  ({ timers: false, messages: false, effects: false, userTasks: false, calls: false, requests: false, ...served, maxConcurrentWaits });

test("a program without a subscription or waiting work opens no wait, and one whose waits are Signal or Conditional bounds none", () => {
  assert.deepEqual(hostRequirements(admitted(base())), serves({}, 0));
  for (const trigger of [signal(), condition()]) {
    const waiting = admitted(replace(base(), "T", catchEvent("T", trigger)));
    assert.deepEqual(hostRequirements(waiting), serves({}, null));
    const started = withOptions(replace(base(), "S", start("S", trigger)), { conditionalStart: "submittedContext" });
    assert.deepEqual(hostRequirements(admitted(started)), serves({}, null));
  }
});

test("each waiting kind asks the host for exactly the service that serves it and leaves concurrent waits unbounded", () => {
  const waitingOn = (element: Json, carried: Json = base()): Requirements => hostRequirements(admitted(replace(carried, "T", element)));
  // The called process `Called` carries a start, one Manual Task and an End, so the call is the program's only wait.
  const called = { ...withFlows(append(base(), start("CS"), activity("CT", "manual", { incoming: [], outgoing: [] }), end("CE")),
    flow("cs", "CS", "CT"), flow("ce", "CT", "CE")),
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] };
  assert.deepEqual(waitingOn(catchEvent("T", duration("PT1M"))), serves({ timers: true }, null));
  assert.deepEqual(waitingOn(catchEvent("T", message(channel()))), serves({ messages: true }, null));
  assert.deepEqual(waitingOn(activity("T", receiveWork(channel()))), serves({ messages: true }, null));
  assert.deepEqual(waitingOn(activity("T", serviceWork())), serves({ effects: true }, null));
  assert.deepEqual(waitingOn(activity("T", userWork())), serves({ userTasks: true }, null));
  assert.deepEqual(waitingOn(activity("T", callWork()), called), serves({ calls: true }, null));
});

test("a Script the host evaluates is a wait like any other, though no service of the deployment's serves it", () => {
  const decoded = decodeProgram(wired(replace(base(), "T", activity("T", scriptWork()))));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.deepEqual(hostRequirements(decoded.value), serves({}, null));
});

test("an execution listener anywhere asks the host inside the transaction, so the program needs its request loop", () => {
  // Every listener implementation asks (`runAt`); the Temporal host has no loop for it until PLAN:H3 (R-67, audit F4).
  const listener: Json = { event: "end", implementation: { handler: { payload: { family: "delegateExpression", text: "${audit}", delegateRoot: "audit", fields: [] } } } };
  const requests = (json: Json): boolean => {
    const decoded = decodeProgram(wired(json));
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    return hostRequirements(decoded.value).requests;
  };
  assert.equal(requests(base()), false);
  assert.equal(requests({ ...base(), listeners: [listener] }), true);
  assert.equal(requests(replace(base(), "T", activity("T", "manual", { listeners: [listener] }))), true);
  assert.equal(requests({ ...base(), flows: (base().flows as Json[]).map((entry) => ({ ...entry, listeners: [listener] })) }), true);
  const guarded = boundary("B", duration("PT1M"), { envelope: { ...(boundary("B", duration("PT1M")).envelope as Json), listeners: [listener] } });
  assert.equal(requests(replace(base(), "T", activity("T", "manual", { boundaries: [guarded] }))), true);
});

test("a bound Message throw needs the host to serve effects, as a Service Task does, and an unbound one does not", () => {
  const throwing = (binding: Json | null): Program => admitted(withOptions(
    replace(base(), "E", end("E", { message: { payload: { binding, messageRef: null, operationRef: null, keyed: false, delegateRoot: null, fields: [], payload: [], implementation: null, resultVariable: null, properties: [], connector: null } } })),
    { messageThrowForms: "cibForms" }));
  assert.deepEqual(hostRequirements(throwing({ protocol: "urn:p", operation: "urn:send" })), serves({ effects: true }, null));
  assert.deepEqual(hostRequirements(throwing(null)), serves({}, 0));
});

test("an asynchronous continuation needs the host's timers wherever its job stands, and the same element without its mark does not", () => {
  const plain = { asyncBefore: false, asyncAfter: false };
  const timers = (json: Json): boolean => {
    const decoded = decodeProgram(wired(json));
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    const requirements = hostRequirements(decoded.value);
    if (requirements.timers) assert.equal(requirements.maxConcurrentWaits, null);
    return requirements.timers;
  };
  const inCalled = (env: Json): Json => ({ ...withFlows(append(replace(base(), "T", activity("T", callWork())), start("CS"), activity("CT", "manual", env), end("CE")),
    flow("cs", "CS", "CT"), flow("ce", "CT", "CE")),
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] });
  const scoped = (kind: Json | string) => (env: Json): Json => append(base(), scope("P", kind, {}, env));
  const reached = (id: string, json: Json): Json => withFlows(json, flow("reach", "T", id));
  const evented = (element: Json) => (env: Json): Json => replace(base(), elementId(element), withEventEnvelope(element, env));
  const sites: Readonly<Record<string, readonly [(env: Json) => Json, readonly ("asyncBefore" | "asyncAfter")[]]>> = {
    "an Activity": [(env) => replace(base(), "T", activity("T", "manual", env)), ["asyncBefore", "asyncAfter"]],
    "a called definition's Activity": [inCalled, ["asyncBefore", "asyncAfter"]],
    "a loop's instances": [(env) => replace(base(), "T", activity("T", "manual", { multiInstance: loop(env) })), ["asyncBefore", "asyncAfter"]],
    "a Service Task": [(env) => replace(base(), "T", activity("T", serviceWork(), env)), ["asyncAfter"]],
    "a boundary Event": [(env) => replace(base(), "T", activity("T", "manual", { boundaries: [
      boundary("B", signal(), { envelope: { ...(boundary("B", signal()).envelope as Json), ...env } })] })), ["asyncAfter"]],
    "a Gateway": [(env) => reached("G", append(base(), gateway("G", "parallel", { envelope: eventEnvelope(env) }))), ["asyncBefore", "asyncAfter"]],
    "a catch Event": [evented(catchEvent("T", signal())), ["asyncBefore", "asyncAfter"]],
    "an End Event": [evented(end("E")), ["asyncBefore", "asyncAfter"]],
    "a start Event": [evented(start("S")), ["asyncBefore", "asyncAfter"]],
    "a Sub-Process": [(env) => reached("P", scoped("embedded")(env)), ["asyncBefore", "asyncAfter"]],
    "an Event Sub-Process": [scoped(eventSubProcess(signal(), true)), ["asyncBefore"]],
    "a Compensation Event Sub-Process": [scoped(eventSubProcess(compensationTrigger, true)), ["asyncBefore"]],
  };
  for (const [site, [program, marks]] of Object.entries(sites)) {
    assert.equal(timers(program(plain)), false, site);
    for (const mark of marks) assert.equal(timers(program({ ...plain, [mark]: true })), true, `${site}, ${mark}`);
  }
});

test("a compensation handler's inert marks ask for no timers and keep their job definitions, while a job inside it does", () => {
  // CIB-LIM-0042: CIB begins and ends a handler without asking its marks, so no job ever waits there.
  const compensated = (env: Json, ...inside: Json[]): Program => admitted(withOptions(append(
    replace(base(), "T", activity("T", userWork(), { compensationHandlers: ["H"] })),
    inside.length === 0 ? activity("H", "manual", { incoming: [], outgoing: [], forCompensation: true, ...env })
      : scope("H", "embedded", {}, { incoming: [], outgoing: [], forCompensation: true, ...env }), ...inside), { branchSchedule: "declarationDepthFirst" }));
  const jobs = (program: Program): unknown => (definitionCapabilities(program) as Json)["jobDefinitions"];
  for (const [marks, kinds] of [[{}, []], [{ asyncBefore: true }, ["asyncBefore"]], [{ asyncAfter: true }, ["asyncAfter"]]] as const) {
    const program = compensated(marks);
    assert.deepEqual(hostRequirements(program), serves({ userTasks: true }, null), JSON.stringify(marks));
    assert.deepEqual(jobs(program), kinds.map((kind) => ({ elementId: "H", subject: "element", kind })));
  }
  const inner = (env: Json): Json => activity("C", "manual", { incoming: [], outgoing: [], ...env }, "H");
  assert.deepEqual([{}, { asyncAfter: true }].map((env) => hostRequirements(compensated({ asyncAfter: true }, inner(env))).timers), [false, true]);
});

/** The jobs waiting in `state`, each by its element, activation and role, with the input that ends it. */
const jobWaits = (program: Program, state: State): Json[] => ((hostViewJson(program, state) as Json).openWaits as Json[])
  .filter(({ ends }) => (ends as Json).input === "timerFire").map(({ id }) => id as Json);

/** The jobs waiting after `stimuli`, and the state after the first of them fired at 0. */
function firedJob(program: Program, ...stimuli: Json[]): readonly [Json[], State] {
  let state: State | null = null;
  for (const [index, stimulus] of stimuli.entries()) state = committed(run(program, state, { commandId: `c${index}`, ...stimulus }));
  assert.ok(state !== null);
  const waits = jobWaits(program, state);
  assert.equal(waits.length, 1, JSON.stringify(waits));
  return [waits, committed(run(program, state, { kind: "timerFire", commandId: "fired", logicalTimeMs: 0, occurrence: { processInstanceId: "Instance_1", ...waits[0] } }))];
}

test("an Event Sub-Process marked for compensation stands its asyncBefore job at its firing, so it needs the host's timers", () => {
  // Nothing compensates it: its Message start fires it, whatever its `isForCompensation` says.
  const order = message({ messageRef: "M", name: text("M") });
  const fired = (env: Json): Program => admitted(withOptions(withFlows(append(replace(base(), "T", activity("T", userWork())),
    scope("H", eventSubProcess(order, true), {}, { incoming: [], outgoing: [], ...env }), start("HS", order, [], "H"), activity("HT", userWork(), {}, "H"), end("HE", "none", "H")),
  flow("h1", "HS", "HT"), flow("h2", "HT", "HE")), { branchSchedule: "declarationDepthFirst", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" }));
  const deliver: Json = { kind: "deliver", occurrence: { processInstanceId: "Instance_1", elementId: "HS", activation: 1 },
    trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } }, variables: [] };
  for (const forCompensation of [false, true]) {
    const program = fired({ asyncBefore: true, forCompensation });
    const [waits, after] = firedJob(program, begin(), deliver);
    assert.deepEqual(waits.map(({ elementId, role }) => [elementId, role]), [["H", "job"]]);
    assert.deepEqual(valuesOf(after.openItems).map(({ element }) => element), ["HT"]);
    assert.equal(hostRequirements(program).timers, true, `forCompensation ${forCompensation}`);
    assert.equal(hostRequirements(fired({ forCompensation })).timers, false);
  }
});

test("a looping Sub-Process handler stands its instances' jobs, so it needs the host's timers", () => {
  const looping = (env: Json): Program => {
    const part = handlerScope("H", []);
    const [handler, ...inside] = part.elements as [Json, ...Json[]];
    const { header, payload } = handler.scope as { header: Json; payload: Json };
    const json = chain([userTask("A", "H")], compensateAll, { ...part, elements: [
      { scope: { header, payload: { ...payload, envelope: { ...(payload.envelope as Json), multiInstance: loop({ outputDataItem: null, ...env }) } } } }, ...inside] },
    { branchSchedule: "declarationDepthFirst" });
    return admitted({ ...json, variables: ["items", "item", "result"] });
  };
  const items = begin([{ name: "items", value: { kind: "stringList", value: ["a"] } }]);
  const complete: Json = { kind: "command", occurrence: { processInstanceId: "Instance_1", elementId: "A", activation: 1 }, action: { kind: "completeUserTask", values: [] } };
  for (const [mark, role] of [["asyncBefore", undefined], ["asyncAfter", "job"]] as const) {
    const program = looping({ [mark]: true });
    const [waits, after] = firedJob(program, items, complete);
    assert.deepEqual(waits.map(({ elementId, role: read }) => [elementId, read]), [["H", role]], mark);
    assert.equal(after.status, "completed", mark);
    assert.equal(hostRequirements(program).timers, true, mark);
  }
  assert.equal(hostRequirements(looping({})).timers, false);
});

test("a retry cycle needs the host's timers exactly where the runtime reads one that delays an effect's next run", () => {
  const timers = (env: Json, options: Json = {}): boolean => {
    const decoded = decodeProgram(wired(withOptions(replace(base(), "T", activity("T", serviceWork(), env)), { technicalFailure: "incident", ...options })));
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    return hostRequirements(decoded.value).timers;
  };
  const marked = { asyncBefore: true };
  const cycled = { retryCycles: [text("R3/PT1M")] };
  const delaying = { defaultRetryCycle: "R3/PT1M" };
  assert.deepEqual([timers({ ...marked, ...cycled }), timers(marked), timers({ ...marked, retryCycles: [text("")] }), timers(cycled)],
    [true, false, false, false], "a cycle counts under an asynchronous mark only");
  assert.deepEqual([timers(marked, delaying), timers({}, delaying), timers({ ...marked, retryCycles: [text("")] }, delaying)], [true, false, true]);
  assert.equal(timers(marked, { defaultRetryCycle: "" }), false, "an empty default leaves the standard strategy, which delays nothing");
  assert.equal(timers({ ...marked, ...cycled }, { technicalFailure: "hostFailure" }), false, "a failure the kernel does not take starts no next run");
  // A loop's effects are its instances', whose cycle is the loop's own; the element's is its body's.
  const looping = (env: Json, over: Json = {}): Json => ({ multiInstance: loop({ outputDataItem: null, ...env }), ...over });
  assert.deepEqual([timers(looping({ ...marked, ...cycled })), timers(looping(marked)), timers(looping(marked, cycled)), timers(looping(cycled))],
    [true, false, false, false]);
  assert.deepEqual([timers(looping(marked), delaying), timers(looping({}), delaying)], [true, false], "a marked loop without a cycle takes the default");
});

test("a Timer start offers the duration the kernel resolves from its schedule", () => {
  const program = admitted(replace(base(), "S", start("S", duration("PT1M30S"))));
  assert.deepEqual(definitionCapabilities(program), {
    starts: [{ startEventId: "S", trigger: { kind: "timer" }, schedule: { durationMs: 90_000 } }],
    correlatedChannels: [],
    jobDefinitions: [{ elementId: "S", subject: "element", kind: "timer" }],
    relations: program.options.relations,
  });
});

/** The capabilities of the base program with its start replaced by `trigger`, which admission refuses with `refusal`. */
function refusedStarts(trigger: Json, refusal: string): Json {
  const decoded = decodeProgram(wired(replace(base(), "S", start("S", trigger))));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), refusal, "admission refuses the form first");
  return definitionCapabilities(decoded.value) as Json;
}

test("a Timer start offers the instant of a literal date, the period of a cycle and the text of a literal Cron expression", () => {
  const offered = (trigger: Json): Json =>
    (definitionCapabilities(admitted(replace(base(), "S", start("S", trigger)))) as Json).starts as Json;
  const timer = (schedule: Json): Json[] => [{ startEventId: "S", trigger: { kind: "timer" }, schedule }];
  assert.deepEqual(offered(date("2026-11-09T10:00:00Z")), timer({ instantMs: Date.parse("2026-11-09T10:00:00Z") }));
  assert.deepEqual(offered(cycle("R3/PT1H")), timer({ cycle: { periodMs: 3_600_000, repetitions: 3 } }));
  assert.deepEqual(offered(cycle("0 0 12 * * ?", "cron")), timer({ cron: "0 0 12 * * ?" }));
});

test("a Timer start whose schedule is an expression is not offered", () => {
  const dynamic = { timer: { payload: { schedule: { duration: { value: computed(variable("delay")) } }, exclusive: null } } };
  assert.deepEqual(refusedStarts(dynamic, "timer.duration").starts, []);
});

test("a Message start offers its channel and its literal Message name", () => {
  const program = admitted(replace(base(), "S", start("S", message(channel()))));
  assert.deepEqual((definitionCapabilities(program) as Json).starts, [{
    startEventId: "S",
    trigger: {
      kind: "message",
      channel: { kind: "operationMessage", interfaceId: "I", interfaceOperationId: "O", messageId: "M" },
      messageName: "M",
    },
  }]);
});

test("a Signal and a Conditional start offer their trigger kind, a none start the kind none", () => {
  const offered = (trigger: Json | null): Json => (definitionCapabilities(admitted(withOptions(
    replace(base(), "S", start("S", trigger)), { conditionalStart: "submittedContext" }))) as Json).starts as Json;
  assert.deepEqual(offered(signal()), [{ startEventId: "S", trigger: { kind: "signal" } }]);
  assert.deepEqual(offered(condition()), [{ startEventId: "S", trigger: { kind: "condition" } }]);
  assert.deepEqual(offered(null), [{ startEventId: "S", trigger: { kind: "none" } }]);
});

const correlatedCatch = catchEvent("T", message({ ...channel(), correlation: [criterion("OrderKey", variable("orderId"))] }));
const correlatedProgram = (): Program => admitted({ ...replace(base(), "T", correlatedCatch), variables: ["orderId"] });

test("a correlated catch publishes its channel, its element and the criteria the kernel evaluates", () => {
  const program = correlatedProgram();
  assert.deepEqual(definitionCapabilities(program), {
    starts: [{ startEventId: "S", trigger: { kind: "none" } }],
    correlatedChannels: [{
      channel: { kind: "operationMessage", interfaceId: "I", interfaceOperationId: "O", messageId: "M" },
      catches: [{ elementId: "T", criteria: [{ key: "OrderKey", value: { variable: { name: "orderId" } } }] }],
    }],
    jobDefinitions: [],
    relations: program.options.relations,
  });
});

test("the host view names each open Message and Signal wait's address, which the population ingress registers", () => {
  const signalProgram = admitted(replace(base(), "T", catchEvent("T", signal())));
  const signalState = committed(run(signalProgram, null, begin()));
  assert.deepEqual((hostViewJson(signalProgram, signalState) as Json).addresses, [{
    occurrence: { processInstanceId: "Instance_1", elementId: "T", activation: 1 },
    signal: { signalRef: { id: "Sig" } },
  }]);
  const messageProgram = admitted(replace(base(), "T", catchEvent("T", message(channel()))));
  const messageState = committed(run(messageProgram, null, begin()));
  assert.deepEqual((hostViewJson(messageProgram, messageState) as Json).addresses, [{
    occurrence: { processInstanceId: "Instance_1", elementId: "T", activation: 1 },
    message: { channel: { kind: "operationMessage", interfaceId: "I", interfaceOperationId: "O", messageId: "M" } },
  }]);
  const plain = admitted(base());
  assert.equal((hostViewJson(plain, committed(run(plain, null, begin()))) as Json).addresses, undefined);
});

test("rootStarts pairs each root start's public identifier with its own, which a population start input names", () => {
  const program = admitted(replace(base(), "S", start("S", signal())));
  assert.deepEqual(rootStarts(program), [["S", "S"]]);
  assert.deepEqual(rootStarts(admitted(base())), [["S", "S"]]);
});

// One program per profile: a Message catch, a namespaced and an evaluated Signal catch, and a Signal throw.
const namedSignals = (signalNames: "addresses" | "identifier"): Program => {
  const namespaced = { signal: { payload: { signalRef: qName("Ns", "urn:signals"), name: text("N") } } };
  const evaluated = { signal: { payload: { signalRef: qName("Late"), name: computed(variable("x")) } } };
  const catches = signalNames === "addresses" ? [catchEvent("C", namespaced), catchEvent("D", evaluated)] : [catchEvent("C", namespaced), catchEvent("D", { signal: { payload: { signalRef: qName("Late"), name: null } } })];
  return admitted(withOptions(model([
    start("S"), ...catches, catchEvent("M", message(channel())), throwing("X", signalThrow), end("E"),
  ], [flow("f1", "S", "C"), flow("f2", "C", "D"), flow("f3", "D", "M"), flow("f4", "M", "X"), flow("f5", "X", "E")])(base()),
  { signalNames, evaluator: "juel", branchSchedule: "declarationDepthFirst", signalPayload: "variables" }));
};

test("publishedReferences lists the Message channel and Signal identifiers the program's subscriptions and throws publish", () => {
  assert.deepEqual(publishedReferences(namedSignals("addresses")), ["Ns", "Late", "M", "I", "O", "Sig"]);
});

test("publishedNames lists literal Message names and, under addresses, literal Signal names but no namespace", () => {
  // The evaluated name is absent: it is bounded where it is evaluated.
  assert.deepEqual(publishedNames(namedSignals("addresses")), ["N", "M", "S"]);
});

test("publishedNames lists a Signal reference's namespace under identifier, where the qualified address publishes it, and no Signal name", () => {
  assert.deepEqual(publishedNames(namedSignals("identifier")), ["urn:signals", "M"]);
});

test("an instance refuses Signal variables exactly when its program carries no Signal payload", () => {
  assert.equal(refusesSignalVariables(admitted(withOptions(base(), { signalPayload: "none" }))), true);
  assert.equal(refusesSignalVariables(admitted(withOptions(base(), { signalPayload: "variables", evaluator: "juel" }))), false);
});

test("an incident command naming another generation than the open incident's is rejected as stale", () => {
  const program = admitted(withOptions(replace(base(), "T", activity("T", serviceWork())),
    { technicalFailure: "incident", incidentProcessCancellation: true }));
  const occurrence = { processInstanceId: "Instance_1", elementId: "T", activation: 1 };
  // The effect's job runs three times before its incident opens.
  const failure: Json = { kind: "effectResult", commandId: "fail", occurrence, outcome: { kind: "technicalFailure" } };
  const failed = [1, 2, 3].reduce((state) => committed(run(program, state, failure)), committed(run(program, null, begin())));
  const command = (kind: string, generation: number): Json => ({ kind: "command", commandId: kind, occurrence, action: { kind, generation } });
  for (const kind of ["retryIncident", "cancelIncidentProcess"]) {
    const stale = run(program, failed, command(kind, 2));
    assert.ok(!stale.ok);
    assert.deepEqual(stale.failure, { tag: "rejected", code: "incident-generation-stale" });
  }
  committed(run(program, failed, command("retryIncident", 1)));
  committed(run(program, failed, command("cancelIncidentProcess", 1)));
});

test("a looping element's asyncBefore job definition is its Multi-Instance body's", () => {
  const program = admitted(task(activity("T", userWork(), { asyncBefore: true, multiInstance: loop() }))(base()));
  assert.deepEqual((definitionCapabilities(program) as Json).jobDefinitions, [
    { elementId: "T", subject: "multiInstanceBody", kind: "asyncBefore" },
  ]);
});

test("an Event Sub-Process's Timer start publishes one job definition, under its start Event, as CIB's names it", () => {
  // BpmnParse.java:3483 sets the start Event as the Timer declaration's activity, which JobDefinitionEntity.java:75 keys by.
  const program = admitted(withEventSubProcessStart(append(task(activity("T", userWork()))(base()),
    scope("K", eventSubProcess(duration("PT1M"), false))), "K"));
  assert.deepEqual((definitionCapabilities(program) as Json).jobDefinitions, [{ elementId: "KS", subject: "element", kind: "timer" }]);
});

test("a definition publishes a job definition per asynchronous mark the kernel stands as a job and per Timer", () => {
  const after = end("E2") as { event: { payload: Json } };
  after.event.payload["incoming"] = ["f3"];
  const program = admitted(withOptions(withFlows(task(activity("T", userWork(), {
    asyncBefore: true, asyncAfter: true, boundaries: [boundary("B", duration("PT1M"), { outgoing: ["f3"] })],
  }))(append(base(), after)), flow("f3", "B", "E2")), { branchSchedule: "declarationDepthFirst" }));
  assert.deepEqual((definitionCapabilities(program) as Json).jobDefinitions, [
    { elementId: "T", subject: "element", kind: "asyncBefore" },
    { elementId: "T", subject: "element", kind: "asyncAfter" },
    { elementId: "B", subject: "element", kind: "timer" },
  ]);
});
