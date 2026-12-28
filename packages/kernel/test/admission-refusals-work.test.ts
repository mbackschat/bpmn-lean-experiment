/**
 * Refusal tests of `admission/work.ts`: the work an Activity may carry (a User Task's unread fields, a Service Task's
 * binding, a Receive Task's message, a Call Activity's called process and data) and where the envelope's mappings,
 * Multi-Instance loop and compensation handler may sit. A Send or Script Task has no kernel meaning; a Business Rule
 * Task's decisions are `admission-refusals-decision.test.ts`'s.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, allVariables, append, base, boundary, callWork, condition, continuingBoundaries, duration, elementId, errorTrigger, literalValue, compensationTrigger, computed, criterion, definitionRef, end, eventSubProcess, flow, foreign, form, itemDecl, itemRef, juel, loop,
  mapping, message, qName, receiveWork, refusalOf, refusalTests, ruleWork, scope, scriptWork, sendWork, serviceWork, signal, start, subscription, task, taskProperty, text, userWork, variable,
  withEventSubProcessStart, withFlows, withOptions, withOrigin,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";
import { grades, resource } from "./decision-support.ts";

/** `H`, an unconnected Task that a compensation subject names as its handler. */
const handlerTask = activity("H", "manual", { incoming: [], outgoing: [], forCompensation: true });
const secondHandlerTask = activity("H2", "manual", { incoming: [], outgoing: [], forCompensation: true });

const withTask = (work: Json | string, env: Json = {}) => task(activity("T", work, env));

/** `mutate` under `BranchSchedule.declarationDepthFirst`, the schedule whose admission keeps the in-place positions. */
const depthFirst = (mutate: (program: Json) => Json) => (program: Json): Json =>
  mutate(withOptions(program, { branchSchedule: "declarationDepthFirst" }));

/** `T` becomes an embedded Sub-Process whose Task `C`, with no flow in or out, its implicit start begins. */
const implicitChild = (env: Json) => (program: Json): Json =>
  append(task(scope("T", "embedded"))(program), activity("C", "manual", { incoming: [], outgoing: [], ...env }, "T"));

/** The Task `T` names the compensation handler `H`, whose envelope `env` overrides. */
const compensatedBy = (env: Json) => (program: Json): Json =>
  append(withTask(userWork(), { compensationHandlers: ["H"] })(program),
    activity("H", "manual", { incoming: [], outgoing: [], forCompensation: true, ...env }));

/**
 * `T` becomes an Event Sub-Process on `trigger`, non-interrupting unless `interrupting`, its start `TS` flowing to an End,
 * whose envelope `env` overrides; an interrupting one under `interruptedScopeEnd: completed`, which admits it.
 */
const markedEventSubProcess = (env: Json, trigger: Json = signal(), interrupting = false) => (program: Json): Json => {
  const marked = withEventSubProcessStart(task(scope("T", eventSubProcess(trigger, interrupting), {}, env))(program), "T");
  return interrupting ? withOptions(marked, { interruptedScopeEnd: "completed" }) : marked;
};

/** A looping User Task `T`, the elements its loop `marks` marks and its envelope `env`. */
const loopingTask = (env: Json) => withTask(userWork(), { multiInstance: loop(), ...env });

/**
 * The positions whose mark no job stands for and that need none in place (DC8, `deferredContinuation`): an effect host's
 * `asyncBefore`, its effect's wait standing for the job, and a compensation handler's marks, inert in CIB
 * (CIB-LIM-0042), refused under `orderInvariant` and admitted under the depth-first schedule.
 */
const inPlaceRows: Row[] = [
  ["job.asynchronous.compensationHandler", "a compensation handler marked asyncBefore", compensatedBy({ asyncBefore: true })],
  ["job.asynchronous.compensationHandler", "a compensation handler marked asyncAfter", compensatedBy({ asyncAfter: true })],
  ["job.asynchronous.effectHost", "a Service Task marked asyncBefore", withTask(serviceWork(), { asyncBefore: true })],
  ["job.asynchronous.effectHost", "an effect host its Sub-Process's implicit start begins, marked asyncBefore",
    (program: Json) => append(task(scope("T", "embedded"))(program), activity("C", serviceWork(), { incoming: [], outgoing: [], asyncBefore: true }, "T"))],
  ["job.asynchronous.multiInstanceInstance", "a Service Task loop whose instances are marked asyncBefore",
    withTask(serviceWork(), { multiInstance: loop({ outputDataItem: null, asyncBefore: true }) })],
].map(([code, description, mutate]) => ({
  code: code as string, description: `${description as string} under orderInvariant`, mutate: mutate as (program: Json) => Json,
  control: depthFirst(mutate as (program: Json) => Json),
}));

/**
 * `T` becomes an embedded Sub-Process holding `TS -> C` and `elements`, the first being `C`, which has no outgoing flow,
 * beside `TS -> TE`, since the standards reading needs an End in a level that holds a start (`start.withoutEnd`).
 */
const childOf = (...elements: Json[]) => (program: Json): Json =>
  withFlows(append(task(scope("T", "embedded"))(program), start("TS", null, [], "T"), ...elements, end("TE", "none", "T")),
    flow("ts", "TS", "C"), flow("te", "TS", "TE"));

/** An external task's work on the literal topic `topic`. */
const externalWork = (): Json => {
  const work = serviceWork() as { service: { payload: Json } };
  return { service: { payload: { ...work.service.payload,
    declared: { family: "externalTask", text: "topic", topic: text("topic"), errorDefinitions: [] } } } };
};

/** `C` doing `work` with the envelope `env` and, where marked, `asyncAfter`. */
const unflowed = (work: Json | string, env: Json = {}) => (marked: boolean): Json =>
  activity("C", work, { ...env, ...(marked ? { asyncAfter: true } : {}) }, "T");

/**
 * An `asyncAfter` with no outgoing flow on an element CIB keeps as a scope (`EventSite.keepsScope`): its `finish` job's run destroys
 * the scope's state, which the kernel does not hold, so it is refused under every schedule, each beside its unmarked
 * control. A plain Task's finish job is admitted (`async-finish-job.test.ts`).
 */
const scopedNoOutflow: Array<[string, string, (program: Json) => Json, (program: Json) => Json]> = ([
  ["a Sub-Process", (marked: boolean) => [scope("C", "embedded", {}, marked ? { asyncAfter: true } : {}, "T"),
    activity("CC", "manual", { incoming: [], outgoing: [] }, "C")]],
  ["a boundary Event's host", (marked: boolean) => [unflowed(userWork(), { boundaries: [boundary("CB", duration("PT1S"))] })(marked)]],
  ["a User Task with camunda:inputOutput parameters", (marked: boolean) => [unflowed(userWork(), { inputs: [mapping("x", literalValue({ kind: "string", value: "1" }))] })(marked)]],
  ["a User Task with a property that writes nothing", (marked: boolean) => [unflowed(userWork({ properties: [taskProperty("P")] }))(marked)]],
  ["a Receive Task with a messageRef", (marked: boolean) => [unflowed(receiveWork({ messageRef: "M", name: text("M") }))(marked)]],
  ["a Multi-Instance body", (marked: boolean) => [unflowed(userWork(), { multiInstance: loop() })(marked)]],
] as Array<[string, (marked: boolean) => Json[]]>).map(([what, elements]) => [
  "job.asynchronous.noOutflowScope", `${what} with no outgoing flow marked asyncAfter`,
  (program) => continuingBoundaries(childOf(...elements(true))(program)), (program) => continuingBoundaries(childOf(...elements(false))(program)),
]);

/**
 * The positions whose job would meet the hub (root decision 2026-12-10, CIB-LIM-0139), refused under every schedule,
 * each beside an admitted control: a Multi-Instance body's `asyncBefore` no flow arrives at, an Event Sub-Process's
 * `asyncAfter`, a compensation one's included, the `asyncBefore` of an Error one (R-06, `elementStandsParent`), an implicit start's `asyncBefore` and an `asyncAfter` with no outgoing flow. A
 * loop's instances' `asyncBefore` stands each instance's own job (R-01, `multi-instance-staged-release.test.ts`), and so
 * does their `asyncAfter` (R-04, `multi-instance-after-job.test.ts`).
 */
const hubRows: Array<[string, string, (program: Json) => Json, (program: Json) => Json]> = [
  ["job.asynchronous.multiInstanceBody", "a looping Task its Sub-Process's implicit start begins, its body marked asyncBefore",
    (program) => append(task(scope("T", "embedded"))(program),
      activity("C", userWork(), { incoming: [], outgoing: [], asyncBefore: true, multiInstance: loop() }, "T")),
    loopingTask({ asyncBefore: true })],
  ["job.asynchronous.eventSubProcess", "an Error Event Sub-Process marked asyncBefore",
    markedEventSubProcess({ asyncBefore: true }, errorTrigger(), true), markedEventSubProcess({}, errorTrigger(), true)],
  ["job.asynchronous.eventSubProcess", "an Event Sub-Process marked asyncAfter", markedEventSubProcess({ asyncAfter: true }),
    markedEventSubProcess({})],
  ["job.asynchronous.implicitStart", "a Task its Sub-Process's implicit start begins, marked asyncBefore",
    implicitChild({ asyncBefore: true }), implicitChild({})],
  ...scopedNoOutflow,
];
/**
 * `T` becomes an embedded Sub-Process `TS → TE` whose loop marks its instances `asyncAfter` and which, where `held`, holds
 * the non-interrupting Signal Event Sub-Process `K`. CIB destroys the instance's scope execution, the Event Sub-Process's
 * start subscriptions and Timer jobs with it, only in the instance's job (`PvmAtomicOperationActivityEnd.java:60-62`),
 * while the kernel closes them at the completion.
 */
const instanceAfterHolding = (held: boolean) => (program: Json): Json => {
  const looping = withFlows(append(task(scope("T", "embedded", {}, { multiInstance: loop({ outputDataItem: null, asyncAfter: true }) }))(program),
    start("TS", null, [], "T"), end("TE", "none", "T")), flow("ts", "TS", "TE"));
  return held ? withEventSubProcessStart(append(looping, scope("K", eventSubProcess(signal(), false), {}, {}, "T")), "K") : looping;
};

const everyScheduleRows: Row[] = [
  ...([["job.asynchronous.instanceEventSubProcess",
    "a looping Sub-Process whose instances are marked asyncAfter, holding an Event Sub-Process",
    instanceAfterHolding(true), instanceAfterHolding(false)]] as typeof hubRows).flatMap(([code, description, mutate, control]) => [
    { code, description: `${description} under orderInvariant`, mutate, control },
    { code, description: `${description} under declarationDepthFirst`, mutate: depthFirst(mutate), control: depthFirst(control) },
  ]),
  ...hubRows.flatMap(([code, description, mutate, control]) => [
    { code, description: `${description} under orderInvariant`, mutate, control },
    { code, description: `${description} under declarationDepthFirst`, mutate: depthFirst(mutate), control: depthFirst(control) },
  ]),
  // Under `declarationDepthFirst` the unmarked control is refused too (`work.service.externalOutflows`), so the marked
  // external task stands beside one with a single flow there.
  {
    code: "job.asynchronous.noOutflowScope", description: "an external task with no outgoing flow marked asyncAfter under orderInvariant",
    mutate: childOf(unflowed(externalWork())(true)), control: childOf(unflowed(externalWork())(false)),
  },
  {
    code: "job.asynchronous.noOutflowScope", description: "an external task with no outgoing flow marked asyncAfter under declarationDepthFirst",
    mutate: depthFirst(childOf(unflowed(externalWork())(true))), control: depthFirst(withTask(externalWork(), { asyncAfter: true })),
  },
];

test("an Event Sub-Process a Message, Signal, Conditional or Timer fires stands its asyncBefore under both schedules", () => {
  // R-06 (`elementStandsParent`): its firing interrupts or forks at once and stands its job in the parent, whose run
  // begins it.
  for (const [trigger, interrupting] of [[signal(), false], [message({ messageRef: "M", name: text("M") }), true],
    [condition(), false], [duration("PT5S"), true], [duration("PT5S"), false]] as Array<[Json, boolean]>) {
    assert.equal(refusalOf(markedEventSubProcess({ asyncBefore: true }, trigger, interrupting)(base())), null);
    assert.equal(refusalOf(depthFirst(markedEventSubProcess({ asyncBefore: true }, trigger, interrupting))(base())), null);
  }
});

test("a looping Task whose body is marked asyncBefore is admitted under both schedules: its body's job stands where a flow arrives", () => {
  assert.equal(refusalOf(loopingTask({ asyncBefore: true })(base())), null);
  assert.equal(refusalOf(depthFirst(loopingTask({ asyncBefore: true }))(base())), null);
});

/** `T` becomes an embedded Sub-Process `TS → TE` holding the Compensation Event Sub-Process `K`, whose envelope `env` overrides. */
const compensationEventSubProcess = (env: Json) => (program: Json): Json => withFlows(
  append(task(scope("T", "embedded"))(program), start("TS", null, [], "T"), end("TE", "none", "T"),
    scope("K", eventSubProcess(compensationTrigger, false), {}, env, "T"), start("KS", compensationTrigger, [], "K"),
    end("KE", "none", "K")),
  flow("ts", "TS", "TE"), flow("ks", "KS", "KE"));

test("a compensation Event Sub-Process's asyncBefore stands its job under both schedules, its asyncAfter stays refused", () => {
  // CIB runs it through `executeActivity`, whose create-scope step stands its `asyncBefore` job (R-07,
  // `elementStandsHandler`); `Element.isCompensationActivity` reads `forCompensation`, which an Event Sub-Process does not
  // carry, so no in-place arm admits its `asyncAfter`.
  assert.equal(refusalOf(compensationEventSubProcess({ asyncBefore: true })(base())), null);
  assert.equal(refusalOf(depthFirst(compensationEventSubProcess({ asyncBefore: true }))(base())), null);
  assert.equal(refusalOf(compensationEventSubProcess({ asyncAfter: true })(base())), "job.asynchronous.eventSubProcess");
  assert.equal(refusalOf(depthFirst(compensationEventSubProcess({ asyncAfter: true }))(base())), "job.asynchronous.eventSubProcess");
  assert.equal(refusalOf(depthFirst(compensationEventSubProcess({}))(base())), null);
});

/**
 * The process-level element `CT` of the called process `Called`, a Task unless a row names another, between its start
 * `CS` and its End `CE` (every process level holds a start Event, `process.withoutStart`, which a flow leaves,
 * `start.withoutOutflow`, and an End Event beside it, `start.withoutEnd`).
 */
const calledChild = activity("CT", "manual", { incoming: [], outgoing: [] });
/** `program` with the process-level `start`, `child` and `end` of a called process, joined by flows in that order. */
const level = (program: Json, first: string, child: Json, last: string): Json => {
  const childId = ((Object.values(child)[0] as Json).header as Json).id as string;
  return withFlows(append(program, start(first), child, end(last)), flow(`${first}_out`, first, childId), flow(`${last}_in`, childId, last));
};
const withCalled = (child: Json = calledChild) => (program: Json): Json =>
  ({ ...level(program, "CS", child, "CE"), processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] });

/** `T` becomes a Call Activity of the called process `Called`. */
const calling = (over: Json = {}, child?: Json) => (program: Json): Json =>
  withCalled(child)(withTask(callWork(over))(program));

/** `calling()` whose called process's one start `CS` is triggered by `trigger`, so that process has no None Start Event. */
const callingTriggered = (trigger: Json) => (program: Json): Json => {
  const called = calling()(program);
  const triggered = (entry: Json): Json => {
    const start = entry.start as Json;
    return { start: { ...start, payload: { ...(start.payload as Json), subscription: subscription(trigger) } } };
  };
  return { ...called, elements: (called.elements as Json[]).map((entry) => elementId(entry) === "CS" ? triggered(entry) : entry) };
};

/** The profile selection that gives a called instance the business key its Call evaluates. */
const evaluatedKey = { calledBusinessKey: "evaluated" };
const foreignNamespace = "urn:example:foreign";
const cibKey = { calledElementResolution: "cibKey" };

/** A second process declaring the same definition as `Called`, with its own process-level start `CUS`, Task `CU` and End `CUE`. */
const secondCalledChild = activity("CU", "manual", { incoming: [], outgoing: [] });
const secondCalled: Json = { definition: definitionRef("Called"), children: ["CUS", "CU", "CUE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] };

const dataAssociation = (target: string) => mapping(target, variable("source"), "dataAssociation");
const callVariable = (target: string) => mapping(target, variable("source"), "callVariable");
const mapped = { inputs: [dataAssociation("in")], outputs: [dataAssociation("out")] };

const user = (over: Json) => withTask(userWork(over));
const published = { taskDescription: "published" };

/** `T` calls `Called` under CIB's key reading (CIB-EXT-0045), whose literal `deployment`, `version` and `versionTag` it admits. */
const keyed = (over: Json = {}) => (program: Json): Json => calling(over)(withOptions(program, cibKey));

/** Two carried versions of `Called` (`CT` version 1, `CU` version 2) tagged `first` and `second`. */
const versions = (first: string, second: string) => (program: Json): Json => ({
  ...level(program, "CUS", secondCalledChild, "CUE"),
  processes: [
    { definition: definitionRef("Called", { version: 1, versionTag: first }), children: ["CS", "CT", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] },
    { definition: definitionRef("Called", { version: 2, versionTag: second }), children: ["CUS", "CU", "CUE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] },
  ],
});
const tagged = (tag: Json) => (program: Json): Json => versions("gold", "silver")(keyed({ binding: { versionTag: { value: tag } } })(program));

/**
 * `T` calls `Called`, whose process-level element `CT` is a Call of `next`; another `next` is carried with `CN`, a Call of
 * `Called` when `back`, else a Task.
 */
const chain = (next: string, back = false) => (program: Json): Json => {
  const called = calling({}, activity("CT", callWork({ calledElement: text(next) }), { incoming: [], outgoing: [] }))(program);
  if (next === "Called") return called;
  return {
    ...level(called, "CNS", activity("CN", back ? callWork() : "manual", { incoming: [], outgoing: [] }), "CNE"),
    processes: [...(called.processes as Json[]), { definition: definitionRef(next), children: ["CNS", "CN", "CNE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  };
};
/** `T` calls `Called` with `mapped`; `Called` is a copy of deployment 2 under the unstamped root, its element `CT@2`. */
const copiedCallee = (program: Json): Json => {
  const called = task(activity("T", callWork(mapped)))(program);
  return {
    ...withFlows(append(called, withOrigin(start("CS@2"), { definition: null, sourceId: "CS" }),
      withOrigin(activity("CT@2", "manual", { incoming: [], outgoing: [] }), { definition: null, sourceId: "CT" }),
      withOrigin(end("CE@2"), { definition: null, sourceId: "CE" })), flow("CS_out@2", "CS@2", "CT@2"), flow("CE_in@2", "CT@2", "CE@2")),
    processes: [{ definition: definitionRef("Called", { deployment: 2 }), children: ["CS@2", "CT@2", "CE@2"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  };
};

/** The profile option that selects JavaScript Script Tasks. */
const javascript = { scriptTask: "javascript" };

export /** Service work with the given fields over the default binding. */
const service = (fields: Json): Json => {
  const work = serviceWork() as { service: { payload: Json } };
  return { service: { payload: { ...work.service.payload, ...fields } } };
};
/**
 * A declared implementation of `family` named by `text`; an external task's topic is `text` read as a literal unless
 * `extra` gives it, as the reader reads a topic without an expression marker.
 */
const declaring = (family: string, text: string, extra: Json = {}): Json =>
  ({ family, text, topic: family === "externalTask" ? { literal: { value: text } } : null, errorDefinitions: [], ...extra });

/** An external task declaring one error definition, of `Err` coded `E-42` and holding on `flag`, which `extra` overrides. */
const erring = (extra: Json): Json => declaring("externalTask", "invoices", { errorDefinitions: [
  { errorRef: "Err", code: "E-42", expression: { variable: { name: "flag" } }, codeVariable: null, messageVariable: null, ...(extra as object) },
] });

/** The external Service Task `T`, whose envelope `env` overrides, leaving by `f2` and by a second flow `fx` to an End `X`. */
const externalForked = (env: Json) => (program: Json): Json =>
  withFlows(append(withTask(service({ declared: declaring("externalTask", "invoices") }), { outgoing: ["f2", "fx"], ...env })(program),
    end("X")), flow("fx", "T", "X"));

/** The embedded Sub-Process `T` whose external Service Task `C`, its envelope `env`, leaves by no flow. */
const externalUnflowed = (env: Json) => (program: Json): Json =>
  append(task(scope("T", "embedded"))(program),
    activity("C", service({ declared: declaring("externalTask", "invoices") }), { incoming: [], outgoing: [], ...env }, "T"));

const rows: readonly Row[] = [
  {
    code: "activity.inputMappings",
    description: "an input mapping on a Task without work",
    mutate: withTask("manual", { inputs: [mapping("x", variable("y"))] }),
    control: withTask(userWork(), { inputs: [mapping("x", variable("y"))] }),
  },
  {
    code: "activity.outputMappings",
    description: "an output mapping on a Task without work",
    mutate: withTask("manual", { outputs: [mapping("x", variable("y"))] }),
    control: withTask(userWork(), { outputs: [mapping("x", variable("y"))] }),
  },
  {
    code: "activity.multiInstanceBody",
    description: "a Multi-Instance loop on a Task without work",
    mutate: withTask("manual", { multiInstance: loop() }),
    control: withTask(userWork(), { multiInstance: loop() }),
  },
  {
    code: "compensation.handlerCount",
    description: "two compensation handlers on one User Task",
    mutate: (program) => append(withTask(userWork(), { compensationHandlers: ["H", "H2"] })(program), handlerTask, secondHandlerTask),
    control: (program) => append(withTask(userWork(), { compensationHandlers: ["H"] })(program), handlerTask),
  },
  {
    code: "activity.compensationHandler",
    description: "a compensation handler on a Task without work",
    mutate: (program) => append(withTask("manual", { compensationHandlers: ["H"] })(program), handlerTask),
    control: (program) => append(withTask(userWork(), { compensationHandlers: ["H"] })(program), handlerTask),
  },
  {
    code: "work.receive.correlation",
    description: "a Receive Task with a correlation key",
    mutate: withTask(receiveWork({ correlation: [criterion("k", variable("x"))] })),
    control: withTask(receiveWork()),
  },
  {
    // CIB evaluates a User Task's name as an expression (`BpmnParse.java:2829-2831`); the kernel publishes it as written.
    code: "work.user.name",
    description: "a User Task whose name is an expression",
    mutate: user({ name: computed(variable("applicant")) }),
    control: user({ name: text("Review $ {applicant}") }),
  },
  {
    // BPMN 2.0.2 §10.3.3, Table 10.10; pinned CIB never reads the attribute (CIB-LIM-0008).
    code: "work.receive.instantiate",
    description: "a Receive Task that instantiates its Process",
    mutate: withTask(receiveWork({ name: text("M") }, true)),
    control: withTask(receiveWork({ name: text("M") })),
  },
  {
    // BPMN 2.0.2 §10.4.1, "Receive Task Mapping": equivalence is read as the same ItemDefinition identifier.
    code: "work.receive.dataOutputItem",
    description: "a Receive Task Data Output whose ItemDefinition is not the Message's",
    mutate: withTask(receiveWork({ messageRef: "M", name: text("M"), itemRef: itemRef("Item_A") }, false,
      { dataOutputs: [itemDecl("Out", itemRef("Item_B"))], outputSets: 1 })),
    control: withTask(receiveWork({ messageRef: "M", name: text("M"), itemRef: itemRef("Item_A") }, false,
      { dataOutputs: [itemDecl("Out", itemRef("Item_A"))], outputSets: 1 })),
  },
  {
    // BPMN 2.0.2 §10.4.1, "Receive Task Mapping": "at most one Data Output".
    code: "work.receive.dataOutputs",
    description: "a Receive Task that declares a second Data Output",
    mutate: withTask(receiveWork({ messageRef: "M", name: text("M"), itemRef: itemRef("Item_A") }, false,
      { dataOutputs: [itemDecl("Out", itemRef("Item_A")), itemDecl("Other", itemRef("Item_A"))], outputSets: 1 })),
    control: withTask(receiveWork({ messageRef: "M", name: text("M"), itemRef: itemRef("Item_A") }, false,
      { dataOutputs: [itemDecl("Out", itemRef("Item_A"))], outputSets: 1 })),
  },
  {
    // The payload reaches scope only through its Data Output's associations; the control keeps the target.
    code: "activity.outputMappings",
    description: "a Receive Task output mapping that does not read its Data Output",
    mutate: withTask(receiveWork({ name: text("M") }, false, { dataOutputs: [itemDecl("Out")], outputSets: 1 }),
      { outputs: [mapping("note", variable("other"), "dataAssociation")] }),
    control: withTask(receiveWork({ name: text("M") }, false, { dataOutputs: [itemDecl("Out")], outputSets: 1 }),
      { outputs: [mapping("note", variable("Out"), "dataAssociation")] }),
  },
  {
    code: "activity.inputMappings",
    description: "a Receive Task with an input mapping",
    mutate: withTask(receiveWork({ name: text("M") }), { inputs: [mapping("x", variable("y"), "dataAssociation")] }),
    control: withTask(receiveWork({ name: text("M") })),
  },
  {
    code: "work.receive.dataOutputs",
    description: "a Receive Task with a second OutputSet",
    mutate: withTask(receiveWork({ name: text("M") }, false, { outputSets: 2 })),
  },
  {
    code: "work.receive.messageExpression",
    description: "a Receive Task whose message name is an expression",
    mutate: withTask(receiveWork({ name: computed(variable("n")) })),
    control: withTask(receiveWork({ name: text("M") })),
  },
  {
    // CIB subscribes a Receive Task's Message by name (`BpmnParse.java:2753-2759`, `:1271-1274`; CIB-LIM-0022).
    code: "message.unnamed",
    description: "under name addressing, a Receive Task whose Message has no name",
    mutate: (program) => withTask(receiveWork({ messageRef: "M" }))(withOptions(program, { messageNames: "addresses", branchSchedule: "declarationDepthFirst" })),
    control: (program) => withTask(receiveWork({ messageRef: "M", name: text("M") }))(withOptions(program, { messageNames: "addresses", branchSchedule: "declarationDepthFirst" })),
  },
  {
    code: "message.unnamed",
    description: "under name addressing, a Receive Task whose Message name is blank",
    mutate: (program) => withTask(receiveWork({ messageRef: "M", name: text(" ") }))(withOptions(program, { messageNames: "addresses", branchSchedule: "declarationDepthFirst" })),
    control: withTask(receiveWork({ messageRef: "M", name: text(" ") })),
  },
  {
    code: "work.call.dataCorrespondence",
    description: "a Call Activity with an input Data Association and no output",
    mutate: calling({ inputs: [dataAssociation("in")] }),
    control: calling(mapped),
  },
  {
    code: "work.call.dataCorrespondence",
    description: "a Call Activity mixing a Data Association with a variable mapping",
    mutate: calling({ inputs: [dataAssociation("in"), callVariable("copy")], outputs: [dataAssociation("out")] }),
    control: calling({ inputs: [callVariable("copy")] }),
  },
  {
    code: "work.call.rootProcess",
    description: "a Call Activity calling the root process",
    mutate: (program) => calling({ calledElement: text(((program.identity as Json).processId as string)) })(program),
    control: calling(),
  },
  {
    code: "work.call.calledProcessMissing",
    description: "a Call Activity naming a process the program does not carry",
    mutate: calling({ calledElement: text("Missing") }),
    control: calling(),
  },
  {
    // `Semantic.xsd:149` types `calledElement` as `xsd:QName`; a prefix without a namespace binding names nothing.
    code: "work.call.calledElementUnbound",
    description: "a Call Activity whose called element's prefix has no namespace binding",
    mutate: calling({ calledElement: text("missing:Called"), calledQName: null }),
    control: calling(),
  },
  {
    // CIB looks the literal text up as a key, prefix included (CIB-EXT-0045); no carried process has that key.
    code: "work.call.calledProcessMissing",
    description: "under CIB's key reading, a Call Activity whose called element's prefix has no namespace binding",
    mutate: keyed({ calledElement: text("missing:Called"), calledQName: null }),
    control: keyed({ calledQName: null }),
  },
  {
    code: "work.call.calledProcessMissing",
    description: "a Call Activity whose called element names a same-id process of another namespace",
    mutate: calling({ calledQName: qName("Called", foreignNamespace) }),
    control: calling(),
  },
  {
    code: "work.call.calledProcessMissing",
    description: "under CIB's key reading, a Call Activity whose called element names another namespace by a prefix",
    mutate: keyed({ calledElement: text("other:Called"), calledQName: qName("Called", foreignNamespace) }),
    control: keyed({ calledQName: qName("Called", foreignNamespace) }),
  },
  {
    code: "work.call.calledProcessMissing",
    description: "a Call Activity whose called element names the root process's id in another namespace",
    mutate: (program) => {
      const root = (program.identity as Json).processId as string;
      return calling({ calledElement: text(root), calledQName: qName(root, foreignNamespace) })(program);
    },
    control: calling(),
  },
  {
    code: "work.call.ambiguous",
    description: "a Call Activity whose selector two carried processes answer",
    mutate: (program) => {
      const called = calling()(program);
      return { ...level(called, "CUS", secondCalledChild, "CUE"), processes: [...(called.processes as Json[]), secondCalled] };
    },
    control: calling(),
  },
  {
    // BPMN 2.0.2 §10.5.2 invokes a called Process at its None Start Event (`BPMN-2.0.2.md:7348`, `:7374`); CIB starts a
    // process whose one start is triggered at that start (`BpmnParse.java:985-1003`), which the kernel refuses
    // (CIB-LIM-0199).
    code: "work.call.calledWithoutNoneStart",
    description: "a Call Activity of a process whose only start is a Message start",
    mutate: callingTriggered(message({ messageRef: "M_go", name: text("go") })),
    control: calling(),
  },
  {
    code: "work.call.calledWithoutNoneStart",
    description: "a Call Activity of a process whose only start is a Timer start",
    mutate: callingTriggered(duration("PT1M")),
    control: calling(),
  },
  {
    code: "work.call.calledElementExpression",
    description: "a Call Activity whose called element is an expression",
    mutate: calling({ calledElement: computed(variable("name")) }),
    control: calling(),
  },
  {
    code: "work.call.binding",
    description: "a Call Activity bound to a version",
    mutate: calling({ binding: { version: { value: text("2") } } }),
    control: calling({ binding: "latest" }),
  },
  {
    code: "work.call.binding",
    description: "a Call Activity bound to its deployment",
    mutate: calling({ binding: "deployment" }),
    control: calling({ binding: "latest" }),
  },
  {
    code: "work.call.bindingExpression",
    description: "under CIB's key reading, a Call Activity bound to a version an expression gives",
    mutate: keyed({ binding: { version: { value: computed(variable("v")) } } }),
    control: keyed({ binding: { version: { value: text("1") } } }),
  },
  {
    code: "work.call.bindingExpression",
    description: "under CIB's key reading, a Call Activity bound to a version tag an expression gives",
    mutate: tagged(computed(variable("tag"))),
    control: tagged(text("gold")),
  },
  {
    code: "work.call.calledProcessMissing",
    description: "under CIB's key reading, a Call Activity bound to a version no carried process has",
    mutate: keyed({ binding: { version: { value: text("2") } } }),
    control: keyed({ binding: "deployment" }),
  },
  {
    code: "work.call.calledProcessMissing",
    description: "under CIB's key reading, a Call Activity bound to a version tag no carried process has",
    mutate: tagged(text("bronze")),
    control: tagged(text("silver")),
  },
  {
    code: "work.call.ambiguous",
    description: "under CIB's key reading, a Call Activity bound to a version tag two carried versions share",
    mutate: (program) => versions("gold", "gold")(keyed({ binding: { versionTag: { value: text("gold") } } })(program)),
    control: (program) => versions("gold", "gold")(keyed({ binding: { version: { value: text("2") } } })(program)),
  },
  {
    code: "work.call.cycle",
    description: "a called process calling itself",
    mutate: chain("Called"),
    control: chain("Next"),
  },
  {
    code: "work.call.cycle",
    description: "two called processes calling each other",
    mutate: chain("Next", true),
    control: chain("Next"),
  },
  {
    code: "work.call.dataAcrossDeployments",
    description: "a Call Activity with Data Associations whose callee is of another deployment",
    mutate: copiedCallee,
    control: (program) => {
      const copied = copiedCallee(program);
      return { ...copied, elements: (copied.elements as Json[]).map((element) => ((Object.values(element)[0] as Json).header as Json).id === "T"
        ? activity("T", callWork({ inputs: [callVariable("in")], outputs: [callVariable("out")] })) : element) };
    },
  },
  {
    code: "work.call.multiInstanceDataInput",
    description: "a Multi-Instance Call with an input Data Association",
    mutate: (program) => withCalled()(withTask(callWork(mapped), { multiInstance: loop({ outputDataItem: null }) })(program)),
    control: (program) => withCalled()(withTask(callWork({ inputs: [callVariable("in")] }),
      { multiInstance: loop({ outputDataItem: null }) })(program)),
  },
  {
    code: "work.call.multiInstanceCounterOutput",
    description: "a Call output targeting a Multi-Instance counter",
    mutate: calling({ outputs: [callVariable("nrOfInstances")] }),
    control: calling({ outputs: [callVariable("count")] }),
  },
  {
    code: "work.call.businessKey",
    description: "a Call Activity with a business key, under a profile that gives a called instance none",
    mutate: calling({ businessKeys: [variable("key")] }),
    control: (program) => withOptions(calling({ businessKeys: [variable("key")] })(program), evaluatedKey),
  },
  {
    code: "work.call.businessKeyRepeated",
    description: "a Call Activity with two business keys, of which CIB keeps the last",
    mutate: (program) => withOptions(calling({ businessKeys: [variable("key"), variable("other")] })(program), evaluatedKey),
    control: (program) => withOptions(calling({ businessKeys: [variable("other")] })(program), evaluatedKey),
  },
  {
    code: "mapping.expression",
    description: "a Call Activity's business key in a language its profile's evaluator does not read",
    mutate: (program) => withOptions(calling({ businessKeys: [foreign()] })(program), evaluatedKey),
    control: (program) => withOptions(calling({ businessKeys: [variable("key")] })(program), evaluatedKey),
  },
  {
    code: "work.call.tenant",
    description: "a Call Activity with a tenant",
    mutate: calling({ tenant: text("tenant") }),
    control: calling(),
  },
  {
    code: "work.call.propagateAll",
    description: "a Call Activity propagating all input variables",
    mutate: calling({ inputs: [allVariables()] }),
    control: calling(),
  },
  {
    code: "work.call.propagateAll",
    description: "a Call Activity propagating all output variables",
    mutate: calling({ outputs: [allVariables()] }),
    control: calling(),
  },
  {
    // `BpmnParse.java:4088-4090` and `CallableElementParameter.java:54-55`: only the caller's own variables are copied.
    code: "mapping.local",
    description: "a Call Activity propagating all its local input variables",
    mutate: calling({ inputs: [allVariables(true)] }),
    control: calling(),
  },
  {
    // `BpmnParse.java:4107-4108` and `CallableElementActivityBehavior.java:136-139`: the outputs are written locally.
    code: "mapping.local",
    description: "a Call Activity propagating all output variables locally",
    mutate: calling({ outputs: [allVariables(true)] }),
    control: calling(),
  },
  {
    code: "work.user.assignee",
    description: "a User Task whose assignee is an expression",
    mutate: user({ assignee: computed(variable("owner")) }),
    control: user({ assignee: text("alice") }),
  },
  {
    code: "work.user.candidateUsers",
    description: "a User Task whose candidate user is an expression",
    mutate: user({ candidateUsers: [text("bob"), computed(variable("owner"))] }),
    control: user({ candidateUsers: [text("bob"), text("carol")] }),
  },
  {
    code: "work.user.formKey",
    description: "a User Task whose form key is an expression",
    mutate: user({ form: form({ key: computed(variable("form")) }) }),
    control: user({ form: form({ key: text("embedded:app:forms/review.html") }) }),
  },
  {
    code: "work.user.dueDate",
    description: "a User Task whose due date is an expression",
    mutate: user({ dueDate: computed(variable("due")) }),
    control: user({ dueDate: text("2026-12-31T00:00:00Z") }),
  },
  {
    code: "work.user.dueDate",
    description: "a User Task whose due date is a duration with a decimal comma",
    mutate: user({ dueDate: text("PT1,5S") }),
    control: user({ dueDate: text("PT1.5S") }),
  },
  {
    code: "work.user.dueDate",
    description: "a User Task whose due date is no calendar day",
    mutate: user({ dueDate: text("2027-02-29T00:00:00Z") }),
    control: user({ dueDate: text("2028-02-29T00:00:00Z") }),
  },
  {
    code: "work.user.dueDate",
    description: "a User Task whose due date names no zone",
    mutate: user({ dueDate: text("2026-12-31T00:00:00") }),
    control: user({ dueDate: text("2026-12-31T00:00:00+01:00") }),
  },
  {
    code: "work.user.followUpDate",
    description: "a User Task whose follow-up date has a fraction finer than milliseconds",
    mutate: user({ followUpDate: text("2026-12-24T00:00:00.0001Z") }),
    control: user({ followUpDate: text("2026-12-24T00:00:00.001Z") }),
  },
  {
    code: "work.user.followUpDate",
    description: "a User Task whose follow-up date is an expression",
    mutate: user({ followUpDate: computed(variable("followUp")) }),
    control: user({ followUpDate: text("2026-12-24T00:00:00Z") }),
  },
  {
    code: "work.user.priority",
    description: "a User Task whose priority is an expression",
    mutate: user({ priority: computed(variable("rank")) }),
    control: user({ priority: text("70") }),
  },
  {
    code: "work.user.priority",
    description: "a User Task whose priority exceeds a 32-bit integer",
    mutate: user({ priority: text("2147483648") }),
    control: user({ priority: text("-2147483648") }),
  },
  {
    code: "work.user.priority",
    description: "a User Task whose priority is no decimal integer",
    mutate: user({ priority: text("+5") }),
    control: user({ priority: text("5") }),
  },
  {
    code: "work.user.formField",
    description: "a User Task form field without a type",
    mutate: user({ form: form({ fields: [["route", ""]] }) }),
    control: user({ form: form({ fields: [["route", "string"], ["urgent", "boolean"], ["count", "long"], ["due", "date"]] }) }),
  },
  {
    code: "work.user.formField",
    description: "a User Task form field of an enumeration type, whose values the kernel does not carry",
    mutate: user({ form: form({ fields: [["route", "enum"]] }) }),
    control: user({ form: form({ fields: [["route", "string"]] }) }),
  },
  {
    code: "work.user.formField",
    description: "a User Task form field without an id",
    mutate: user({ form: form({ fields: [["", "string"]] }) }),
    control: user({ form: form({ fields: [["route", "string"]] }) }),
  },
  {
    code: "work.user.timeoutListener",
    description: "a User Task with a timeout listener, whose body the kernel cannot run yet",
    mutate: user({ taskListeners: [{
      event: "timeout", id: "L", implementation: null, timer: { schedule: { duration: { value: text("PT1H") } }, exclusive: null },
    }] }),
    control: user({ taskListeners: [] }),
  },
  {
    code: "work.user.property",
    description: "a User Task with a property that writes, which no reader reads yet, beside one without a write",
    mutate: user({ properties: [taskProperty("P"), taskProperty("Q", mapping("copy", variable("source")))] }),
    control: user({ properties: [taskProperty("P"), taskProperty("Q", null, "copy")] }),
  },
  {
    code: "work.user.description",
    description: "under Simple Boolean, a published User Task description that is an expression, which CIB evaluates",
    mutate: (program) => withOptions(user({ description: computed(variable("summary")) })(program), published),
    control: (program) => withOptions(user({ description: text("Review the claim.") })(program), published),
  },
  {
    code: "work.user.description",
    description: "a User Task's documentation expression is refused only where a profile publishes it",
    mutate: (program) => withOptions(user({ description: computed(variable("summary")) })(program), published),
    control: user({ description: computed(variable("summary")) }),
  },
  {
    code: "work.user.candidateGroupExpression",
    description: "a User Task whose candidate group is an expression",
    mutate: user({ candidateGroups: [computed(variable("group"))] }),
    control: user({ candidateGroups: [text("staff")] }),
  },
  {
    code: "work.service.unboundImplementation",
    description: "a Service Task without a protocol",
    mutate: withTask(serviceWork("", "get")),
    control: withTask(serviceWork()),
  },
  {
    code: "work.service.unboundImplementation",
    description: "a Service Task without an operation",
    mutate: withTask(serviceWork("http", "")),
    control: withTask(serviceWork()),
  },
  {
    code: "work.configuredTask", description: "a Task's task-definition extension under configuredTask = refused (CIB-LIM-0011)",
    mutate: (program) => withOptions(withTask(serviceWork("urn:p", "urn:o", null, true))(program), { configuredTask: "refused" }),
    control: withTask(serviceWork("urn:p", "urn:o", null, true)),
  },
  {
    code: "work.service.unboundImplementation",
    description: "a Service Task without an operation under configuredTask = refused, which refuses only the extension's work",
    mutate: (program) => withOptions(withTask(serviceWork("http", ""))(program), { configuredTask: "refused" }),
    control: (program) => withOptions(withTask(serviceWork())(program), { configuredTask: "refused" }),
  },
  ...([
    ["work.service.blankImplementation", "a Service Task whose class Java's trim leaves empty", declaring("javaClass", " \t")],
    ["work.service.implementationTooLong", "a Service Task whose delegate expression exceeds the text bound",
      declaring("delegateExpression", `\${${"h".repeat(1022)}}`)],
    ["work.service.topicExpression", "an external Service Task whose topic is an expression",
      declaring("externalTask", " ${topic}", { topic: { expression: { body: { variable: { name: "topic" } } } } })],
    // CIB makes an expression of every topic (`BpmnParse.java:4870-4876`), so a marker inside the text evaluates too.
    ["work.service.topicExpression", "an external Service Task whose topic composes text and an expression",
      declaring("externalTask", "orders-${kind}", { topic: { expression: { body: { variable: { name: "kind" } } } } })],
    ["work.service.topicExpression", "an external Service Task without its topic's reading",
      declaring("externalTask", "invoices", { topic: null })],
  ] as const).map(([code, description, declared]): Row => ({
    code, description,
    mutate: withTask(service({ declared })),
    control: withTask(service({ declared: declaring(declared["family"] as string, "invoices") })),
  })),
  // An error definition is admitted under JUEL (CIB-EXT-0066); each row's control is one.
  ...([
    ["work.service.externalErrorDefinition.variables", "an external task's error definition with a camunda:errorCodeVariable",
      { codeVariable: "c" }, { evaluator: "juel" }],
    ["work.service.externalErrorDefinition.variables", "an external task's error definition with a camunda:errorMessageVariable",
      { messageVariable: "m" }, { evaluator: "juel" }],
    ["work.service.externalErrorDefinition.expression", "an external task's error definition under Simple Boolean, which CIB does not read",
      {}, {}],
    ["expression.juel.engineContext", "an external task's error definition reading the task, which needs CIB's engine objects",
      { expression: { variable: { name: "externalTask" } } }, { evaluator: "juel" }],
  ] as const).map(([code, description, extra, options]): Row => ({
    code, description,
    mutate: (program) => withOptions(withTask(service({ declared: erring(extra) }))(program), options),
    control: (program) => withOptions(withTask(service({ declared: erring({}) }))(program), { evaluator: "juel" }),
  })),
  {
    code: "work.service.unboundImplementation",
    description: "a Service Task its declared class keys, under a profile that selects no handler keys",
    mutate: withTask(service({ keyed: true, declared: declaring("javaClass", "org.example.Notify") })),
    control: (program) => withOptions(withTask(service({ keyed: true, declared: declaring("javaClass", "org.example.Notify") }))(program),
      { implementationKeys: "opaque" }),
  },
  {
    code: "work.service.resultVariable",
    description: "a Service Task writing its delegate's result to a variable, which CIB refuses beside a delegate expression",
    mutate: withTask(service({ declared: declaring("delegateExpression", "${notifier}"), resultVariable: "r" })),
    control: withTask(service({ declared: declaring("expression", "${calc.total()}"), resultVariable: "r" })),
  },
  // CIB hands `camunda:properties` only to an external task's worker (`BpmnParse.java:2553-2561`); beside any other
  // family it reads them nowhere, so they are admitted there and run nothing.
  ...(["javaClass", "delegateExpression", "expression"] as const).map((family): Row => ({
    code: "work.service.externalProperties",
    description: `an external Service Task with camunda:properties, against a ${family} one with the same properties`,
    mutate: withTask(service({ declared: declaring("externalTask", "invoices"), properties: [{ name: "k", value: "v" }] })),
    control: withTask(service({ declared: declaring(family, "${notifier}"), properties: [{ name: "k", value: "v" }, { name: "k", value: null }] })),
  })),
  {
    code: "work.service.externalProperties",
    description: "an external Service Task with one camunda:property, against one with none",
    mutate: withTask(service({ declared: declaring("externalTask", "invoices"), properties: [{ name: null, value: null }] })),
    control: withTask(service({ declared: declaring("externalTask", "invoices") })),
  },
  // CIB runs a `camunda:connector` in place of any implementation (`ServiceTaskConnectorActivityBehavior`), a call whose
  // effect contract is not designed (R-39); a bound Service Task without one is admitted.
  {
    code: "work.service.connector",
    description: "a Service Task with a camunda:connector and its own parameters, against the same task without it",
    mutate: withTask(service({ connector: {
      id: "http-connector", inputs: [mapping("url", literalValue({ kind: "string", value: "u" }))],
      outputs: [mapping("status", literalValue({ kind: "string", value: "s" }))],
    } })),
    control: withTask(service({})),
  },
  // CIB completes an external task outside any loop, so its leave and a scope it ends take their flows last first
  // (CIB-EXT-0027); the kernel takes them in order, which no order is claimed for under `orderInvariant`.
  {
    code: "work.service.externalOutflows",
    description: "an external Service Task with two outgoing flows, against the same task under the standards reading",
    mutate: depthFirst(externalForked({})), control: externalForked({}),
  },
  {
    code: "work.service.externalOutflows",
    description: "an external Service Task with two outgoing flows marked asyncAfter, against one with a single flow",
    mutate: depthFirst(externalForked({ asyncAfter: true })),
    control: depthFirst(withTask(service({ declared: declaring("externalTask", "invoices") }), { asyncAfter: true })),
  },
  {
    code: "work.service.externalOutflows",
    description: "an external Service Task leaving by no flow, against the same task under the standards reading",
    mutate: depthFirst(externalUnflowed({})), control: externalUnflowed({}),
  },
  {
    code: "work.field",
    description: "a Service Task injecting a field into its delegate",
    mutate: withTask(service({ fields: [{ name: "to", stringValue: null, expression: "${recipient}" }] })),
    control: withTask(service({})),
  },
  { code: "work.send", description: "a Send Task", mutate: withTask(sendWork()) },
  // The IL carries a service-like Send Task's declared implementation and result variable (`BpmnParse.java:2505-2521`).
  { code: "work.send", description: "a Send Task writing its expression's value to a result variable",
    mutate: withTask(sendWork({ declared: declaring("expression", "${mailer.send()}"), resultVariable: "receipt" })) },
  {
    code: "work.script", description: "a Script Task under the standards reading",
    mutate: withTask(scriptWork()),
    control: (program) => withOptions(withTask(scriptWork())(program), javascript),
  },
  {
    code: "work.script.resource", description: "a Script Task whose script is an external resource",
    mutate: (program) => withOptions(withTask(scriptWork({ source: null, resource: "scripts/total.js" }))(program), javascript),
  },
  // The program carries the deployment resource the script names (`Program.scriptResources`); admission still refuses it.
  {
    code: "work.script.resource", description: "a Script Task whose deployment resource the program carries",
    mutate: (program) => withOptions({
      ...withTask(scriptWork({ source: null, resource: "deployment://scripts/total.js" }))(program),
      scriptResources: [{ name: "scripts/total.js", sourceSha256: "0".repeat(64), text: "total = a + b;" }],
    }, javascript),
  },
  {
    code: "work.script.language", description: "a Script Task in a language other than JavaScript",
    mutate: (program) => withOptions(withTask(scriptWork({ format: "juel" }))(program), javascript),
    control: (program) => withOptions(withTask(scriptWork({ format: "ECMAScript" }))(program), javascript),
  },
  {
    code: "work.script.language", description: "a Script Task with no scriptFormat, which CIB reads as JUEL",
    mutate: (program) => withOptions(withTask(scriptWork({ format: null }))(program), javascript),
    control: (program) => withOptions(withTask(scriptWork({ format: "js" }))(program), javascript),
  },
  {
    code: "work.script.language", description: "a Script Task whose scriptFormat is empty, which CIB refuses at deployment",
    mutate: (program) => withOptions(withTask(scriptWork({ format: "" }))(program), javascript),
    control: (program) => withOptions(withTask(scriptWork({ format: "js" }))(program), javascript),
  },
  {
    code: "work.script.source", description: "a Script Task with neither a script nor a resource",
    mutate: (program) => withOptions(withTask(scriptWork({ source: null }))(program), javascript),
    control: (program) => withOptions(withTask(scriptWork({ source: "" }))(program), javascript),
  },
  {
    code: "work.script.sourceExpression", description: "a Script Task whose source CIB evaluates as JUEL first",
    mutate: (program) => withOptions(withTask(scriptWork({ source: "\n ${total}" }))(program), javascript),
    control: (program) => withOptions(withTask(scriptWork({ source: "'${total}'" }))(program), javascript),
  },
  {
    code: "work.rule.decisionMissing", description: "a Business Rule Task naming a decision the program does not carry",
    mutate: (program) => withOptions(withTask(ruleWork())(program), { businessRuleTask: "decisionTable" }),
  },
  // Carried and refused (AD3, E12).
  {
    code: "work.user.formRef", description: "a User Task whose form is a camunda:formRef",
    mutate: withTask(userWork({ form: form({ ref: { key: "invoice", binding: "latest", version: null } }) })),
    control: withTask(userWork()),
  },
  {
    code: "job.exclusive", description: "an asynchronous Task that declares camunda:exclusive",
    mutate: withTask("manual", { asyncBefore: true, exclusive: false }),
    control: withTask("manual", { asyncBefore: true }),
  },
  {
    code: "job.exclusive", description: "a loop whose instances declare camunda:exclusive",
    mutate: depthFirst(withTask(serviceWork(), { multiInstance: loop({ outputDataItem: null, asyncBefore: true, exclusive: true }) })),
    control: depthFirst(withTask(serviceWork(), { multiInstance: loop({ outputDataItem: null, asyncBefore: true }) })),
  },
  {
    code: "job.priority", description: "an asynchronous Task with a camunda:jobPriority, which the kernel does not evaluate",
    mutate: withTask("manual", { asyncBefore: true, priorities: { job: { literal: { value: "10" } }, task: null } }),
    control: withTask("manual", { asyncBefore: true }),
  },
  {
    code: "job.priority", description: "a process with a camunda:jobPriority, its jobs' fallback",
    mutate: (program: Json): Json => ({ ...withTask("manual")(program), priorities: { job: { literal: { value: "3" } }, task: null } }),
    control: withTask("manual"),
  },
  {
    code: "job.priorityOverride", description: "a program carrying a job definition's overriding priority",
    mutate: (program: Json): Json => ({
      ...withTask("manual", { asyncBefore: true })(program),
      jobPriorityOverrides: [{ definition: { element: "T", subject: "element", kind: "asyncBefore" }, priority: "7" }],
    }),
    control: withTask("manual", { asyncBefore: true }),
  },
  {
    code: "work.taskPriority", description: "a Service Task with a camunda:taskPriority, which the kernel does not evaluate",
    mutate: withTask(serviceWork(), { priorities: { job: null, task: { literal: { value: "5" } } } }),
    control: withTask(serviceWork()),
  },
  {
    code: "job.retryCycleExpression", description: "an asynchronous Task whose camunda:failedJobRetryTimeCycle is an expression",
    mutate: withTask("manual", { asyncBefore: true, retryCycles: [computed(variable("cycle"))] }),
    control: withTask("manual", { asyncBefore: true, retryCycles: [literalValue("R3/PT10S")] }),
  },
  {
    code: "job.retryCycle", description: "a loop whose instances' camunda:failedJobRetryTimeCycle lists a repeat",
    mutate: depthFirst(withTask(serviceWork(), { multiInstance: loop({ outputDataItem: null, asyncBefore: true, retryCycles: [literalValue("PT1M,R2/PT5M")] }) })),
    control: depthFirst(withTask(serviceWork(), { multiInstance: loop({ outputDataItem: null, asyncBefore: true, retryCycles: [literalValue("PT1M,PT5M")] }) })),
  },
  // Carried as written and refused under every profile (A1.3).
  {
    code: "job.retryCycleRepeated", description: "an asynchronous Task with two camunda:failedJobRetryTimeCycle elements",
    mutate: withTask("manual", { asyncBefore: true, retryCycles: [literalValue("R3/PT10S"), literalValue("R5/PT1M")] }),
    control: withTask("manual", { asyncBefore: true }),
  },
  {
    code: "job.retryCycleRepeated", description: "a loop whose instances have two camunda:failedJobRetryTimeCycle elements",
    mutate: depthFirst(withTask(serviceWork(), { multiInstance: loop({ outputDataItem: null, asyncBefore: true, retryCycles: [literalValue("PT1M"), literalValue("PT5M")] }) })),
    control: depthFirst(withTask(serviceWork(), { multiInstance: loop({ outputDataItem: null, asyncBefore: true }) })),
  },
  {
    code: "activity.standardLoop", description: "a Task with a Standard Loop, which pinned CIB runs once (CIB-LIM-0067)",
    mutate: withTask("manual", { standardLoop: { loopCondition: null, testBefore: false, loopMaximum: null } }),
    control: withTask("manual"),
  },
  {
    code: "activity.standardLoop", description: "a User Task looping while a condition holds, tested first, at most 3 times",
    mutate: withTask(userWork(), { standardLoop: { loopCondition: { simpleBoolean: { body: { literal: { value: true } } } }, testBefore: true, loopMaximum: 3 } }),
    control: withTask(userWork()),
  },
  {
    code: "work.user.emptyCandidate", description: "a candidate group entry empty after Java's trim (CIB-EXT-0011)",
    mutate: withTask(userWork({ candidateGroups: [text("triagers"), text("")] })),
    control: withTask(userWork({ candidateGroups: [text("triagers")] })),
  },
  {
    code: "work.user.emptyCandidate", description: "a candidate user entry empty after Java's trim",
    mutate: withTask(userWork({ candidateUsers: [text("bob"), text("")] })),
    control: withTask(userWork({ candidateUsers: [text("bob")] })),
  },
  {
    code: "mapping.local", description: "a Call's camunda:in copy marked local, which reads only the source scope's own variables",
    mutate: calling({ inputs: [mapping("copy", variable("source"), "callVariable", [], true)] }),
    control: calling({ inputs: [callVariable("copy")] }),
  },
  {
    code: "mapping.local", description: "a Call's camunda:out copy marked local",
    mutate: calling({ outputs: [mapping("copy", variable("source"), "callVariable", [], true)] }),
    control: calling({ outputs: [callVariable("copy")] }),
  },
];

refusalTests("work", [...rows, ...inPlaceRows, ...everyScheduleRows]);

test("work: a compensation handler on a Multi-Instance User Task is admitted, its handler run once for all instances (§13.5.5)", () => {
  assert.equal(refusalOf(append(withTask(userWork(), { compensationHandlers: ["H"], multiInstance: loop() })(base()), handlerTask)), null);
});

test("work: a compensation handler on a Call Activity is admitted, the Call retained like a Task", () => {
  const handled = (program: Json): Json => task(activity("T", callWork(), { compensationHandlers: ["H"] }))(program);
  assert.equal(refusalOf(append(withCalled()(handled(base())), handlerTask)), null);
});

/** `Review ${caseId}`: a composite JUEL text, which the Task fields level reads like a mapping's. */
const reviewCase = computed(juel({ text: { value: "Review " } }, { identifier: { name: "caseId" } }, { composite: { parts: [0, 1] } }));

/** Each User Task field CIB evaluates (`TaskDecorator#decorate`), written as an expression, with the code Simple Boolean refuses it with. */
const expressionFields: ReadonlyArray<readonly [string, Json]> = [
  ["work.user.assignee", { assignee: computed(variable("owner")) }],
  ["work.user.candidateUsers", { candidateUsers: [text("bob"), computed(variable("reviewers"))] }],
  ["work.user.candidateGroupExpression", { candidateGroups: [computed(variable("groups"))] }],
  ["work.user.dueDate", { dueDate: computed(variable("due")) }],
  ["work.user.followUpDate", { followUpDate: computed(variable("followUp")) }],
  ["work.user.priority", { priority: computed(variable("rank")) }],
  ["work.user.name", { name: reviewCase }],
];

for (const [code, fields] of expressionFields) {
  test(`work: ${code} does not fire for an expression at the Task fields level of Evaluator.juel, and fires under Simple Boolean`, () => {
    const program = user(fields)(base());
    assert.equal(refusalOf(withOptions(program, { evaluator: "juel" })), null);
    assert.equal(refusalOf(program), code);
  });
}

test("work: a published description expression does not fire work.user.description under Evaluator.juel, and fires under Simple Boolean", () => {
  const program = withOptions(user({ description: reviewCase })(base()), published);
  assert.equal(refusalOf(withOptions(program, { evaluator: "juel" })), null);
  assert.equal(refusalOf(program), "work.user.description");
});

test("work: a task field expression is read as JUEL at the Task fields level, so an engine-context name is refused", () => {
  assert.equal(refusalOf(withOptions(user({ assignee: computed(variable("task")) })(base()), { evaluator: "juel" })), "expression.juel.engineContext");
});

test("work: a literal candidate entry CIB splits into an empty entry is refused, a comma kept after `$` included", () => {
  assert.equal(refusalOf(user({ candidateGroups: [text("$cost,,finance")] })(base())), "work.user.emptyCandidate");
  assert.equal(refusalOf(user({ candidateGroups: [text("cost$center , finance")] })(base())), null);
});

test("a DMN Business Rule Task with no outgoing flow marked asyncAfter is refused as a scope CIB keeps, its control admitted", () => {
  // `BpmnParse.java:2360` makes a DMN Business Rule Task a scope; the decision resource and options are the CIB profile's.
  const rules = (marked: boolean) => (program: Json): Json => ({
    ...withOptions(childOf(unflowed(ruleWork({ resultVariable: "grade" }))(marked))(program),
      { undeclaredWrite: "atInstanceRoot", businessRuleTask: "decisionTable" }),
    decisionResources: [resource([grades("d", "unique")])],
  });
  assert.equal(refusalOf(rules(true)(base())), "job.asynchronous.noOutflowScope");
  assert.equal(refusalOf(rules(false)(base())), null);
});

test("an asyncAfter with no outgoing flow on an element CIB keeps no scope of is admitted under both schedules: its finish job stands", () => {
  for (const work of [userWork(), "manual", "none", receiveWork(), serviceWork()]) {
    const marked = childOf(unflowed(work)(true));
    assert.equal(refusalOf(marked(base())), null, JSON.stringify(work));
    assert.equal(refusalOf(depthFirst(marked)(base())), null, JSON.stringify(work));
  }
});

test("a looping Task whose body is marked asyncAfter with an outgoing flow is admitted under both schedules: its body stands the job", () => {
  assert.equal(refusalOf(loopingTask({ asyncAfter: true })(base())), null);
  assert.equal(refusalOf(depthFirst(loopingTask({ asyncAfter: true }))(base())), null);
});
