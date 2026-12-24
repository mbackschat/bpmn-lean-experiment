/**
 * Refusal tests of an Event's or Gateway's `EventEnvelope` (`admission/work.ts` `eventEnvelope`): CIB's asynchronous
 * continuations on a start, job settings and `camunda:inputOutput` parameters, none of which the kernel reads, so each
 * is refused where it sits; and an asynchronous continuation after an Event-Based Gateway, which CIB refuses at
 * deployment. A parameter is refused as the Event's whatever its source, so a structured one gets the Event's code
 * before the mapping rule's `mapping.structuredParameter`. An intermediate or End Event's marks (R-08, R-09), a
 * boundary's `asyncAfter` and a Gateway's marks (R-36) stand jobs, so only the positions `deferredPosition` names are
 * refused, each beside an admitted control.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, append, boundary, callWork, catchEvent, compensationTrigger, continuingBoundaries, definitionRef, duration, end, endAfter, eventBased,
  eventEnvelope, flow, gateway, link, literalValue, mapping, refusalOf, refusalTests, replace, scope, start, structuredMapping,
  task, terminateThrow, text, throwing, userWork, variable, withEventEnvelope, withFlows, withOptions, base,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";
import { chain, compensateAll, handlerTask, parts, throwing as compensationThrow } from "./compensation-support.ts";

/** The process start `S` with `over` in its envelope. */
const startWith = (over: Json) => (program: Json): Json => replace(program, "S", withEventEnvelope(start("S"), over));

/** `T` becomes a Sub-Process whose start Event `TS` holds `over` in its envelope. */
const subProcessStartWith = (over: Json) => (program: Json): Json =>
  withFlows(append(task(scope("T", "embedded"))(program), withEventEnvelope(start("TS", null, [], "T"), over), end("TE", "none", "T")),
    flow("t1", "TS", "TE"));

/** `T` calls the carried process `Q`, whose start Event `QS` holds `over` in its envelope. */
const calledStartWith = (over: Json) => (program: Json): Json => {
  const called = task(activity("T", callWork({ calledElement: text("Q") })))(program);
  return { ...withFlows(append(called, withEventEnvelope(start("QS"), over), end("QE")), flow("q1", "QS", "QE")),
    processes: [{ definition: definitionRef("Q"), children: ["QS", "QE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] };
};

/** `T` becomes a catch Timer with `over` in its envelope. */
const catchWith = (over: Json) => task(withEventEnvelope(catchEvent("T", duration("PT1S")), over));

/** `T` becomes a None intermediate throw with `over` in its envelope. */
const throwWith = (over: Json) => task(withEventEnvelope(throwing("T", "none"), over));

/** The None End `E` with `over` in its envelope. */
const endWith = (over: Json) => (program: Json): Json => replace(program, "E", withEventEnvelope(end("E"), over));

/** `T` becomes a Task with a Timer boundary `B` whose envelope holds `over`. */
const boundaryWith = (over: Json) => (program: Json): Json =>
  continuingBoundaries(task(activity("T", "manual", { boundaries: [boundary("B", duration("PT1S"), { envelope: eventEnvelope(over) })] }))(program));

/** `T` becomes a pass-through Parallel Gateway, admitted under CIB's reading, with `over` in its envelope. */
const gatewayWith = (over: Json) => (program: Json): Json =>
  task(withEventEnvelope(gateway("T", "parallel"), over))(withOptions(program, { gatewayFlows: "passThrough" }));

/** `T` becomes a Parallel fork to `E` and the End `F`, with `over` in its envelope: a split, which the standards reading admits. */
const forkWith = (over: Json) => (program: Json): Json =>
  withFlows(append(replace(program, "T", withEventEnvelope(gateway("T", "parallel"), over)), end("F")), flow("f3", "T", "F"));

/** `T` becomes an Event-Based Gateway, with `over` in its envelope, armed by the Timer catches `E` and `X`. */
const eventGatewayWith = (over: Json) => (program: Json): Json =>
  withFlows(append(endAfter(replace(replace(program, "T", withEventEnvelope(gateway("T", eventBased()), over)), "E",
    catchEvent("E", duration("PT1S"))), "E"), catchEvent("X", duration("PT2S")), end("XE")), flow("f3", "T", "X"), flow("fx", "X", "XE"));

const input = [mapping("a", literalValue({ kind: "string", value: "1" }))];
const output = [mapping("b", variable("a"))];
const structured = (dialect?: string): Json[] =>
  [structuredMapping("totals", [{ value: { body: variable("a") } }, { list: { items: [0] } }], dialect)];

const rows: Row[] = [
  // A start's asyncBefore stands its job where its scope occurrence declares it (R-37); its asyncAfter jobs' placement is
  // unproved (`job-unplaced`), as is a called process's start's.
  { code: "job.asynchronous.start", description: "a start Event marked asyncAfter", mutate: startWith({ asyncAfter: true }), control: startWith({ asyncBefore: true }) },
  {
    code: "job.asynchronous.start", description: "a Sub-Process's start Event marked asyncAfter",
    mutate: subProcessStartWith({ asyncAfter: true }), control: subProcessStartWith({ asyncBefore: true }),
  },
  {
    code: "job.asynchronous.calledStart", description: "a called process's start Event marked asyncBefore",
    mutate: calledStartWith({ asyncBefore: true }), control: calledStartWith({}),
  },
  // A boundary's asyncBefore job stands at the firing, where no flow arrival places it (R-37).
  { code: "job.asynchronous.boundary", description: "a boundary Event marked asyncBefore", mutate: boundaryWith({ asyncBefore: true }), control: boundaryWith({ asyncAfter: true }) },
  {
    code: "gateway.eventBased.asyncAfter",
    description: "an Event-Based Gateway marked asyncAfter, which CIB refuses at deployment",
    mutate: eventGatewayWith({ asyncAfter: true }),
    control: eventGatewayWith({}),
  },
  { code: "job.exclusive", description: "a start Event declaring camunda:exclusive", mutate: startWith({ exclusive: false }), control: startWith({}) },
  {
    code: "job.priority", description: "a Gateway with a camunda:jobPriority, which the kernel does not evaluate",
    mutate: gatewayWith({ priorities: { job: { literal: { value: "1" } }, task: null } }), control: gatewayWith({}),
  },
  {
    code: "job.retryCycle", description: "an End Event whose camunda:failedJobRetryTimeCycle repeats a calendar period",
    mutate: endWith({ retryCycles: [literalValue("R3/P1M")] }), control: endWith({ retryCycles: [literalValue("R3/PT1M")] }),
  },
  // A process-level start's job is no job the kernel fails, so no cycle of it is read.
  { code: "job.retryCycle", description: "a process-level start Event with a camunda:failedJobRetryTimeCycle", mutate: startWith({ retryCycles: [literalValue("R3/PT1M")] }), control: startWith({ retryCycles: [literalValue("")] }) },
  {
    code: "job.retryCycleRepeated",
    description: "a Gateway with two camunda:failedJobRetryTimeCycle elements",
    mutate: gatewayWith({ retryCycles: [literalValue("R3/PT1M"), literalValue("R1/PT1S")] }),
    control: gatewayWith({}),
  },
  { code: "event.inputOutput", description: "a catch Event with an input parameter", mutate: catchWith({ inputs: input }), control: catchWith({}) },
  { code: "event.inputOutput", description: "an intermediate throw with an output parameter", mutate: throwWith({ outputs: output }), control: throwWith({}) },
  { code: "event.inputOutput", description: "an End Event with an input parameter", mutate: endWith({ inputs: input }), control: endWith({}) },
  {
    code: "event.inputOutput",
    description: "a start Event carrying a parameter, which the reader never fills",
    mutate: startWith({ inputs: input }),
    control: startWith({}),
  },
  {
    code: "event.inputOutput.endOutput",
    description: "an End Event with an output parameter, which CIB refuses at deployment",
    mutate: endWith({ outputs: output }),
    control: endWith({}),
  },
  {
    code: "event.inputOutput",
    description: "a catch Event whose only input parameter is structured",
    mutate: catchWith({ inputs: structured() }),
    control: catchWith({}),
  },
  {
    code: "event.inputOutput",
    description: "an intermediate throw whose only output has a structured source outside ioParameter",
    mutate: throwWith({ outputs: structured("dataAssociation") }),
    control: throwWith({}),
  },
  {
    code: "event.inputOutput.endOutput",
    description: "an End Event whose only output parameter is structured",
    mutate: endWith({ outputs: structured() }),
    control: endWith({}),
  },
];

refusalTests("event envelope", rows);

/** `T` becomes a throwing Link `T` of `L` and its catching Link `C` continues to `E`, `throwOver` and `catchOver` marking each. */
const linkPair = (throwOver: Json, catchOver: Json) => (program: Json): Json => {
  const thrown = append(replace(program, "T", withEventEnvelope(link("T", "linkThrow", "L"), throwOver)),
    withEventEnvelope(link("C", "linkCatch", "L"), catchOver));
  return { ...thrown, flows: (thrown.flows as Json[]).map((entry) => (entry.id === "f2" ? { ...entry, source: "C" } : entry)) };
};

/** The Event-Based Gateway `T` arming its Timer catches `E`, with `over` in its envelope, and `X`. */
const armedWith = (over: Json) => (program: Json): Json =>
  withFlows(append(endAfter(replace(replace(program, "T", gateway("T", eventBased())), "E",
    withEventEnvelope(catchEvent("E", duration("PT1S")), over)), "E"), catchEvent("X", duration("PT2S")), end("XE")),
  flow("f3", "T", "X"), flow("fx", "X", "XE"));

/**
 * `T` becomes an embedded Sub-Process holding `TS -> C`, `C` the Event `element` with no outgoing flow, under
 * `LevelEnd.implicit` and `EventOutflow.endsPath`, the CIB profiles' readings of a level without an End and of such an Event.
 */
const childEvent = (element: Json) => (program: Json): Json => withOptions(
  withFlows(append(task(scope("T", "embedded"))(program), start("TS", null, [], "T"), element), flow("ts", "TS", "C")),
  { levelEnd: "implicit", eventOutflow: "endsPath" });

/**
 * The Timer catch `C` beside the base process, with no incoming flow, flowing to its own End: a level with a start
 * Event never begins it (§13.3.4), and one without is refused before (`scope.implicitStart`).
 */
const unentered = (over: Json) => (program: Json): Json => {
  const caught = withEventEnvelope(catchEvent("C", duration("PT1S")), over) as { event: { payload: Json } };
  return endAfter(append(program, { event: { ...caught.event, payload: { ...caught.event.payload, incoming: [] } } }), "C");
};

/** The pass-through Parallel Gateway `G` beside the base process, with no incoming flow, flowing to its own End. */
const unenteredGateway = (over: Json) => (program: Json): Json => {
  const passed = withOptions(program, { gatewayFlows: "passThrough" });
  const forked = withEventEnvelope(gateway("G", "parallel"), over) as { gateway: { payload: Json } };
  return endAfter(append(passed, { gateway: { ...forked.gateway, payload: { ...forked.gateway.payload, incoming: [] } } }), "G");
};

/**
 * `S -> A -> X -> E`, the User Task `A` compensated by `H` through its Compensation boundary `CA`, whose envelope holds
 * `over`, and thrown by the Compensation throw `X`.
 */
const compensationBoundary = (over: Json) => (): Json => chain([
  activity("A", userWork(), { compensationHandlers: ["H"],
    boundaries: [boundary("CA", compensationTrigger, { interrupting: false, envelope: eventEnvelope(over) })] }),
  compensationThrow("X", compensateAll),
], "none", parts({ elements: [handlerTask("H")], flows: [] }));

/** The End `E` throwing `record` with `over` in its envelope. */
const endThrowing = (record: Json | string, over: Json) => (program: Json): Json =>
  replace(program, "E", withEventEnvelope(end("E", record), over));

/** `T` becomes a Timer catch, with `over` in its envelope, flowing to `E` and to the End `X`. */
const forked = (over: Json) => (program: Json): Json => {
  const caught = withEventEnvelope(catchEvent("T", duration("PT1S")), over) as { event: { payload: Json } };
  const element = { event: { ...caught.event, payload: { ...caught.event.payload, outgoing: ["f2", "fx"] } } };
  return withFlows(append(replace(program, "T", element), end("X")), flow("fx", "T", "X"));
};

/** An Error End needs its code (`throw.error.withoutCode`). */
const errorThrow: Json = { error: { payload: { code: "E1", message: null } } };

const jobRows: Row[] = [
  // CIB never parses a Link throw's marks (`BpmnParse.java:1616-1628`) and stands the catch's jobs, which the kernel's
  // link arrival never reaches.
  { code: "job.asynchronous.link", description: "a throwing Link marked asyncBefore", mutate: linkPair({ asyncBefore: true }, {}), control: linkPair({}, {}) },
  { code: "job.asynchronous.link", description: "a throwing Link marked asyncAfter", mutate: linkPair({ asyncAfter: true }, {}), control: linkPair({}, {}) },
  { code: "job.asynchronous.link", description: "a catching Link marked asyncBefore", mutate: linkPair({}, { asyncBefore: true }), control: linkPair({}, {}) },
  { code: "job.asynchronous.link", description: "a catching Link marked asyncAfter", mutate: linkPair({}, { asyncAfter: true }), control: linkPair({}, {}) },
  // CIB stands an armed catch's asyncBefore job without a flow, at the firing (D4); its asyncAfter stands its jobs.
  {
    code: "job.asynchronous.eventBasedTarget", description: "an Event-Based Gateway's target marked asyncBefore",
    mutate: armedWith({ asyncBefore: true }), control: armedWith({ asyncAfter: true }),
  },
  // Per kind (D5): a Terminate or Cancel End interrupts its flow scope before its asyncBefore job stands, an Error End's
  // asyncAfter stands a job only when the Error is uncaught.
  { code: "job.asynchronous.event", description: "a Terminate End marked asyncBefore", mutate: endThrowing(terminateThrow, { asyncBefore: true }), control: endThrowing(terminateThrow, {}) },
  { code: "job.asynchronous.event", description: "a Terminate End marked asyncAfter", mutate: endThrowing(terminateThrow, { asyncAfter: true }), control: endThrowing(terminateThrow, {}) },
  { code: "job.asynchronous.event", description: "an Error End marked asyncAfter", mutate: endThrowing(errorThrow, { asyncAfter: true }), control: endThrowing(errorThrow, {}) },
  // CIB parses these Events as scopes (`BpmnParse.java:1531`, `:1642`, `:3200`), whose finish job's run destroys state
  // the kernel does not hold (D2).
  {
    code: "job.asynchronous.noOutflowScope", description: "an intermediate catch with no outgoing flow marked asyncAfter",
    mutate: childEvent(withEventEnvelope(catchEvent("C", duration("PT1S"), [], "T"), { asyncAfter: true })),
    control: childEvent(catchEvent("C", duration("PT1S"), [], "T")),
  },
  {
    code: "job.asynchronous.noOutflowScope", description: "a Compensation throw with no outgoing flow marked asyncAfter",
    mutate: childEvent(withEventEnvelope(throwing("C", compensateAll, "T"), { asyncAfter: true })),
    control: childEvent(throwing("C", compensateAll, "T")),
  },
  {
    code: "job.asynchronous.noOutflowScope", description: "a Compensation End marked asyncAfter",
    mutate: childEvent(withEventEnvelope(end("C", compensateAll, "T"), { asyncAfter: true })),
    control: childEvent(end("C", compensateAll, "T")),
  },
  // CIB creates a scope Event's after jobs in the reverse of the flows' order, the kernel in their order (probes of
  // 2026-12-11); a single flow is admitted.
  {
    code: "job.asynchronous.scopeOutflows", description: "an intermediate catch with two outgoing flows marked asyncAfter",
    mutate: forked({ asyncAfter: true }), control: forked({ asyncBefore: true }),
  },
  // `Laws.State.EventsMarkedByJobs`: an asyncBefore no flow arrives at stands no job.
  {
    code: "job.asynchronous.implicitStart", description: "a catch no flow enters, marked asyncBefore",
    mutate: unentered({ asyncBefore: true }), control: unentered({}),
  },
  // R-36: so `boundaryMarks` reads a Gateway's marks as none, as every one it reaches stands a job.
  {
    code: "job.asynchronous.implicitStart", description: "a Gateway no flow enters, marked asyncBefore",
    mutate: unenteredGateway({ asyncBefore: true }), control: unenteredGateway({ asyncAfter: true }),
  },
  // CIB runs a compensation boundary's handler through its association and takes no flow from it (D12, inferred).
  {
    code: "job.asynchronous.compensationBoundary", description: "a compensation boundary marked asyncAfter",
    mutate: compensationBoundary({ asyncAfter: true }), control: compensationBoundary({}),
  },
];

refusalTests("event jobs", jobRows);

const marked = (over: Json, mutate: (marks: Json) => (program: Json) => Json) => mutate(over)(base());

test("an intermediate catch, an intermediate throw and an End stand their marks as jobs, under either schedule", () => {
  for (const marks of [{ asyncBefore: true }, { asyncAfter: true }, { asyncBefore: true, asyncAfter: true }]) {
    for (const schedule of ["orderInvariant", "declarationDepthFirst"]) {
      const options = (program: Json): Json => withOptions(program, { branchSchedule: schedule });
      assert.equal(refusalOf(options(marked(marks, catchWith))), null, `catch ${JSON.stringify(marks)} ${schedule}`);
      assert.equal(refusalOf(options(marked(marks, throwWith))), null, `throw ${JSON.stringify(marks)} ${schedule}`);
      assert.equal(refusalOf(options(marked(marks, endWith))), null, `End ${JSON.stringify(marks)} ${schedule}`);
    }
  }
});

test("an asyncAfter with no outgoing flow stands a finish job on an Event CIB keeps as no scope", () => {
  // An Event-Based Gateway's arm is no scope of its own (`BpmnParse.java:1527-1528`), nor is a None throw.
  const armedEnd = (program: Json): Json => withOptions(armedWith({ asyncAfter: true })(program), { levelEnd: "implicit", eventOutflow: "endsPath" });
  const unended = (program: Json): Json => ({ ...armedEnd(program), flows: (armedEnd(program).flows as Json[]).filter((entry) => entry.id !== "E_toEnd") });
  assert.equal(refusalOf(unended(base())), null);
  assert.equal(refusalOf(childEvent(withEventEnvelope(throwing("C", "none", "T"), { asyncAfter: true }))(base())), null);
});

test("an Escalation End and a Signal End stand their marks as jobs", () => {
  const escalation: Json = { escalation: { payload: { code: "X" } } };
  for (const marks of [{ asyncBefore: true }, { asyncAfter: true }]) {
    assert.equal(refusalOf(endThrowing(escalation, marks)(base())), null);
  }
});

test("a boundary's asyncAfter and a Gateway's marks stand their jobs, under either schedule (R-36)", () => {
  // The Event-Based Gateway's asyncBefore stands one job per arrival; only its asyncAfter is CIB's deployment error.
  // A pass-through Gateway needs `GatewayFlows.passThrough`, which no order-invariant profile selects, so it stands beside the fork.
  const both = ["orderInvariant", "declarationDepthFirst"];
  const gatewayMarks = [{ asyncBefore: true }, { asyncAfter: true }, { asyncBefore: true, asyncAfter: true }];
  const positions: Array<[string, (marks: Json) => (program: Json) => Json, Json[], string[]]> = [
    ["boundary", boundaryWith, [{ asyncAfter: true }], both],
    ["Gateway", forkWith, gatewayMarks, both],
    ["pass-through Gateway", gatewayWith, gatewayMarks, ["declarationDepthFirst"]],
    ["Event-Based Gateway", eventGatewayWith, [{ asyncBefore: true }], both],
  ];
  for (const [name, mutate, all, schedules] of positions) {
    for (const marks of all) {
      for (const schedule of schedules) {
        const program = withOptions(marked(marks, mutate), { branchSchedule: schedule });
        assert.equal(refusalOf(program), null, `${name} ${JSON.stringify(marks)} ${schedule}`);
      }
    }
  }
});
