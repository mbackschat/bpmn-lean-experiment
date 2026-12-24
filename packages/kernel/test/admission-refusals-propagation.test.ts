/**
 * Refusal tests of `admission/propagation.ts`: an End Event throws only what `feature/propagation.ts` raises. An Error
 * message must be literal, a Compensation names an Activity visible from it and waits for its handlers, a Message throw runs only in
 * CIB's forms and carries no Data Input Associations, and a Signal throw carries `camunda:in` copies and a business key only where a Signal carries variables.
 * An intermediate throw raises no Error, ends no Process and cancels no Transaction, and no throw carries a definition BPMN does not list for its position.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, allVariables, append, base, boundary, compensationTrigger, computed, continuingBoundaries, copies, duration, end, structuredMapping, eventSubProcess, flow, literalValue, mapping, qName,
  refusalOf, refusalTests, replace, scope, start, task, terminateThrow, text, throwing as intermediateThrow, unlisted, variable,
  withEventEnvelope, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import { UnlistedThrow } from "./lean-paired.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

/** `E` becomes an End Event throwing `record`. */
const throwing = (record: Json | string) => (program: Json): Json => replace(program, "E", end("E", record));

const errorThrow = (message: Json | null): Json => ({ error: { payload: { code: "Failure", message } } });
/** `event` naming the reusable definitions `refs` (`eventDefinitionRef`). */
const referencing = (event: Json, refs: string[]): Json => {
  const body = event.event as Json;
  return { event: { ...body, payload: { ...(body.payload as Json), definitionRefs: refs } } };
};
/** `T` becomes a Transaction whose start `XS` reaches a Cancel End `X`, with the boundaries `envelope` names. */
const cancelling = (envelope: Json) => (program: Json): Json =>
  continuingBoundaries(withFlows(append(task(scope("T", { transaction: { payload: { method: "compensate" } } }, {}, envelope))(program),
    start("XS", null, [], "T"), end("X", "cancel", "T")), flow("fx", "XS", "X")));
/** A Transaction whose Cancel End its Cancel boundary `XB` catches. */
const cancelledTransaction = cancelling({ boundaries: [boundary("XB", "cancel")] });

/** `T` becomes an intermediate throw Event throwing `record`. */
const throwingOnTheWay = (record: Json | string) => task(intermediateThrow("T", record));

/** `cancelledTransaction` whose start `XS` reaches an intermediate Cancel throw `X`, then a None End `XE`. */
const cancelledOnTheWay = (program: Json): Json =>
  continuingBoundaries(withFlows(append(task(scope("T", { transaction: { payload: { method: "compensate" } } }, {}, { boundaries: [boundary("XB", "cancel")] }))(program),
    start("XS", null, [], "T"), intermediateThrow("X", "cancel", "T"), end("XE", "none", "T")), flow("fx", "XS", "X"), flow("fe", "X", "XE")));

/** A Signal throw with `over` replacing its fields. */
const signalThrow = (over: Json): Json => ({
  signal: {
    payload: { signalRef: qName("Sig"), name: text("S"), businessKey: null, asynchronous: false, ...over,
      payload: copies((over.payload ?? []) as Json[]) },
  },
});

/** A Message throw bound to `binding`, or unbound, with `payload` as its Data Input Associations. */
const messageThrow = (binding: Json | null, payload: Json[] = [], over: Json = {}): Json =>
  ({ message: { payload: { binding, messageRef: null, operationRef: null, keyed: false, delegateRoot: null, fields: [], payload, implementation: null, resultVariable: null, properties: [], connector: null, ...over } } });
const binding: Json = { protocol: "urn:p", operation: "urn:send" };
/** The profile selection that runs CIB's Message throw forms (CIB-EXT-0039, CIB-INT-0027). */
const cibForms: Json = { messageThrowForms: "cibForms" };

/** The profile selection under which a Signal carries variables read at the Events level (CIB-EXT-0040, CIB-EXT-0043). */
const carrying: Json = { signalPayload: "variables", evaluator: "juel" };

const compensation = (over: Json): Json => ({ compensation: { payload: { activity: null, waitForCompletion: true, ...over } } });

/**
 * `T` becomes a Sub-Process `XS -> U -> XE` holding the Event Sub-Process `K` started by `trigger`, whose start `KS`
 * reaches an End `KE` throwing Compensation of `target`. An interrupting Event Sub-Process is an abnormal scope end, so
 * the profile that completes normally is selected.
 */
const throwingInEventSubProcess = (trigger: Json | string, target: string) => (program: Json): Json =>
  withFlows(append(task(scope("T", "embedded"))(withOptions(program, { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })),
    start("XS", null, [], "T"), activity("U", "manual", {}, "T"), end("XE", "none", "T"),
    scope("K", eventSubProcess(trigger, true), {}, {}, "T"), start("KS", trigger, [], "K"), end("KE", compensation({ activity: target }), "K")),
  flow("xu", "XS", "U"), flow("ux", "U", "XE"), flow("kk", "KS", "KE"));
/** The profile selection resolving a reference from any Event Sub-Process at its parent's level (CIB-EXT-0047). */
const parentLevel: Json = { compensationReferenceScope: "eventSubProcessParent" };
/** `T` becomes a Sub-Process `XS -> U -> XE`; `E` throws Compensation of `target`. */
const throwingBeside = (target: string) => (program: Json): Json =>
  withFlows(append(task(scope("T", "embedded"))(throwing(compensation({ activity: target }))(program)),
    start("XS", null, [], "T"), activity("U", "manual", {}, "T"), end("XE", "none", "T")),
  flow("xu", "XS", "U"), flow("ux", "U", "XE"));

export const rows: readonly Row[] = [
  {
    code: "throw.intermediate.error",
    description: "an intermediate Error throw",
    mutate: throwingOnTheWay(errorThrow(text("failed"))),
    control: throwing(errorThrow(text("failed"))),
  },
  // Definitions the BPMN 2.0.2 tables do not list for a throw (`UnlistedThrow`), refused under every profile.
  { code: "throw.timer", description: "a Timer End Event (Table 10.88)", mutate: throwing(unlisted(UnlistedThrow.Timer)), control: throwing("none") },
  { code: "throw.condition", description: "a Conditional End Event", mutate: throwing(unlisted(UnlistedThrow.Condition)), control: throwing("none") },
  { code: "throw.link", description: "a Link End Event", mutate: throwing(unlisted(UnlistedThrow.Link)), control: throwing("none") },
  {
    code: "throw.timer",
    description: "an intermediate Timer throw (Table 10.89 lists a Timer as a catch)",
    mutate: throwingOnTheWay(unlisted(UnlistedThrow.Timer)),
    control: throwingOnTheWay("none"),
  },
  {
    code: "throw.condition",
    description: "an intermediate Conditional throw",
    mutate: throwingOnTheWay(unlisted(UnlistedThrow.Condition)),
    control: throwingOnTheWay("none"),
  },
  {
    code: "throw.intermediate.terminate",
    description: "an intermediate Terminate throw",
    mutate: throwingOnTheWay(terminateThrow),
    control: throwing(terminateThrow),
  },
  {
    code: "throw.intermediate.cancel",
    description: "an intermediate Cancel throw in a Transaction with a Cancel boundary",
    mutate: cancelledOnTheWay,
    control: cancelledTransaction,
  },
  {
    code: "throw.error.message",
    description: "an Error whose message is an expression",
    mutate: throwing(errorThrow(computed(variable("reason")))),
    control: throwing(errorThrow(text("failed"))),
  },
  {
    code: "throw.message.unbound",
    description: "a Message throw without a binding under the standards reading",
    mutate: throwing(messageThrow(null)),
    control: (program) => withOptions(throwing(messageThrow(null))(program), cibForms),
  },
  {
    code: "throw.message.bound",
    description: "a Message throw bound to a handler under the standards reading",
    mutate: throwing(messageThrow(binding)),
    control: (program) => withOptions(throwing(messageThrow(binding))(program), cibForms),
  },
  {
    code: "throw.message.unboundImplementation",
    description: "a bound Message throw whose handler no binding matched, under CIB's forms",
    mutate: (program) => withOptions(throwing(messageThrow({ protocol: "##WebService", operation: "" }))(program), cibForms),
    control: (program) => withOptions(throwing(messageThrow(binding))(program), cibForms),
  },
  {
    code: "throw.message.unboundImplementation",
    description: "a Message throw its delegate expression keys, under CIB's forms without handler keys",
    mutate: (program) => withOptions(throwing(messageThrow(binding, [], { keyed: true }))(program), cibForms),
    control: (program) => withOptions(throwing(messageThrow(binding, [], { keyed: true }))(program), { ...cibForms, implementationKeys: "opaque" }),
  },
  ...([
    ["throw.message.implementation", "a Message throw implemented by a Java class", { implementation: "class" }, {}],
    ["throw.message.resultVariable", "a Message throw writing its delegate's result to a variable", { resultVariable: "r" }, {}],
    ["throw.message.ioMapping", "a Message throw with CIB input parameters", {}, { inputs: [mapping("a", literalValue({ kind: "string", value: "1" }), "ioParameter")] }],
    ["throw.message.ioMapping", "a Message throw with CIB output parameters", {}, { outputs: [mapping("a", variable("b"), "ioParameter")] }],
    // The structured parameter is one of the Event's outputs, so its parameters are not empty (R-A Q1).
    ["throw.message.ioMapping", "a Message throw whose only output parameter is structured", {}, {
      outputs: [structuredMapping("totals", [{ value: { body: variable("b") } }, { list: { items: [0] } }])],
    }],
    ["throw.message.asynchronous", "a Message throw with an asynchronous continuation before it", {}, { asyncBefore: true }],
    ["throw.message.asynchronous", "a Message throw with an asynchronous continuation after it", {}, { asyncAfter: true }],
    ["throw.message.field", "a Message throw injecting a field into its delegate", { fields: [{ name: "to", stringValue: "ops", expression: null }] }, {}],
  ] as const).map(([code, description, fact, event]): Row => ({
    code,
    description: `${description}, which CIB would run, under CIB's forms too`,
    mutate: (program) => withOptions(replace(program, "E", withEventEnvelope(end("E", messageThrow(binding, [], fact)), event)), cibForms),
    control: (program) => withOptions(throwing(messageThrow(binding))(program), cibForms),
  })),
  {
    // CIB hands a Message throw's `camunda:properties` only to an external task's worker (`BpmnParse.java:2553-2561`),
    // and a throw declaring a `camunda:type` is refused whole; beside a delegate expression they are read nowhere.
    code: "throw.message.implementation",
    description: "a Message throw declaring camunda:type, with camunda:properties, against a delegate-bound one with them",
    mutate: (program) => withOptions(throwing(messageThrow(binding, [], { implementation: "type", properties: [{ name: "k", value: "v" }] }))(program), cibForms),
    control: (program) => withOptions(throwing(messageThrow(binding, [], { properties: [{ name: "k", value: "v" }] }))(program), cibForms),
  },
  {
    // CIB runs a Message definition's `camunda:connector` as a Service Task's (R-39), before anything else the throw holds.
    code: "throw.message.connector",
    description: "a Message throw whose definition holds a camunda:connector, against the same delegate-bound throw without it",
    mutate: (program) => withOptions(throwing(messageThrow(binding, [], { connector: { id: "c", inputs: [], outputs: [] } }))(program), cibForms),
    control: (program) => withOptions(throwing(messageThrow(binding))(program), cibForms),
  },
  {
    code: "throw.message.payload",
    description: "a Message throw's Data Input Associations, under CIB's forms too",
    mutate: (program) => withOptions(throwing(messageThrow(binding, [mapping("m", variable("order"), "dataAssociation")]))(program), cibForms),
    control: (program) => withOptions(throwing(messageThrow(binding))(program), cibForms),
  },
  {
    code: "signal.unspecified",
    description: "a Signal throw without a signalRef",
    mutate: throwing(signalThrow({ signalRef: null })),
    control: throwing(signalThrow({})),
  },
  {
    code: "throw.signal.asynchronous",
    description: "an asynchronous Signal throw",
    mutate: throwing(signalThrow({ asynchronous: true })),
    control: throwing(signalThrow({})),
  },
  {
    code: "throw.signal.localVariables",
    description: "a Signal throw copying only local variables",
    mutate: throwing(signalThrow({ payload: [allVariables(true)] })),
    control: (program) => throwing(signalThrow({ payload: [allVariables()] }))(withOptions(program, carrying)),
  },
  {
    code: "throw.signal.dataInput",
    description: "a Signal throw with a Data Input Association",
    mutate: (program) => throwing(signalThrow({ payload: [mapping("x", variable("y"), "dataAssociation")] }))(withOptions(program, carrying)),
    control: (program) => throwing(signalThrow({ payload: [mapping("x", variable("y"), "callVariable")] }))(withOptions(program, carrying)),
  },
  {
    // CIB-LIM-0074: a Signal throw's `camunda:in` copies pass CIB's call-parameter validation (`BpmnParse.java:3550`).
    code: "deployment.copy.emptySource",
    description: "a Signal throw copying the variable of an empty source, under CIB's deployment errors",
    mutate: (program) => throwing(signalThrow({ payload: [mapping("x", variable(""), "callVariable")] }))(
      withOptions(program, { ...carrying, deploymentErrors: "cibDeployment" })),
    control: (program) => throwing(signalThrow({ payload: [mapping("x", variable(""), "callVariable")] }))(withOptions(program, carrying)),
  },
  {
    code: "throw.signal.payload",
    description: "a Signal throw copying variables where a Signal carries no data",
    mutate: throwing(signalThrow({ payload: [mapping("x", variable("y"), "callVariable")] })),
    control: (program) => throwing(signalThrow({ payload: [mapping("x", variable("y"), "callVariable")] }))(withOptions(program, carrying)),
  },
  {
    code: "throw.signal.payload",
    description: "a Signal throw copying every variable where a Signal carries no data",
    mutate: throwing(signalThrow({ payload: [allVariables()] })),
    control: (program) => throwing(signalThrow({ payload: [allVariables()] }))(withOptions(program, carrying)),
  },
  {
    code: "throw.signal.businessKey",
    description: "a Signal throw with a business key where a Signal carries no data",
    mutate: throwing(signalThrow({ businessKey: literalValue({ kind: "string", value: "K" }) })),
    control: (program) => throwing(signalThrow({ businessKey: literalValue({ kind: "string", value: "K" }) }))(withOptions(program, carrying)),
  },
  {
    code: "value.double",
    description: "a Signal throw whose business key is a literal Double",
    mutate: (program) => throwing(signalThrow({ businessKey: literalValue({ kind: "double", bits: "4607182418800017408" }) }))(withOptions(program, carrying)),
    control: (program) => throwing(signalThrow({ businessKey: literalValue({ kind: "integer", value: 1 }) }))(withOptions(program, carrying)),
  },
  {
    code: "value.opaque",
    description: "a Signal throw whose business key is a literal List holding an opaque value",
    mutate: (program) => throwing(signalThrow({ businessKey: literalValue({ kind: "list", value: [{ kind: "opaque", type: "json", digest: "d", size: 1 }] }) }))(withOptions(program, carrying)),
    control: (program) => throwing(signalThrow({ businessKey: literalValue({ kind: "list", value: [{ kind: "string", value: "d" }] }) }))(withOptions(program, carrying)),
  },
  {
    code: "throw.signal.businessKey",
    description: "a Signal throw whose business key expression lies outside the Events level",
    mutate: (program) => throwing(signalThrow({ businessKey: variable("key") }))(withOptions(program, { signalPayload: "variables" })),
    control: (program) => throwing(signalThrow({ businessKey: variable("key") }))(withOptions(program, carrying)),
  },
  {
    code: "signal.unnamed",
    description: "a Signal throw without a name, where names address Signals",
    mutate: (program) => throwing(signalThrow({ name: null }))(withOptions(program, { signalNames: "addresses", branchSchedule: "declarationDepthFirst" })),
    control: (program) => throwing(signalThrow({}))(withOptions(program, { signalNames: "addresses", branchSchedule: "declarationDepthFirst" })),
  },
  {
    // BPMN 2.0.2 Table 10.94 types `activityRef` as an Activity; CIB-EXT-0046 compensates nothing for any other element.
    code: "throw.compensation.notActivity",
    description: "a Compensation naming a Start Event of its level",
    mutate: throwing(compensation({ activity: "S" })),
    control: throwing(compensation({ activity: "T" })),
  },
  {
    code: "throw.compensation.activityLevel",
    description: "a Compensation naming an Activity inside a Sub-Process of its level",
    mutate: throwingBeside("U"),
    control: throwingBeside("T"),
  },
  {
    // BPMN 2.0.2 Tables 10.88 and 10.89: a Compensation Event Sub-Process sees its parent's level.
    code: "throw.compensation.notActivity",
    description: "a Compensation in a Compensation Event Sub-Process naming a Start Event of its parent's level",
    mutate: throwingInEventSubProcess(compensationTrigger, "XS"),
    control: throwingInEventSubProcess(compensationTrigger, "U"),
  },
  {
    code: "throw.compensation.activityLevel",
    description: "a Compensation in a Timer Event Sub-Process naming an Activity of its parent's level, unless CIB-EXT-0047 is selected",
    mutate: throwingInEventSubProcess(duration("PT1S"), "U"),
    control: (program) => throwingInEventSubProcess(duration("PT1S"), "U")(withOptions(program, parentLevel)),
  },
  {
    code: "throw.compensation.asynchronous",
    description: "a Compensation that does not wait for its handlers",
    mutate: throwing(compensation({ waitForCompletion: false })),
    control: throwing(compensation({})),
  },
  {
    code: "throw.cancel.outsideTransaction",
    description: "a Cancel End outside a Transaction",
    mutate: throwing("cancel"),
    control: cancelledTransaction,
  },
  {
    // BPMN 2.0.2 §10.3.5: the Cancel boundary directs the flow after the cancellation; CIB rolls back (CIB-LIM-0043).
    code: "throw.cancel.uncaught",
    description: "a Cancel End whose Transaction has no Cancel boundary",
    mutate: cancelling({ boundaries: [boundary("XB", duration("PT1S"))] }),
    control: cancelledTransaction,
  },
  // A thrown Error or Escalation without a code (A1.3).
  {
    code: "throw.error.withoutCode",
    description: "an End Event throwing an Error with no error reference",
    mutate: throwing({ error: { payload: { code: null, message: null } } }),
    control: throwing(errorThrow(null)),
  },
  {
    // CIB-LIM-0121: CIB refuses deploying an Error End whose Error's code is empty (`BpmnParse.java:3146-3152`).
    code: "deployment.throw.error.emptyCode",
    description: "an End Event throwing an Error whose code is empty, under CIB's deployment errors",
    mutate: (program) => throwing({ error: { payload: { code: "", message: null } } })(withOptions(program, { deploymentErrors: "cibDeployment" })),
    control: throwing({ error: { payload: { code: "", message: null } } }),
  },
  {
    code: "throw.escalation.withoutCode",
    description: "an End Event throwing an Escalation with no escalation reference",
    mutate: throwing({ escalation: { payload: { code: null } } }),
    control: throwing({ escalation: { payload: { code: "Warning" } } }),
  },
  {
    // CIB-LIM-0198: a catcher's code variable would write the code as a String, which lies in the value domain only up
    // to `Bounds.textBytes` (1,024 UTF-8 bytes by default).
    code: "throw.error.textOutsideDomain",
    description: "an End Event throwing an Error whose code is longer than a String value may be",
    mutate: throwing({ error: { payload: { code: "c".repeat(1025), message: null } } }),
    control: throwing({ error: { payload: { code: "c".repeat(1024), message: null } } }),
  },
  {
    code: "throw.error.textOutsideDomain",
    description: "an End Event throwing an Error whose literal message is longer than a String value may be",
    mutate: throwing(errorThrow(text("m".repeat(1025)))),
    control: throwing(errorThrow(text("m".repeat(1024)))),
  },
  {
    code: "throw.escalation.codeOutsideDomain",
    description: "an End Event throwing an Escalation whose code is longer than a String value may be",
    mutate: throwing({ escalation: { payload: { code: "c".repeat(1025) } } }),
    control: throwing({ escalation: { payload: { code: "c".repeat(1024) } } }),
  },
  {
    code: "event.definitionRef",
    description: "an End Event naming a reusable definition, which pinned CIB runs as a None End (CIB-LIM-0008)",
    mutate: (program) => replace(program, "E", referencing(end("E", terminateThrow), ["Tt"])),
    control: throwing(terminateThrow),
  },
];

refusalTests("propagation", rows);

/** `T` becomes a Multiple intermediate throw Event of `record` and then `alternatives`. */
const throwingMultiple = (record: Json | string, alternatives: Array<Json | string>) => (program: Json): Json => {
  const element = intermediateThrow("T", record);
  const body = element.event as Json;
  return task({ event: { ...body, payload: { ...(body.payload as Json), alternativeThrows: alternatives } } })(program);
};

// Every definition of a Multiple intermediate throw is read for what only an End may throw, not only the first, so a
// Terminate among its later definitions is named as such rather than as one more definition.
test("propagation: a Multiple intermediate throw is refused for an End-only definition wherever it stands among its definitions", () => {
  const signalled = signalThrow({});
  assert.equal(refusalOf(throwingMultiple(terminateThrow, [signalled])(base())), "throw.intermediate.terminate");
  assert.equal(refusalOf(throwingMultiple(signalled, [terminateThrow])(base())), "throw.intermediate.terminate");
  assert.equal(refusalOf(throwingMultiple(signalled, [signalled])(base())), "event.multipleDefinitions");
});
