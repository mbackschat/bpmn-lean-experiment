/**
 * Refusal tests of `admission/scopes.ts`: a Scope the kernel can begin and run. A Scope without a none start Event
 * begins only Activities, a Transaction runs the compensate method, an Event Sub-Process carries no loop and no
 * parameters, a local variable needs the input mapping that gives it its initial value, and a compensation handler sits
 * beside its subject or inside it (`admission/flow.ts` `handlerReference`, `compensation.handlerPlacement`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, append, base, beginning, boundary, compensationTrigger, definitionRef, duration, elementId, end, endAfter, eventSubProcess, withEventSubProcessStart, flow, gateway, loop,
  mapping, receiveWork, refusalOf, refusalTests, replace, scope, simpleBoolean, start, task, userWork, variable, wired, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

/** `T` becomes an embedded Sub-Process holding `children`, which are given the parent `T`. */
const embedding = (...children: Json[]) => (program: Json): Json =>
  append(task(scope("T", "embedded", { children: children.map((child) => elementId(child)) }))(program), ...children);

/** A child with no incoming flow, which the Scope's implicit start begins. */
const unconnected = { incoming: [], outgoing: [] };
const noneStart = start("SS", null, [], "T");

const transaction = (method: Json | string) => beginning(task(scope("T", { transaction: { payload: { method } } })));
const compatibility: Json = { transactionMethods: "compatibilityAsCompensate" };

const compensate: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };

/** `T` becomes an Event Sub-Process started by a Timer, with the boundaries `env` names. */
const timerEventSubProcess = (env: Json = {}) => (program: Json): Json =>
  withEventSubProcessStart(task(scope("T", eventSubProcess(duration("PT1S"), false), {}, env))(program), "T");

/** `T` becomes a Scope of `kind` with the envelope `env`, declaring the local `local` when `env` has inputs. */
const parameterized = (kind: Json | string, env: Json) =>
  beginning(task(scope("T", kind, { localVariables: env.inputs === undefined ? [] : ["local"] }, env)));
const timerStart = eventSubProcess(duration("PT1S"), false);
const inputParameter: Json = { inputs: [mapping("local", variable("y"))] };
const outputParameter: Json = { outputs: [mapping("out", variable("y"))] };

/**
 * `T` becomes a Sub-Process `XS -> U -> XE` whose User Task `U` is compensable by the unconnected handler `H` inside
 * it; `over` overrides the Sub-Process's own envelope.
 */
const retaining = (over: Json = {}) => (program: Json): Json =>
  withFlows(append(task(scope("T", "embedded", {}, over))(program),
    start("XS", null, [], "T"), activity("U", userWork(), { compensationHandlers: ["H"] }, "T"), end("XE", "none", "T"),
    activity("H", "manual", { forCompensation: true }, "T")), flow("xu", "XS", "U"), flow("ux", "U", "XE"));

/**
 * `retaining`, its subject `U`'s Association to `H` declared in `container`, or in the program's root Process; beside
 * `T` a Sub-Process `P` and a called Process `Q`, which may declare it instead.
 */
const associating = (container: Json | null) => (program: Json): Json => {
  const retained = retaining()(program);
  const root = { process: { id: (retained.identity as Json).processId as string } };
  return {
    ...endAfter(append(replace(retained, "U", activity("U", userWork(), {
      compensationHandlers: ["H"], compensationAssociations: [{ handler: "H", declaredIn: container ?? root }],
    }, "T")), scope("P", "embedded"), activity("PTask", "manual", unconnected, "P"), start("QS")), "QS"),
    processes: [{ definition: definitionRef("Q"), children: ["QS", "QSEnd"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  };
};

/** `E` becomes a Compensation End beside the Sub-Process. */
const compensatingEnd = (program: Json): Json => replace(program, "E", end("E", compensate));

/** `program` beside an Event Sub-Process `V` that a Timer starts, `VS -> VE`, whose End throws `record`. */
const eventSubProcessEnding = (record: Json | string, program: Json): Json =>
  withFlows(append(program, scope("V", timerStart), start("VS", duration("PT1S"), [], "V"), end("VE", record, "V")), flow("vv", "VS", "VE"));

/**
 * `T` becomes an Event Sub-Process `XS -> U -> XE` that a Timer starts, whose User Task `U` is compensable by `H` inside
 * it and whose End throws untargeted Compensation.
 */
const recoveringItself = (interrupting: boolean) => (program: Json): Json =>
  withFlows(append(task(scope("T", eventSubProcess(duration("PT1S"), interrupting)))(withOptions(program, { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })),
    start("XS", duration("PT1S"), [], "T"), activity("U", userWork(), { compensationHandlers: ["H"] }, "T"), end("XE", compensate, "T"),
    activity("H", "manual", { forCompensation: true }, "T")), flow("xu", "XS", "U"), flow("ux", "U", "XE"));

/**
 * `T` becomes a Transaction `XS -> P -> X` whose Cancel End `X` its Cancel boundary `XB` catches, and `P` a Sub-Process
 * `PS -> W -> PE` without a handler whose User Task `W` is compensable by `HW`.
 */
const cancellingAfterRetaining = (program: Json): Json =>
  withFlows(append(task(scope("T", { transaction: { payload: { method: "compensate" } } }, {}, { boundaries: [boundary("XB", "cancel")] }))(program),
    start("XS", null, [], "T"), scope("P", "embedded", {}, {}, "T"), end("X", "cancel", "T"),
    start("PS", null, [], "P"), activity("W", userWork(), { compensationHandlers: ["HW"] }, "P"), end("PE", "none", "P"),
    activity("HW", "manual", { forCompensation: true }, "P")),
  flow("xp", "XS", "P"), flow("px", "P", "X"), flow("pw", "PS", "W"), flow("wp", "W", "PE"), flow("xb", "XB", "E"));

/** `T` hands its records to its handler `K`, a Sub-Process `KS -> KE` whose End throws `record`. */
const handledScope = (record: Json | string) => (program: Json): Json =>
  withFlows(append(retaining({ compensationHandlers: ["K"] })(program),
    scope("K", "embedded", {}, { forCompensation: true }), start("KS", null, [], "K"), end("KE", record, "K")), flow("kk", "KS", "KE"));

/**
 * `T` becomes a User Task compensable by `HT`, whose Timer boundary `BT` leads to `B`, a User Task compensable by `HB`
 * that leads to `E`; `alsoFromTask` adds a flow from `T` itself to `B`. Under `merging` both lead to an Exclusive Gateway
 * `G` that leads to `B`, or to `E` when its condition holds, so it splits where only the boundary enters it.
 */
const boundaryConnected = (alsoFromTask: boolean, merging = false) => (program: Json): Json => {
  const into = merging ? "G" : "B";
  return withFlows(append(task(activity("T", userWork(), { compensationHandlers: ["HT"], boundaries: [boundary("BT", duration("PT1S"))] }))(program),
    activity("B", userWork(), { compensationHandlers: ["HB"] }), activity("HT", "manual", { compensationAssociations: [], forCompensation: true }), activity("HB", "manual", { compensationAssociations: [], forCompensation: true }),
    ...(merging ? [gateway("G", { exclusive: { candidates: ["ge"], default: "gb" } })] : [])),
  flow("bb", "BT", into), flow("be", "B", "E"), ...(merging ? [flow("gb", "G", "B"), flow("ge", "G", "E", simpleBoolean())] : []),
  ...(alsoFromTask ? [flow("tb", "T", into)] : []));
};

/**
 * `T` becomes a User Task compensable by the unconnected handler `H`, which sits in the called process `Q`, or beside
 * `T` under `beside`.
 */
const calledHandler = (beside: boolean) => (program: Json): Json => ({
  ...endAfter(append(task(activity("T", userWork(), { compensationHandlers: ["H"] }))(program), activity("H", "manual", { compensationAssociations: [], forCompensation: true }),
    start("QS")), "QS"),
  processes: [{ definition: definitionRef("Q"), children: beside ? ["QS", "QSEnd"] : ["QS", "QSEnd", "H"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
});

/** The program with its handler `H` moved to Process level. */
const handlerOutside = (program: Json): Json =>
  append({ ...program, elements: (program.elements as Json[]).filter((entry) => elementId(entry) !== "H") },
    activity("H", "manual", { forCompensation: true }));

/** `retaining`, with its handler `H` moved out of `T` to Process level. */
const outerHandler = (program: Json): Json => handlerOutside(retaining()(program));

/** `T` becomes a User Task compensable by `H`, which sits in the Sub-Process `P` beside `T`, or beside `T` under `beside`. */
const nestedHandler = (beside: boolean) => (program: Json): Json =>
  append(task(activity("T", userWork(), { compensationHandlers: ["H"] }))(program),
    scope("P", "embedded", {}, { forCompensation: true }), activity("PTask", "manual", unconnected, "P"),
    activity("H", "manual", { forCompensation: true }, beside ? null : "P"));

/**
 * `T` becomes an embedded Sub-Process `XS -> XE` whose handler is the Compensation Event Sub-Process `K` inside it,
 * `KS -> KSEnd`.
 */
const compensationEventSubProcess = (program: Json): Json =>
  endAfter(withFlows(append(task(scope("T", "embedded", {}, { compensationHandlers: ["K"] }))(program),
    start("XS", null, [], "T"), end("XE", "none", "T"),
    scope("K", eventSubProcess(compensationTrigger, true), {}, {}, "T"), start("KS", compensationTrigger, [], "K")),
  flow("xx", "XS", "XE")), "KS");

export const rows: readonly Row[] = [
  {
    code: "scope.implicitStart",
    description: "a Scope whose implicit start would begin a Gateway",
    mutate: embedding(gateway("G", "parallel", unconnected, "T")),
    // Under the start Event the Gateway splits to two Ends, as a Gateway merges or splits (`gateway.neitherMergeNorSplit`).
    control: (program) => withFlows(embedding(gateway("G", "parallel", unconnected, "T"), noneStart, end("GA", "none", "T"), end("GB", "none", "T"))(program),
      flow("sg", "SS", "G"), flow("ga", "G", "GA"), flow("gb", "G", "GB")),
  },
  {
    code: "scope.implicitStart",
    description: "a Scope whose implicit start would begin a Receive Task",
    mutate: embedding(activity("R", receiveWork(), unconnected, "T")),
    control: embedding(activity("R", "manual", unconnected, "T")),
  },
  {
    // BPMN 2.0.2 §10.7.1: an Activity marked `isForCompensation` is outside the normal flow, named by an Association or not.
    code: "scope.implicitStart",
    description: "a Scope whose implicit start would begin a Receive Task not marked for compensation",
    mutate: embedding(activity("R", receiveWork(), unconnected, "T")),
    control: embedding(activity("R", receiveWork(), { ...unconnected, forCompensation: true }, "T"), activity("A", "manual", unconnected, "T")),
  },
  {
    // §13.3.4: a Sub-Process has one none start Event, or Activities and Gateways without incoming flow, to give a token.
    code: "scope.implicitStart",
    description: "a Scope that holds nothing",
    mutate: embedding(),
    control: embedding(activity("A", "manual", unconnected, "T")),
  },
  {
    code: "scope.implicitStart",
    description: "a Scope that holds only an Activity its entry never begins",
    mutate: embedding(activity("R", receiveWork(), { ...unconnected, forCompensation: true }, "T")),
    control: embedding(activity("R", receiveWork(), { ...unconnected, forCompensation: true }, "T"), activity("A", "manual", unconnected, "T")),
  },
  {
    code: "scope.transaction.method",
    description: "a Transaction with the store method",
    mutate: transaction("store"),
    control: transaction("compensate"),
  },
  {
    code: "scope.transaction.method",
    description: "a Transaction with a method given by URI",
    mutate: transaction({ other: { uri: "urn:method" } }),
    control: transaction("compensate"),
  },
  {
    // CIB-INT-0039: the compatibility methods run as `##Compensate`; a protocol URI stays refused (PC-TX-01).
    code: "scope.transaction.method",
    description: "a Transaction with a method given by URI, under the compatibility methods",
    mutate: (program) => withOptions(transaction({ other: { uri: "urn:method" } })(program), compatibility),
    control: (program) => withOptions(transaction("store")(program), compatibility),
  },
  {
    code: "scope.transaction.method",
    description: "a Transaction with the image method, unless the compatibility methods run",
    mutate: transaction("image"),
    control: (program) => withOptions(transaction("image")(program), compatibility),
  },
  {
    code: "scope.multiInstance",
    description: "an Event Sub-Process with a loop; a Transaction may loop",
    mutate: timerEventSubProcess({ multiInstance: loop({ outputDataItem: null }) }),
    control: beginning(task(scope("T", { transaction: { payload: { method: "compensate" } } }, {}, { multiInstance: loop({ outputDataItem: null }) }))),
  },
  {
    code: "scope.localVariableWithoutInput",
    description: "a local variable no input mapping initializes",
    mutate: task(scope("T", "embedded", { localVariables: ["local"] })),
    control: beginning(task(scope("T", "embedded", { localVariables: ["local"] }, { inputs: [mapping("local", variable("y"))] }))),
  },
  {
    code: "scope.eventSubProcess.boundary",
    description: "a boundary on an Event Sub-Process",
    mutate: timerEventSubProcess({ boundaries: [boundary("B", duration("PT1S"))] }),
    control: timerEventSubProcess(),
  },
  {
    // CIB-LIM-0059: CIB refuses `camunda:inputOutput` on an Event Sub-Process (`BpmnParse.java:4837-4840`).
    code: "scope.eventSubProcess.ioParameter",
    description: "an input parameter on an Event Sub-Process; an embedded Sub-Process may carry it",
    mutate: parameterized(timerStart, inputParameter),
    control: parameterized("embedded", inputParameter),
  },
  {
    code: "scope.eventSubProcess.ioParameter",
    description: "an output parameter on an Event Sub-Process; an embedded Sub-Process may carry it",
    mutate: parameterized(timerStart, outputParameter),
    control: parameterized("embedded", outputParameter),
  },
  {
    code: "compensation.implicit",
    description: "a compensable Task in a Sub-Process without a handler, beside a Compensation throw",
    mutate: (program) => compensatingEnd(retaining()(program)),
    control: retaining(),
  },
  {
    // CIB-INT-0036: under implicit compensation the Sub-Process keeps its records as one group.
    code: "compensation.implicit",
    description: "a compensable Task in a Sub-Process without a handler, beside a Compensation throw, unless implicit compensation groups it",
    mutate: (program) => compensatingEnd(retaining()(program)),
    control: (program) => compensatingEnd(retaining()(withOptions(program, { implicitCompensation: "everySubProcess" }))),
  },
  {
    // An Event Sub-Process's untargeted throw takes the records of the Scope holding it (COMPENSATION-SEMANTICS-SPEC I2).
    code: "compensation.implicit",
    description: "a compensable Task in a Sub-Process without a handler, beside an Event Sub-Process that throws Compensation",
    mutate: (program) => eventSubProcessEnding(compensate, retaining()(program)),
    control: (program) => eventSubProcessEnding("none", retaining()(program)),
  },
  {
    // Only a later occurrence of the Event Sub-Process finds the records an earlier one handed on, so one that
    // interrupts, which runs once, takes its own alone.
    code: "compensation.implicit",
    description: "an Event Sub-Process that compensates its own Task and may run again; one that interrupts may",
    mutate: recoveringItself(false),
    control: recoveringItself(true),
  },
  {
    // A Cancel End begins the Transaction's handlers as a Compensation throw does (BPMN 2.0.2 §10.5.5 Cancel Event).
    code: "compensation.implicit",
    description: "a compensable Task in a Sub-Process without a handler, beside a Transaction's Cancel End, unless implicit compensation groups it",
    mutate: cancellingAfterRetaining,
    control: (program) => cancellingAfterRetaining(withOptions(program, { implicitCompensation: "everySubProcess" })),
  },
  {
    // BPMN 2.0.2 §13.5.5: B's record shows that the boundary Event occurred only when B has no other way in.
    code: "compensation.dependency.boundary",
    description: "a compensable Task reached from a compensable Task's boundary and from another flow",
    mutate: boundaryConnected(true),
    control: boundaryConnected(false),
  },
  {
    // Issue #96: the path from the boundary Event runs on through Gateways, as compensation orders handlers along it.
    code: "compensation.dependency.boundary",
    description: "a compensable Task reached from a compensable Task's boundary through a merging Gateway another flow also enters",
    mutate: boundaryConnected(true, true),
    control: boundaryConnected(false, true),
  },
  {
    // CIB-LIM-0060: CIB links an Association only from a container holding both its ends (`BpmnParse.java:848-883`).
    code: "compensation.associationScope",
    description: "a compensation Association declared in a Sub-Process holding neither its boundary nor its handler",
    mutate: associating({ scope: { id: "P" } }),
    control: associating({ scope: { id: "T" } }),
  },
  {
    // No control: declared where it holds both ends, the handler outside its subject's Sub-Process is still refused, as
    // `compensation.handlerPlacement`, which the Association's scope precedes.
    code: "compensation.associationScope",
    description: "a compensation Association declared in the Sub-Process of its boundary, whose handler sits outside it",
    mutate: (program) => handlerOutside(associating({ scope: { id: "T" } })(program)),
  },
  {
    code: "compensation.associationScope",
    description: "a compensation Association declared in another Process than its boundary and handler",
    mutate: associating({ process: { id: "Q" } }),
    control: associating(null),
  },
  {
    // CIB-LIM-0060: `BpmnParse.parseAssociations` (`BpmnParse.java:848-883`) never links a handler of another process.
    code: "compensation.handlerPlacement",
    description: "a compensation handler in another process than its subject",
    mutate: calledHandler(false),
    control: calledHandler(true),
  },
  {
    code: "compensation.handlerPlacement",
    description: "a compensation handler outside the Sub-Process its subject sits in",
    mutate: outerHandler,
    control: retaining(),
  },
  {
    code: "compensation.handlerPlacement",
    description: "a compensation handler inside a Sub-Process beside its subject",
    mutate: nestedHandler(false),
    control: nestedHandler(true),
  },
];

refusalTests("scopes", rows);

test("scopes: a Sub-Process whose handler throws Compensation over the records it holds is admitted", () => {
  assert.equal(refusalOf(handledScope(compensate)(base())), null);
});

test("scopes: an element its parent does not list, or a child naming another parent, is refused as il.reference", () => {
  const wiredScope = wired(endAfter(append(task(scope("T", "embedded"))(base()), start("XS", null, [], "T")), "XS"));
  const listing = (children: string[]): Json => replace(wiredScope, "T", (() => {
    const element = (wiredScope.elements as Json[]).find((entry) => elementId(entry) === "T") as Json;
    const body = element.scope as Json;
    return { scope: { ...body, payload: { ...(body.payload as Json), children } } };
  })());
  assert.equal(refusalOf(listing(["XS", "XSEnd"]), true), null);
  assert.equal(refusalOf(listing([]), true), "il.reference");
  assert.equal(refusalOf(listing(["XS", "XSEnd", "E"]), true), "il.reference");
  assert.equal(refusalOf(listing(["XS", "XSEnd", "XS"]), true), "il.reference");
  // A dangling handler is malformed IL; a misplaced one that resolves is `compensation.handlerPlacement`.
  assert.equal(refusalOf(task(activity("T", userWork(), { compensationHandlers: ["Missing"] }))(base())), "il.reference");
});

test("scopes: a process-level child two called processes list, or one lists twice, is refused as il.reference", () => {
  // The premise `Laws.IL.ReferencesPlaced.processChildren`, which assembly alone used to give.
  const calling = (...lists: string[][]) => (program: Json): Json => ({ ...endAfter(endAfter(append(program, start("QS"), start("RS")), "QS"), "RS"),
    processes: lists.map((children, index) => ({ definition: definitionRef(index === 0 ? "Q" : "R"), children, variables: [], declarations: [],
      executable: true, priorities: { job: null, task: null }, listeners: [] })) });
  assert.equal(refusalOf(calling(["QS", "QSEnd", "RS"], ["RS", "RSEnd"])(base())), "il.reference");
  assert.equal(refusalOf(calling(["QS", "QSEnd"], ["RS", "RSEnd"])(base())), null);
  // One process listing a child twice would begin or open it twice (`State.childrenOf`).
  assert.equal(refusalOf(calling(["QS", "QSEnd", "QS"], ["RS", "RSEnd"])(base())), "il.reference");
});

test("scopes: a Compensation Event Sub-Process handling the Sub-Process holding it is admitted", () => {
  assert.equal(refusalOf(compensationEventSubProcess(base())), null);
});

test("scopes: two Scopes each naming the other as parent are refused as il.reference", () => {
  // No source reads to a parent cycle, yet each Scope lists the other, so membership alone admits it; the admission
  // readers that walk a parent chain on a fuel bound would answer for an unfinished chain.
  const level = (id: string, parent: string): Json[] =>
    [scope(id, "embedded", {}, {}, parent), start(`${id}S`, null, [], id), end(`${id}E`, "none", id)];
  const cycle = (outer: string, inner: string): Json =>
    withFlows(append(base(), ...level(outer, inner), ...level(inner, outer)),
      flow(`${outer}f`, `${outer}S`, `${outer}E`), flow(`${inner}f`, `${inner}S`, `${inner}E`));
  assert.equal(refusalOf(cycle("A", "B")), "il.reference");
  // The control: the same two Scopes nested once, the outer at the process level beside the base path.
  const nested = withFlows(append(base(), scope("A", "embedded"), start("AS", null, [], "A"), end("AE", "none", "A"),
    ...level("B", "A")), flow("Af", "AS", "AE"), flow("Bf", "BS", "BE"));
  assert.equal(refusalOf(nested), null);
});
