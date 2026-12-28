/**
 * Refusal tests of `admission-registry.ts`: the codes it owns (a compensation handler's origin, a called process's
 * binding, a deployment fact under CIB's deployment errors) and the order in which it reports the first refusal: profile
 * options, called processes, flows, then elements in program order, and deployment facts last.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admitAll, admitLocated, Check, decodeProgram } from "./lean-paired.ts";
import {
  activity, append, base, boundary, cancelTrigger, compensationTrigger, conditionOn, definitionRef, duration, elementId, end, endAfter, escalationTrigger, eventSubProcess, flow, foreign, gateway, loop, mapping, model, receiveWork,
  refusalOf, refusalTests, replace, scope, scriptWork, sendWork, serviceWork, start, task, text, userWork, variable, withFlows, withOptions, withOrigin,
  wired, withEventSubProcessStart,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

/** `T` is a User Task whose compensation handler is `H`, an unconnected Activity appended to the program. */
const handledBy = (handler: Json) => (program: Json): Json =>
  append(task(activity("T", userWork(), { compensationHandlers: ["H"] }))(program), handler);

const handler = (work: Json | string, env: Json = {}): Json => activity("H", work, { incoming: [], outgoing: [], forCompensation: true, ...env });

/** `H`, an intermediate none throw Event no Sequence Flow touches: an Event carries no `isForCompensation` mark. */
const unconnectedThrow = (): Json => {
  const built = end("H").event as Json;
  return { event: { header: { ...(built.header as Json), sourceType: "intermediateThrowEvent" },
    payload: { ...(built.payload as Json), placement: "intermediate", incoming: [] } } };
};

type EventSubProcessStart = Readonly<{ trigger: Json | string; interrupting: boolean }>;

/**
 * `T` becomes an embedded Sub-Process `XS -> XE` holding the Event Sub-Process `K`, `KS -> KSEnd`, a Compensation one
 * unless `begun` says otherwise, or `K` sits beside it at Process level; `listed` names `K` in `T`'s compensation handler
 * list, as an IL program may whatever `K`'s start.
 */
const compensationEventSubProcess = (
  atProcessLevel: boolean, begun: EventSubProcessStart = { trigger: compensationTrigger, interrupting: true }, listed = false,
) => (program: Json): Json =>
  endAfter(withFlows(append(task(scope("T", "embedded", {}, listed ? { compensationHandlers: ["K"] } : {}))(program),
    start("XS", null, [], "T"), end("XE", "none", "T"),
    scope("K", eventSubProcess(begun.trigger, begun.interrupting), {}, {}, atProcessLevel ? null : "T"),
    start("KS", begun.trigger, [], "K")),
  flow("xx", "XS", "XE")), "KS");

/**
 * The program calling nothing yet declares the called process `Q`, whose level holds the start `QS`, which flows to the
 * End `QSEnd`, and the `others`.
 */
const calledProcess = (over: Json = {}, executable = true, others: Json[] = []) => (program: Json): Json => {
  const elements = [start("QS"), ...others];
  return { ...endAfter(append(program, ...elements), "QS"), processes: [{ definition: definitionRef("Q", over),
    children: [...elements.map((entry) => ((Object.values(entry)[0] as Json).header as Json).id), "QSEnd"], variables: [], executable, declarations: [], priorities: { job: null, task: null }, listeners: [] }] };
};

/** `calledProcess` whose level holds only the Task `QT`, no start Event. */
const calledWithoutStart = (program: Json): Json => {
  const called = calledProcess({}, true, [activity("QT", "manual")])(program);
  return { ...called, elements: (called.elements as Json[]).filter((entry) => elementId(entry) !== "QS" && elementId(entry) !== "QSEnd"),
    processes: (called.processes as Json[]).map((process) => ({ ...process, children: ["QT"] })) };
};

/** The Sub-Process `H` is marked for compensation, the handler of `T` when `named`, with `env` on it. */
const handlerSubProcess = (env: Json = {}, named = true) => (program: Json): Json => {
  const sub = scope("H", "embedded", {}, { incoming: [], outgoing: [], forCompensation: true, ...env });
  return withFlows(append(named ? handledBy(sub)(program) : append(program, sub),
    start("HS", null, [], "H"), activity("HT", "manual", {}, "H"), end("HE", "none", "H")), flow("h1", "HS", "HT"), flow("h2", "HT", "HE"));
};

/** `E` becomes a Multiple End Event throwing an Error and an Escalation (BPMN 2.0.2 §10.5.1). */
const multipleEnd = (alternatives: Array<Json | string>) => (program: Json): Json =>
  replace(program, "E", end("E", { error: { payload: { code: "E1", message: null } } }, null, alternatives));

/** The program records the deployment fact `kind` about `element`, read under the profile's `deploymentErrors`. */
const recording = (kind: string, element: string | null, deploymentErrors: string) => (program: Json): Json =>
  withOptions({ ...program, deploymentFacts: [{ kind, element }] }, { deploymentErrors });

/** One row per deployment fact: refused under `cibDeployment`, admitted under `bpmnValidity` (CIB-LIM-0075). */
const ttlName = { namespace: "http://camunda.org/schema/1.0/bpmn", localName: "historyTimeToLive" };
const ttlInert = (form: string, readOn: readonly string[] = []): Json => ({ name: ttlName, form, readOn: [...readOn] });
const ttlRetained: Json = { name: ttlName, elementType: "bpmn:Process", element: "Process_SimpleBooleanChoice", form: "attribute" };

const deploymentRow = (code: string, kind: string, description: string): Row => ({
  code,
  description: `${description}, under CIB's deployment errors`,
  mutate: recording(kind, "X", "cibDeployment"),
  control: recording(kind, "X", "bpmnValidity"),
});

export const rows: readonly Row[] = [
  {
    // BPMN 2.0.2 §10.7.1, Table 10.3: a Compensation Activity is marked `isForCompensation`; CIB refuses it unmarked (`BpmnParse.java:905-910`).
    code: "compensation.handlerNotForCompensation",
    description: "a compensation handler not marked for compensation",
    mutate: handledBy(handler("manual", { forCompensation: false })),
    control: handledBy(handler("manual")),
  },
  {
    // BPMN 2.0.2 §10.7.1 names a Compensation Activity as the handler, and `isForCompensation` is an Activity's attribute
    // alone; CIB parses an Event as an activity without the mark and refuses the Association (`BpmnParse.java:905-910`).
    code: "compensation.handlerNotForCompensation",
    description: "a compensation Association naming an intermediate throw Event",
    mutate: handledBy(unconnectedThrow()),
    control: handledBy(handler("manual")),
  },
  {
    code: "compensation.handlerNotForCompensation",
    description: "a compensation Association naming a Gateway",
    mutate: handledBy(gateway("H", "parallel", { incoming: [], outgoing: [] })),
    control: handledBy(handler("manual")),
  },
  {
    // BPMN 2.0.2 §10.7.1: a Compensation Activity lies outside the normal flow; CIB refuses its flows (`BpmnParse.java:4327-4337`).
    code: "compensation.handlerFlow",
    description: "a compensation handler with an outgoing Sequence Flow",
    mutate: (program) => withFlows(handledBy(handler("manual"))(program), flow("he", "H", "E")),
    control: handledBy(handler("manual")),
  },
  {
    // CIB reads a compensation handler from the mark alone (`BpmnParse.java:2057-2059`), named by an Association or not.
    code: "compensation.handlerFlow",
    description: "an Activity marked for compensation that no Association names, with an outgoing Sequence Flow",
    mutate: (program) => withFlows(append(program, handler("manual")), flow("he", "H", "E")),
    control: (program) => append(program, handler("manual")),
  },
  {
    // CIB-LIM-0096: a handler runs in a compensation context, where a boundary's path has no place; CIB parses boundaries
    // before handlers and refuses the boundary at deployment (`BpmnParse.java:729-743`, `:3283-3286`).
    code: "compensation.handlerBoundary",
    description: "a compensation handler with a boundary Event",
    mutate: (program) => withFlows(handledBy(handler("manual", { boundaries: [boundary("HX", escalationTrigger({ code: "X" }), { interrupting: false })] }))(program),
      flow("hx", "HX", "E")),
    control: handledBy(handler("manual")),
  },
  {
    // CIB-LIM-0044: CIB refuses a Process-level Compensation Event Sub-Process (`BpmnParse.java:1187-1190`).
    code: "compensation.processEventSubProcess",
    description: "a Compensation Event Sub-Process at Process level",
    mutate: compensationEventSubProcess(true),
    control: compensationEventSubProcess(false),
  },
  {
    // BPMN 2.0.2 §10.7.1 and §13.5.5: only a Compensation Event Sub-Process is a handler, though an Association may name any.
    code: "compensation.handlerEventSubProcessStart",
    description: "a compensation handler list naming a Timer Event Sub-Process",
    mutate: compensationEventSubProcess(false, { trigger: duration("PT1H"), interrupting: false }, true),
    control: compensationEventSubProcess(false, undefined, true),
  },
  {
    // CIB-DEV-0021: CIB runs a looping compensation handler once, whatever its loop says (`CompensationEventHandler.java:73-78`).
    code: "compensation.handlerMultiInstance",
    description: "a compensation handler with Multi-Instance loop characteristics",
    mutate: handledBy(handler(serviceWork(), { multiInstance: loop({ outputDataItem: null }) })),
    control: handledBy(handler(serviceWork())),
  },
  {
    code: "compensation.handlerMultiInstance",
    description: "an Activity marked for compensation that no Association names, with Multi-Instance loop characteristics",
    mutate: (program) => append(program, handler(serviceWork(), { multiInstance: loop({ outputDataItem: null }) })),
    control: (program) => append(program, handler(serviceWork())),
  },
  {
    code: "compensation.handlerMultiInstance",
    description: "a Sub-Process as compensation handler with Multi-Instance loop characteristics",
    mutate: handlerSubProcess({ multiInstance: loop({ outputDataItem: null }) }),
    control: handlerSubProcess(),
  },
  {
    code: "compensation.handlerMultiInstance",
    description: "a Sub-Process marked for compensation that no Association names, with Multi-Instance loop characteristics",
    mutate: handlerSubProcess({ multiInstance: loop({ outputDataItem: null }) }, false),
    control: handlerSubProcess({}, false),
  },
  {
    code: "process.definition.binding",
    description: "a called process bound to a tenant",
    mutate: calledProcess({ tenant: "tenant" }),
    control: calledProcess(),
  },
  {
    // Table 10.1 `isExecutable`; pinned `BpmnParse:560-574` deploys no process whose `isExecutable` is absent or false.
    code: "process.notExecutable",
    description: "a root process not marked executable",
    mutate: (program) => ({ ...program, executable: false }),
    control: (program) => ({ ...program, executable: true }),
  },
  {
    code: "process.notExecutable",
    description: "a called process not marked executable",
    mutate: calledProcess({}, false),
    control: calledProcess(),
  },
  {
    // BPMN 2.0.2 §10.5.2 (:7302) requires a start Event beside an End Event, and the kernel has no implicit start of a
    // process level; pinned `BpmnParse.java:966-968` refuses the deployment (CIB-LIM-0056).
    code: "process.withoutStart",
    description: "a root process without a start Event",
    mutate: model([activity("T", "manual", { incoming: [], outgoing: ["f2"] }), end("E")], [flow("f2", "T", "E")]),
    control: model([start("S"), activity("T", "manual"), end("E")], [flow("f1", "S", "T"), flow("f2", "T", "E")]),
  },
  {
    code: "process.withoutStart",
    description: "a called process without a start Event",
    mutate: calledWithoutStart,
    control: calledProcess({}, true, [activity("QT", "manual")]),
  },
  {
    // AD1: an inert entry matches its expanded name and form; an element of the same name stays refused.
    code: "extension.retained",
    description: "a retained extension attribute the inert table lists only as an element",
    mutate: (program) => ({ ...withOptions(program, { inertExtensions: [ttlInert("element")] }), retainedExtensions: [ttlRetained] }),
    control: (program) => ({ ...withOptions(program, { inertExtensions: [ttlInert("attribute")] }), retainedExtensions: [ttlRetained] }),
  },
  {
    // AD1: an entry is inert on every element type but those CIB reads it on (`readOn`), where it stays refused.
    code: "extension.retained",
    description: "a retained extension attribute on an element type its inert entry's readOn lists",
    mutate: (program) => ({ ...withOptions(program, { inertExtensions: [ttlInert("attribute", ["bpmn:Process"])] }), retainedExtensions: [ttlRetained] }),
    control: (program) => ({ ...withOptions(program, { inertExtensions: [ttlInert("attribute", ["bpmn:SubProcess"])] }), retainedExtensions: [ttlRetained] }),
  },
  {
    code: "event.multipleDefinitions",
    description: "a Multiple End Event throwing an Error and an Escalation",
    mutate: multipleEnd([{ escalation: { payload: { code: "X1" } } }]),
    control: multipleEnd([]),
  },
  deploymentRow("deployment.signal.nameRepeated", "signalNameRepeated", "a root Signal repeating an earlier one's name"),
  deploymentRow("deployment.signal.withoutId", "signalWithoutId", "a root Signal without an id"),
  deploymentRow("deployment.signal.unnamed", "signalWithoutName", "a root Signal without a name"),
  deploymentRow("deployment.error.withoutId", "errorWithoutId", "a root Error without an id"),
  deploymentRow("deployment.escalation.withoutId", "escalationWithoutId", "a root Escalation without an id"),
  deploymentRow("deployment.message.nameSyntax", "messageNameUnparsed", "a root Message whose name JUEL does not parse"),
  deploymentRow("deployment.signal.nameSyntax", "signalNameUnparsed", "a root Signal whose name JUEL does not parse"),
  deploymentRow("deployment.collaboration.repeated", "collaborationRepeated", "a second Collaboration"),
  deploymentRow("deployment.diagram.planeWithoutElement", "planeWithoutElement", "a BPMNPlane without bpmnElement"),
  deploymentRow("deployment.diagram.shapeWithoutElement", "shapeWithoutElement", "a BPMNShape without bpmnElement"),
  deploymentRow("deployment.diagram.edgeWithoutElement", "edgeWithoutElement", "a BPMNEdge without bpmnElement"),
  deploymentRow("deployment.inputOutput.repeated", "inputOutputRepeated", "a second camunda:inputOutput of one element"),
  deploymentRow("deployment.inputOutput.eventSubProcess", "eventSubProcessInputOutput", "a camunda:inputOutput on an Event Sub-Process"),
  deploymentRow("deployment.formData.repeated", "formDataRepeated", "a second camunda:formData of one element"),
  deploymentRow("deployment.formField.validatorWithoutConfig", "validatorWithoutConfig", "a form field's validator constraint without a config"),
  deploymentRow("deployment.formField.constraintUnregistered", "constraintUnregistered", "a form field constraint no default validator has"),
  deploymentRow("deployment.formField.labelSyntax", "labelUnparsed", "a form field whose label JUEL does not parse"),
  deploymentRow("deployment.formField.defaultValueSyntax", "defaultValueUnparsed", "a form field whose defaultValue JUEL does not parse"),
  deploymentRow("deployment.formField.datePattern", "datePatternRejected", "a date form field whose datePattern SimpleDateFormat rejects"),
  deploymentRow("deployment.historyTimeToLive", "historyTimeToLiveInvalid", "a Process historyTimeToLive CIB's parse refuses"),
];

refusalTests("registry", rows);

/** A program refused at every level: a profile option, a called-process binding, a flow condition and an element. */
function refusedEverywhere(): Json {
  const program = calledProcess({ tenant: "tenant" })(conditionOn(task(activity("T", sendWork()))(base()), "f2", foreign()));
  return withOptions(program, { callBindingTime: "invocation" });
}

test("registry: a compensation handler with input mappings, or one that waits for a Message, is admitted", () => {
  // I10: a run begins its handler as a token would, so its inputs read the handler context and any admitted work runs.
  assert.equal(refusalOf(handledBy(handler(userWork(), { inputs: [mapping("x", variable("y"))] }))(base())), null);
  assert.equal(refusalOf(handledBy(handler(receiveWork()))(base())), null);
});

test("registry: a called process's population stamps are admitted, since the population validates them", () => {
  // A copy of deployment 1 carries its elements and flows renamed by that deployment, as assembly emits them.
  const stamped = calledProcess({ deployment: 1, version: 2, versionTag: "stable" })(base());
  const copied = replace(replace(stamped, "QS", withOrigin(start("QS@1"), { definition: null, sourceId: "QS" })), "QSEnd",
    withOrigin(end("QSEnd@1"), { definition: null, sourceId: "QSEnd" }));
  const renamed = { ...copied, flows: (copied.flows as Json[]).map((entry) => (entry.id === "QS_toEnd" ? flow("QS_toEnd@1", "QS@1", "QSEnd@1") : entry)),
    processes: (stamped.processes as Json[]).map((process) => ({ ...process, children: ["QS@1", "QSEnd@1"] })) };
  assert.equal(refusalOf(renamed), null);
});

test("registry: a deployment fact is refused last and names its source element", () => {
  // The fact's own element is the refusal's; any other refusal of the program comes first, so it keeps its code.
  const recorded = recording("collaborationRepeated", "C2", "cibDeployment");
  const decoded = decodeProgram(wired(recorded(base())));
  assert.ok(decoded.ok);
  assert.deepEqual(admitLocated(decoded.value), { code: "deployment.collaboration.repeated", element: "C2", related: [], property: null });
  assert.equal(refusalOf(recorded(task(activity("T", sendWork()))(base()))), refusalOf(task(activity("T", sendWork()))(base())));
});

test("registry: profile options are refused before called processes, flows and elements", () => {
  assert.equal(refusalOf(refusedEverywhere()), "profile.callBindingTime.invocation");
});

test("registry: a process level without a start Event is refused after its elements, so an instantiating Receive Task names itself", () => {
  const instantiating = model([activity("T", receiveWork({ name: text("M") }, true), { incoming: [], outgoing: ["f2"] }), end("E")],
    [flow("f2", "T", "E")]);
  assert.equal(refusalOf(instantiating(base())), "work.receive.instantiate");
});

test("registry: a process not marked executable is refused after profile options and before anything else", () => {
  const program = withOptions(refusedEverywhere(), { callBindingTime: "programAssembly" });
  assert.equal(refusalOf({ ...program, executable: false }), "process.notExecutable");
  assert.equal(refusalOf({ ...refusedEverywhere(), executable: false }), "profile.callBindingTime.invocation");
});

test("registry: a called-process binding is refused before flows and elements", () => {
  assert.equal(refusalOf(withOptions(refusedEverywhere(), { callBindingTime: "programAssembly" })), "process.definition.binding");
});

test("registry: a root process bound to a tenant is refused as a called process's is, under its own identifier", () => {
  const program = base();
  const tenanted = { ...program, identity: { ...(program.identity as Json), tenant: "tenant" } };
  assert.equal(refusalOf(tenanted), "process.definition.binding");
  assert.equal(refusalOf({ ...program, identity: { ...(program.identity as Json), tenant: null } }), null);
});

test("registry: a flow is refused before elements", () => {
  const program = withOptions(refusedEverywhere(), { callBindingTime: "programAssembly" });
  assert.equal(refusalOf({ ...program, processes: [] }), "flow.condition.foreign");
});

test("registry: the first refused element in program order is reported", () => {
  const send = activity("T", sendWork());
  const script = activity("X", scriptWork(), { incoming: [], outgoing: [] });
  assert.equal(refusalOf(append(task(send)(base()), script)), "work.send");
  assert.equal(refusalOf(withFlows(append(replace(base(), "T", script), activity("Y", sendWork(), { incoming: [], outgoing: [] })),
    flow("sx", "S", "X"), flow("xe", "X", "E"))), "work.script");
});

/** The decoded program of `json`, wired unless `raw`. */
function decoded(json: Json, raw = false) {
  const result = decodeProgram(raw ? json : wired(json));
  assert.ok(result.ok, result.ok ? "" : result.refusal);
  return result.value;
}

/** `S -> T -> U -> E`, where `T` and `U` are Send Tasks, which no profile admits. */
const twoSends = (program: Json): Json => ({ ...program,
  elements: [start("S"), activity("T", sendWork()), activity("U", sendWork()), end("E")],
  flows: [flow("f1", "S", "T"), flow("fu", "T", "U"), flow("f2", "U", "E")] });

test("registry: an admitted program's report holds no refusal and skips no check", () => {
  assert.deepEqual(admitAll(decoded(base())), { refusals: [], skipped: [] });
});

test("registry: every refused element is reported in program order, and the first is the located refusal", () => {
  const program = decoded(twoSends(base()));
  const report = admitAll(program);
  assert.deepEqual(report.refusals.map((refusal) => refusal.element), ["T", "U"]);
  assert.equal(report.refusals[0]!.code, report.refusals[1]!.code);
  assert.deepEqual(admitLocated(program), report.refusals[0]);
});

test("registry: a refused check skips every check that reads its guarantee, and the report says which", () => {
  // An element's refusal skips the start, loop, fan-out, order and Conditional checks, which read admitted element
  // shapes, but not the name checks and deployment facts.
  const report = admitAll(decoded(twoSends(base())));
  assert.deepEqual(report.skipped, [Check.ProcessStarts, Check.LoopInstances, Check.FanOut, Check.CompensationOrder, Check.StartConditions]);
});

test("registry: a retained extension, a process not marked executable and a refused DMN resource skip no element check", () => {
  // Nothing after those checks reads their guarantee, so each refusal is reported beside the elements' refusals.
  const planted = { ...twoSends(base()), executable: false, retainedExtensions: [ttlRetained],
    decisionResources: [{ sourceSha256: "0".repeat(64), namespace: "urn:other", expressionLanguage: null, decisions: [], deployment: null,
      tenant: null }] };
  const report = admitAll(decoded(planted));
  assert.deepEqual(report.refusals.map((refusal) => [refusal.code, refusal.element]), [
    ["process.notExecutable", (base().identity as Json).processId as string],
    ["extension.retained", "Process_SimpleBooleanChoice"], ["decision.namespace", null],
    ["work.send", "T"], ["work.send", "U"]]);
  assert.deepEqual(report.skipped, [Check.ProcessStarts, Check.LoopInstances, Check.FanOut, Check.CompensationOrder, Check.StartConditions]);
});

test("registry: a dangling reference skips every check that looks anything up", () => {
  // Every lookup a later check makes assumes the references resolve; the executable marks, declarations, retained
  // extensions and DMN resources look nothing up, so they still run.
  const dangling = { ...base(), flows: [...(base().flows as Json[]), flow("fx", "T", "Nowhere")] };
  const report = admitAll(decoded(dangling, true));
  assert.equal(report.refusals.length, 1);
  assert.deepEqual(report.skipped, [Check.Membership, Check.Options, Check.CalledProcesses, Check.EventSubProcesses, Check.Flows,
    Check.Elements, Check.ProcessStarts, Check.LoopInstances, Check.FanOut, Check.CompensationOrder, Check.StartConditions,
    Check.MessageNames, Check.SignalDeclarations, Check.ItemsNamedOutside, Check.DeploymentFacts]);
});

test("registry: a deployment fact is reported beside an element's refusal, after it", () => {
  // The planted element refusal would skip the facts if they kept the default prerequisite.
  const program = decoded(recording("collaborationRepeated", "C2", "cibDeployment")(twoSends(base())));
  const report = admitAll(program);
  assert.deepEqual(report.refusals.map((refusal) => [refusal.code, refusal.element]).slice(2),
    [["deployment.collaboration.repeated", "C2"]]);
  assert.equal(admitLocated(program)!.element, "T");
});

test("registry: every deployment fact is reported, in the order the reader recorded them", () => {
  const recorded = withOptions({ ...base(), deploymentFacts: [{ kind: "collaborationRepeated", element: "C2" },
    { kind: "signalWithoutName", element: "G1" }] }, { deploymentErrors: "cibDeployment" });
  assert.deepEqual(admitAll(decoded(recorded)).refusals.map((refusal) => refusal.code),
    ["deployment.collaboration.repeated", "deployment.signal.unnamed"]);
});

test("registry: each process level's refusal names its process, the root's by its identifier and a called one's by its key", () => {
  const both = { ...calledProcess({}, false)(base()), executable: false };
  const root = (base().identity as Json).processId as string;
  assert.deepEqual(admitAll(decoded(both)).refusals.map((refusal) => [refusal.code, refusal.element]),
    [["process.notExecutable", root], ["process.notExecutable", "Q"]]);
  const startless = admitAll(decoded(calledWithoutStart(base()))).refusals;
  assert.deepEqual(startless.map((refusal) => [refusal.code, refusal.element]), [["process.withoutStart", "Q"]]);
});

test("registry: a Cancel Event Sub-Process start as the reader writes it is refused at its start Event alone", () => {
  // Both copies of the start carry the Cancel, as `bpmn-source` writes them; the kind's copy, which the run reads, is
  // held to the start Event's, so neither the Event Sub-Process nor its declaring level is refused for it, and no check
  // before the elements is.
  const atLevel = (parent: string | null) => (program: Json): Json => withEventSubProcessStart(append(program,
    scope("H", eventSubProcess(cancelTrigger, false), {}, {}, parent)), "H");
  const nested = (program: Json): Json =>
    atLevel("T")(append(task(scope("T", "embedded"))(program), activity("C", "manual", { incoming: [], outgoing: [] }, "T")));
  for (const program of [atLevel(null)(base()), nested(base())]) {
    const report = admitAll(decoded(program));
    assert.deepEqual(report.refusals.map((refusal) => [refusal.code, refusal.element]), [["start.cancel", "HS"]]);
    assert.deepEqual(report.skipped, [Check.ProcessStarts, Check.LoopInstances, Check.FanOut, Check.CompensationOrder, Check.StartConditions]);
  }
});
