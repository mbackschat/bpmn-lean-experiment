/**
 * Refusal tests of `admission/flow.ts`: a condition is read only on a conditional gateway's candidates and on an
 * Activity's non-default flows, an Event-Based Gateway arms at least two catch Events, each through its one incoming flow,
 * no flow enters or leaves an Event Sub-Process or leaves an End Event, an Exclusive Gateway refuses the
 * unconditioned flows CIB refuses to parse, an Exclusive or Inclusive Gateway needs an outgoing flow, a process has one initial start and a Sub-Process one start, and a throwing
 * Link needs exactly one catching Link of its name. Five forms BPMN 2.0.2 forbids and pinned CIB runs are refused unless
 * the profile selects CIB's reading (CIB-EXT-0053..0056), and a flow that is not immediate is refused everywhere.
 */
import {
  activity, append, base, boundary, elementId, mapping, variable, withOptions, catchEvent, conditionOn, continuingBoundaries, duration, end,
  endAfter, eventBased, eventSubProcess, flow, gateway, link, loop, message, receiveWork, refusalOf, refusalTests,
  replace, scope, signal, simpleBoolean, start, subscription, task, text, throwing, userWork, withFlows, writer,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";
import assert from "node:assert/strict";
import { test } from "node:test";

/** `T` is replaced by `source`, whose outgoing flow `f2` carries a condition. */
const conditionalFrom = (source: Json) => (program: Json): Json =>
  conditionOn(withFlows(replace(program, "T", source), flow("fd", "T", "E")), "f2", simpleBoolean());

/** `T` is a Task whose default flow is `fd`, with `flowId`, `f2` or `fd`, conditioned. */
const taskWithDefault = (flowId: string) => (program: Json): Json =>
  conditionOn(withFlows(replace(program, "T", activity("T", "manual", { outgoing: ["f2", "fd"], defaultFlow: "fd" })),
    flow("fd", "T", "E")), flowId, simpleBoolean());

/**
 * `T` becomes an Event-Based Gateway of `instantiation` and `E` the one arm `arm` its outgoing flow `f2` reaches, which
 * flows to the End `EEnd`.
 */
const armedBy = (arm: Json, instantiation = "none") => (program: Json): Json =>
  endAfter(replace(replace(program, "T", gateway("T", eventBased(instantiation))), "E", arm), "E");

/** `armedBy` `arm`, beside a second arm `X`, a Timer catch whose flow `fx` reaches its own End `XE`; `more` adds flows. */
const twoArmed = (arm: Json, ...more: Json[]) => (program: Json): Json =>
  withFlows(append(armedBy(arm)(program), catchEvent("X", duration("PT2S")), end("XE")), flow("f3", "T", "X"), flow("fx", "X", "XE"), ...more);

/** The non-interrupting Signal Event Sub-Process `H`, whose start reaches its End; `more` adds flows. */
const handled = (...more: Json[]) => (program: Json): Json =>
  withFlows(append(program, scope("H", eventSubProcess(signal(), false)), start("HS", signal(), [], "H"), end("HE", "none", "H")),
    flow("fh", "HS", "HE"), ...more);

const exclusive = (candidates: string[]): Json => gateway("T", { exclusive: { candidates, default: "fd" } });

const linkThrow = (program: Json): Json => replace(program, "T", link("T", "linkThrow", "L"));

/** `T` becomes a throwing Link of `L` and `catches` are appended, the first continuing to `E` by the flow `f2` the throw left. */
const linkPair = (...catches: Json[]) => (program: Json): Json => {
  const thrown = append(linkThrow(program), ...catches);
  const continuing = elementId(catches[0]!);
  return { ...thrown, flows: (thrown.flows as Json[]).map((entry) => (entry.id === "f2" ? { ...entry, source: continuing } : entry)) };
};

/** `T` becomes a diverging gateway of `kind` over `f2` and a second flow `f3` to `E`, with these conditions. */
const diverging = (kind: "exclusive" | "inclusive", second: Json | null, defaultFlow: string | null = null) => (program: Json): Json =>
  conditionOn(conditionOn(withFlows(replace(program, "T", gateway("T", { [kind]: { candidates: ["f2", "f3"], default: defaultFlow } })),
    flow("f3", "T", "E")), "f2", simpleBoolean()), "f3", second);

/** `T` becomes an Exclusive Gateway over `f2` and `f3` with the default `fd`, with `f2` conditioned and `f3` as given. */
const besideDefault = (second: Json | null) => (program: Json): Json =>
  conditionOn(conditionOn(withFlows(replace(program, "T", gateway("T", { exclusive: { candidates: ["f2", "f3"], default: "fd" } })),
    flow("f3", "T", "E"), flow("fd", "T", "E")), "f2", simpleBoolean()), "f3", second);

/** The base program with a second start `X` of `trigger` beside `S`. */
const secondStart = (trigger: Json | null) => (program: Json): Json =>
  withFlows(append(program, start("X", trigger)), flow("fX", "X", "E"));

/** The base program with its Task a Sub-Process holding `count` None Starts, each to the inner End `XE`. */
const subProcessStarts = (count: number) => (program: Json): Json => {
  const ids = Array.from({ length: count }, (_, index) => `XS${String(index)}`);
  const inner = append(task(scope("T", "embedded"))(program), ...ids.map((id) => start(id, null, [], "T")), end("XE", "none", "T"));
  return withFlows(inner, ...ids.map((id) => flow(`f${id}`, id, "XE")));
};

/** `T` becomes an exclusive gateway whose only flow `f2` is its only candidate, conditioned or not. */
const soleCandidate = (conditionExpression: Json | null) => (program: Json): Json =>
  conditionOn(replace(program, "T", gateway("T", { exclusive: { candidates: ["f2"], default: null } })), "f2", conditionExpression);

/**
 * The profile selection that runs a Gateway neither merging nor splitting by its kind (CIB-EXT-0057), under which a
 * gateway row's one-in, one-out control is admitted (`gateway.neitherMergeNorSplit`).
 */
const passThrough = (shape: (program: Json) => Json) => (program: Json): Json => shape(withOptions(program, { gatewayFlows: "passThrough" }));

/** `shape` under the profile selection `over`, CIB's reading of a form BPMN 2.0.2 forbids. */
const selecting = (over: Json, shape: (program: Json) => Json = (program) => program) => (program: Json): Json => shape(withOptions(program, over));

/** The program without its flow `id`. */
const without = (id: string) => (program: Json): Json => ({ ...program, flows: (program.flows as Json[]).filter((entry) => entry.id !== id) });

/** `S -> T`, `T` the Event `event`, which no flow leaves, under CIB's reading of a level without an End Event. */
const endingAt = (event: Json) => (program: Json): Json => {
  const at = withOptions(replace(program, "T", event), { levelEnd: "implicit" });
  return without("f2")({ ...at, elements: (at.elements as Json[]).filter((entry) => elementId(entry) !== "E") });
};

/** The base program with the Signal boundary Event `B` on its Task, whose flow `fb` reaches the End when `leaving`. */
const guarded = (interrupting: boolean, leaving: boolean) => (program: Json): Json => {
  const hosted = replace(program, "T", activity("T", "manual", { boundaries: [boundary("B", signal(), { interrupting })] }));
  return leaving ? withFlows(hosted, flow("fb", "B", "E")) : hosted;
};

/** `T` becomes an embedded Sub-Process whose start `XS` flows to its Task `XT`, which ends the path without an End. */
const endlessSubProcess = (program: Json): Json =>
  withFlows(append(task(scope("T", "embedded"))(program), start("XS", null, [], "T"), activity("XT", "manual", {}, "T")), flow("xs", "XS", "XT"));

/** `shape` under CIB's deployment errors, which refuse the forms CIB refuses deploying (CIB-LIM-0080). */
const underCib = (shape: (program: Json) => Json) => (program: Json): Json =>
  shape(withOptions(program, { deploymentErrors: "cibDeployment" }));

/** The base program with a catching Link `C` of `L` that the Task's second flow `fc` enters. */
const linkEntered = (program: Json): Json => endAfter(withFlows(append(program, link("C", "linkCatch", "L")), flow("fc", "T", "C")), "C");

/** The program with its flow `f2` marked not immediate (`isImmediate="false"`). */
const notImmediate = (program: Json): Json =>
  ({ ...program, flows: (program.flows as Json[]).map((entry) => (entry.id === "f2" ? { ...entry, immediate: false, listeners: [] } : entry)) });

/** Every profile selection that admits a form BPMN 2.0.2 forbids. */
const everyCibReading = {
  soleConditionalOutflow: "evaluated", eventOutflow: "endsPath", levelEnd: "implicit", linkCatchInflow: "passesOn", gatewayFlows: "passThrough",
};

/** `T` becomes a gateway of `kind` with no candidate and no default; `outflow` keeps its flow `f2` to `E` or drops it. */
const routeless = (kind: "exclusive" | "inclusive", outflow: boolean) => (program: Json): Json => {
  const gatewayAt = replace(program, "T", gateway("T", { [kind]: { candidates: outflow ? ["f2"] : [], default: null } }));
  return outflow ? gatewayAt : { ...gatewayAt, flows: (gatewayAt.flows as Json[]).filter((entry) => entry.id !== "f2") };
};

/** The Sub-Process `id`, completing at once, whose output writes `name` from the variable `source`, in its Scope `parent`. */
const copying = (id: string, name: string, source: string, parent: string | null = null): [Json[], Json[]] => [[
  scope(id, "embedded", {}, { outputs: [mapping(name, variable(source))] }, parent),
  start(`${id}S`, null, [], id), end(`${id}E`, "none", id),
], [flow(`${id}s`, `${id}S`, `${id}E`)]];

/**
 * `Start -> T (Parallel fork) -> A, B -> J (Parallel join) -> End`, where the Sub-Processes `A` and `B` (`copying`) write
 * `first` from `source` and `second` from `read`, and `B`'s flow to the join is conditioned on `condition` when one is
 * named, beside a flow from `B` to the End `BX`, as a conditioned flow from an Activity has a sibling
 * (`flow.soleConditionalOutflow`).
 */
const racing = (first: string, second: string, read = "source", condition: string | null = null) => (program: Json): Json => {
  return forking(copying("A", first, "source"), copying("B", second, read), condition)(program);
};

/** `racing`'s program with the branches `A` and `B`, each its elements and inner flows. */
const forking = (
  [first, firstInner]: [Json[], Json[]], [second, secondInner]: [Json[], Json[]], condition: string | null = null,
) => (program: Json): Json => {
  const forked = append(replace(program, "T", gateway("T", "parallel")), ...first, ...second, gateway("J", "parallel"));
  const tested = condition === null ? null : { simpleBoolean: { body: { isPresent: { name: condition } } } };
  return {
    ...(tested === null ? forked : append(forked, end("BX"))),
    flows: [flow("f1", "S", "T"), flow("a", "T", "A"), flow("b", "T", "B"), flow("ja", "A", "J"), flow("jb", "B", "J", tested),
      flow("f2", "J", "E"), ...firstInner, ...secondInner, ...(tested === null ? [] : [flow("bx", "B", "BX")])],
  };
};

/** `racing` whose branch `A` is a Sub-Process without a start Event, beginning `AW` (`copying`) implicitly, which writes `inner`. */
const racingInside = (inner: string): ((program: Json) => Json) => {
  const [written, flows] = copying("AW", inner, "source", "A");
  return forking([[scope("A", "embedded"), ...written], flows], copying("B", "x", "source"));
};

/**
 * `racing` of two Multi-Instance User Tasks over the collections `itemsA` and `itemsB`, collecting into `first` and
 * `second` when named: an empty collection completes the Task in the closure that begins it, writing its output
 * collection.
 */
const racingLoops = (first: string | null, second: string | null) => forking(
  [[activity("A", userWork(), { multiInstance: loop({ count: { collection: { items: variable("itemsA") } }, outputDataItem: "resultA", outputCollection: first }) })], []],
  [[activity("B", userWork(), { multiInstance: loop({ count: { collection: { items: variable("itemsB") } }, outputDataItem: "resultB", outputCollection: second }) })], []]);

/**
 * `Start -> T (Inclusive split) -> A, B -> J (Inclusive join) -> End`: `a` and `b` leave the split, `ja` and `jb` enter
 * the join, and `B` is a User Task unless a row names other work.
 */
function region(branchWork: Json | string = userWork(), extra: (program: Json) => Json = (program) => program): (program: Json) => Json {
  return (program) => extra({
    ...append(replace(program, "T", gateway("T", { inclusive: { candidates: ["a", "b"], default: null } })),
      activity("A", userWork()), activity("B", branchWork), gateway("J", { inclusive: { candidates: [], default: null } })),
    flows: [flow("f1", "S", "T"), flow("a", "T", "A"), flow("b", "T", "B"), flow("ja", "A", "J"), flow("jb", "B", "J"), flow("f2", "J", "E")],
  });
}

/** The region whose branches are the writers (`copying`) of `first` and `second`. */
const writingRegion = (first: string, second: string) => (program: Json): Json => {
  const [a, aInner] = copying("A", first, "source"); const [b, bInner] = copying("B", second, "source");
  const shaped = region()(program);
  const kept = (shaped.elements as Json[]).filter((element) => !["A", "B"].includes(elementId(element)));
  return { ...shaped, elements: [...kept, ...a, ...b], flows: [...(shaped.flows as Json[]), ...aInner, ...bInner] };
};

/** The region's join also receives a flow from a third Task `C` that `S` reaches beside the split. */
const crossEntry = (program: Json): Json =>
  withFlows(append(program, activity("C", userWork())), flow("sc", "S", "C"), flow("jc", "C", "J"));

export const rows: readonly Row[] = [
  {
    code: "gateway.eventBased.fewerArms",
    description: "an Event-Based Gateway with one outgoing flow",
    mutate: armedBy(catchEvent("E", duration("PT1S"))),
    control: twoArmed(catchEvent("E", duration("PT1S"))),
  },
  {
    code: "gateway.eventBased.sharedTarget",
    description: "an Event-Based Gateway arm that a second flow of the gateway also reaches",
    mutate: twoArmed(catchEvent("E", duration("PT1S")), flow("f4", "T", "X")),
    control: twoArmed(catchEvent("E", duration("PT1S"))),
  },
  {
    code: "gateway.eventBased.sharedTarget",
    description: "an Event-Based Gateway arm that a flow from another element also reaches",
    mutate: twoArmed(catchEvent("E", duration("PT1S")), flow("fs", "S", "X")),
    control: twoArmed(catchEvent("E", duration("PT1S"))),
  },
  {
    code: "event.end.outgoing",
    description: "an End Event with an outgoing flow",
    mutate: (program) => withFlows(append(program, end("Z")), flow("fo", "E", "Z")),
  },
  {
    code: "event.withoutInflow",
    description: "an End Event no flow enters",
    mutate: (program) => append(program, end("Z")),
    control: (program) => withFlows(append(program, end("Z")), flow("fi", "T", "Z")),
  },
  {
    code: "event.withoutInflow",
    description: "an intermediate Event no flow enters",
    mutate: (program) => withFlows(append(program, catchEvent("Z", duration("PT1S"))), flow("fo", "Z", "E")),
    control: (program) => withFlows(append(program, catchEvent("Z", duration("PT1S"))), flow("fi", "T", "Z"), flow("fo", "Z", "E")),
  },
  {
    code: "flow.eventSubProcess",
    description: "a flow into an Event Sub-Process",
    mutate: handled(flow("fp", "T", "H")),
    control: handled(),
  },
  {
    code: "flow.eventSubProcess",
    description: "a flow out of an Event Sub-Process",
    mutate: handled(flow("fp", "H", "E")),
    control: handled(),
  },
  {
    code: "gateway.eventBased.receiveArm",
    description: "an Event-Based Gateway arm that is a Receive Task",
    mutate: armedBy(activity("E", receiveWork(), { incoming: ["f2"], outgoing: [] })),
    control: twoArmed(catchEvent("E", duration("PT1S"))),
  },
  {
    code: "flow.conditionalOutflow",
    description: "a condition on the default flow of a Task",
    mutate: taskWithDefault("fd"),
    control: conditionalFrom(activity("T", "manual")),
  },
  {
    code: "flow.conditionalOutflow",
    description: "a condition on the outflow of a Start Event",
    mutate: (program) => conditionOn(program, "f1", simpleBoolean()),
    control: conditionalFrom(activity("T", "manual")),
  },
  {
    code: "flow.conditionalOutflow",
    description: "a condition on the outflow of a Parallel Gateway",
    mutate: conditionalFrom(gateway("T", "parallel")),
    control: conditionalFrom(exclusive(["f2"])),
  },
  {
    code: "flow.conditionalOutflow",
    description: "a condition on a flow the exclusive gateway does not list as a candidate",
    mutate: conditionalFrom(exclusive([])),
    control: conditionalFrom(exclusive(["f2"])),
  },
  {
    code: "link.catch",
    description: "a throwing Link with no catching Link of its name",
    mutate: linkPair(link("C", "linkCatch", "Other")),
    control: linkPair(link("C", "linkCatch", "L")),
  },
  {
    code: "link.catch",
    description: "a throwing Link with two catching Links of its name",
    mutate: linkPair(link("C1", "linkCatch", "L"), link("C2", "linkCatch", "L")),
    control: (program) => endAfter(linkPair(link("C1", "linkCatch", "L"), link("C2", "linkCatch", "Other"))(program), "C2"),
  },
  {
    // BPMN 2.0.2 §10.5.4: an Intermediate Event "MUST be a target" and a Link "MUST NOT be both a target and a source"
    // (`BPMN-2.0.2.md:7721`, `:7739`); CIB refuses the flow as an invalid source (`BpmnParse.java:4341`).
    code: "link.throwWithOutgoing",
    description: "a throwing Link a Sequence Flow leaves",
    mutate: (program) => withFlows(linkPair(link("C", "linkCatch", "L"))(program), flow("ft", "T", "E")),
    control: linkPair(link("C", "linkCatch", "L")),
  },
  {
    // BPMN 2.0.2 §10.6.6: an instantiating gateway starts the Process; pinned CIB reads neither attribute (CIB-LIM-0008).
    code: "gateway.eventBased.instantiate",
    description: "an instantiating Exclusive Event-Based Gateway",
    mutate: armedBy(catchEvent("E", duration("PT1S")), "exclusive"),
    control: twoArmed(catchEvent("E", duration("PT1S"))),
  },
  {
    code: "gateway.eventBased.instantiate",
    description: "a Parallel Event-Based Gateway",
    mutate: armedBy(catchEvent("E", duration("PT1S")), "parallel"),
    control: twoArmed(catchEvent("E", duration("PT1S"))),
  },
  {
    code: "gateway.eventBased.linkArm",
    description: "an Event-Based Gateway arm that is a catching Link",
    mutate: armedBy(link("E", "linkCatch", "L")),
    control: twoArmed(catchEvent("E", duration("PT1S"))),
  },
  {
    code: "gateway.exclusive.unconditionedFlow",
    description: "a diverging Exclusive Gateway with two unconditioned non-default flows",
    mutate: underCib((program) => conditionOn(diverging("exclusive", null)(program), "f2", null)),
    control: diverging("exclusive", null),
  },
  {
    // BPMN 2.0.2 §13.4.2 tries the flows in order and an unconditioned one always holds; CIB refuses it (CIB-LIM-0080).
    code: "gateway.exclusive.unconditionedFlow",
    description: "a diverging Exclusive Gateway with two unconditioned non-default flows, admitted under BPMN validity",
    mutate: underCib((program) => conditionOn(diverging("exclusive", null)(program), "f2", null)),
    control: (program) => conditionOn(diverging("exclusive", null)(program), "f2", null),
  },
  {
    code: "gateway.exclusive.unconditionedFlow",
    description: "a diverging Exclusive Gateway with an unconditioned flow beside its default",
    mutate: underCib(besideDefault(null)),
    control: besideDefault(simpleBoolean()),
  },
  {
    code: "gateway.exclusive.singleConditionWithoutDefault",
    description: "an Exclusive Gateway whose one flow is conditioned and which has no default",
    mutate: underCib(soleCandidate(simpleBoolean())),
    control: passThrough(soleCandidate(null)),
  },
  {
    // BPMN 2.0.2 §13.4.2: a false condition without a default is the gateway's exception; CIB refuses it (CIB-LIM-0080).
    code: "gateway.exclusive.singleConditionWithoutDefault",
    description: "an Exclusive Gateway whose one flow is conditioned and which has no default, admitted under BPMN validity",
    mutate: underCib(passThrough(soleCandidate(simpleBoolean()))),
    control: passThrough(soleCandidate(simpleBoolean())),
  },
  {
    // CIB refuses it at deployment (`BpmnParse#validateExclusiveGateway`).
    code: "gateway.exclusive.noOutgoingFlow",
    description: "an Exclusive Gateway without an outgoing flow",
    mutate: routeless("exclusive", false),
    control: passThrough(routeless("exclusive", true)),
  },
  {
    // CIB deploys it and rolls back every activation (`InclusiveGatewayActivityBehavior#execute`, `stuckExecutionException`).
    code: "gateway.inclusive.noOutgoingFlow",
    description: "an Inclusive Gateway without an outgoing flow",
    mutate: routeless("inclusive", false),
    control: passThrough(routeless("inclusive", true)),
  },
  {
    // BPMN 2.0.2 Table 13.1, §13.3.1: the branches interleave in any order, so which write is left is undefined.
    code: "flow.concurrentWrite",
    description: "two branches of a Parallel fork writing one name with no wait between",
    mutate: racing("x", "x"),
    control: racing("x", "y"),
  },
  {
    code: "flow.concurrentWrite",
    description: "two branches of an Inclusive split writing one name with no wait between",
    mutate: writingRegion("x", "x"),
    control: writingRegion("x", "y"),
  },
  {
    code: "flow.concurrentWrite",
    description: "a branch whose Sub-Process begins another, writing a sibling branch's name implicitly",
    mutate: racingInside("x"),
    control: racingInside("y"),
  },
  {
    // Issue #99: a Multi-Instance Task over an empty collection completes at once and writes its output collection.
    code: "flow.concurrentWrite",
    description: "two branches of a Parallel fork whose Multi-Instance User Tasks may run no instance and write one output collection",
    mutate: racingLoops("Out", "Out"),
    // A loop's definition reads every name when it begins, so any output collection meets the sibling's reads.
    control: racingLoops(null, null),
  },
  {
    code: "start.rootCombination",
    description: "a second None Start of the process",
    mutate: secondStart(null),
    control: secondStart(message({ messageRef: "M", name: text("M") })),
  },
  {
    code: "start.rootCombination",
    description: "a Timer Start beside the process's None Start",
    mutate: secondStart(duration("PT1S")),
    control: secondStart(message({ messageRef: "M", name: text("M") })),
  },
  {
    code: "start.subProcessCombination",
    description: "a second start of a Sub-Process",
    mutate: subProcessStarts(2),
    control: subProcessStarts(1),
  },
  {
    code: "link.duplicateCatch",
    description: "two catching Links of one name",
    mutate: (program) => append(program, link("C1", "linkCatch", "L"), link("C2", "linkCatch", "L")),
    control: (program) => endAfter(endAfter(append(program, link("C1", "linkCatch", "L"), link("C2", "linkCatch", "M")), "C1"), "C2"),
  },
  {
    // BPMN 2.0.2 §8.4.13 (`BPMN-2.0.2.md:3025`); CIB evaluates it and rolls back when it is false (CIB-EXT-0053).
    code: "flow.soleConditionalOutflow",
    description: "a conditioned flow that is its Activity's only outgoing flow",
    mutate: (program) => conditionOn(program, "f2", simpleBoolean()),
    control: selecting({ soleConditionalOutflow: "evaluated" }, (program) => conditionOn(program, "f2", simpleBoolean())),
  },
  {
    // BPMN 2.0.2 §10.5.2 (`BPMN-2.0.2.md:7430`); CIB ends the path at once (CIB-EXT-0054).
    code: "start.withoutOutflow",
    description: "a start Event no flow leaves",
    mutate: without("f1"),
    control: selecting({ eventOutflow: "endsPath" }, without("f1")),
  },
  // BPMN 2.0.2 §10.5.4 (`BPMN-2.0.2.md:7707`, `:7729`); CIB ends the path at the Event (CIB-EXT-0054).
  ...([[true, "an interrupting"], [false, "a non-interrupting"]] as const).map(([interrupting, form]): Row => ({
    code: "event.withoutOutflow",
    description: `${form} boundary Event no flow leaves`,
    mutate: guarded(interrupting, false),
    control: guarded(interrupting, true),
  })),
  {
    code: "event.withoutOutflow",
    description: "a boundary Event no flow leaves, which CIB's reading admits",
    mutate: guarded(true, false),
    control: selecting({ eventOutflow: "endsPath" }, guarded(true, false)),
  },
  ...([["catching", catchEvent("T", signal())], ["throwing", throwing("T", "none")]] as const).map(([form, event]): Row => ({
    code: "event.withoutOutflow",
    description: `a ${form} intermediate Event no flow leaves`,
    mutate: endingAt(event),
    control: selecting({ eventOutflow: "endsPath" }, endingAt(event)),
  })),
  {
    // The clause excepts only the throwing Link, whose way on is its catching one's.
    code: "event.withoutOutflow",
    description: "a catching Link no flow leaves",
    mutate: (program) => append(program, link("C", "linkCatch", "L")),
    control: (program) => endAfter(append(program, link("C", "linkCatch", "L")), "C"),
  },
  {
    // BPMN 2.0.2 §10.5.3 (`BPMN-2.0.2.md:7490`); CIB ends each path where no flow leaves (CIB-EXT-0055).
    code: "start.withoutEnd",
    description: "a process level with a start Event and no End Event",
    mutate: (program) => replace(program, "E", activity("E", "manual", { outgoing: [] })),
    control: selecting({ levelEnd: "implicit" }, (program) => replace(program, "E", activity("E", "manual", { outgoing: [] }))),
  },
  {
    code: "start.withoutEnd",
    description: "a Sub-Process with a start Event and no End Event",
    mutate: endlessSubProcess,
    control: (program) => withFlows(append(endlessSubProcess(program), end("XE", "none", "T")), flow("xe", "XT", "XE")),
  },
  {
    // BPMN 2.0.2 §10.5.2 and §10.5.4 (`BPMN-2.0.2.md:7312`, `:7739`); CIB passes the token on (CIB-EXT-0056).
    code: "link.catchWithIncoming",
    description: "a catching Link a flow enters",
    mutate: linkEntered,
    control: selecting({ linkCatchInflow: "passesOn" }, linkEntered),
  },
  {
    // BPMN 2.0.2 §10.6.1 (`BPMN-2.0.2.md:8723`); CIB runs it by its kind (CIB-EXT-0057).
    code: "gateway.neitherMergeNorSplit",
    description: "a Parallel Gateway with one incoming and one outgoing flow",
    mutate: task(gateway("T", "parallel")),
    control: passThrough(task(gateway("T", "parallel"))),
  },
  {
    code: "gateway.neitherMergeNorSplit",
    description: "an Inclusive Gateway with one incoming and one outgoing flow, under CIB's other readings",
    mutate: selecting({ ...everyCibReading, gatewayFlows: "mergeOrSplit" }, task(gateway("T", { inclusive: { candidates: [], default: null } }))),
    control: selecting({ ...everyCibReading, gatewayFlows: "mergeOrSplit" }, diverging("inclusive", simpleBoolean())),
  },
  {
    // BPMN 2.0.2 §10.9 (`BPMN-2.0.2.md:9254`); pinned CIB never reads `isImmediate` (CIB-LIM-0073).
    code: "flow.notImmediate",
    description: "a flow that is not immediate",
    mutate: notImmediate,
    control: (program) => program,
  },
  {
    code: "flow.notImmediate",
    description: "a flow that is not immediate, under every CIB reading of a forbidden form",
    mutate: selecting(everyCibReading, notImmediate),
    control: selecting(everyCibReading),
  },
];

refusalTests("flow", rows);

// The footprint counts reads as well as writes: the value a branch reads would otherwise depend on whether the sibling's
// write ran first, which no input states (audit of round 7, finding 2).
test("flow: a branch that reads a name a sibling branch writes is refused as flow.concurrentWrite", () => {
  assert.equal(refusalOf(racing("x", "y", "x")(base())), "flow.concurrentWrite", "an output mapping's source");
  assert.equal(refusalOf(racing("x", "y", "source", "x")(base())), "flow.concurrentWrite", "an outgoing condition");
  assert.equal(refusalOf(racing("x", "y", "z")(base())), null);
  assert.equal(refusalOf(racing("x", "y", "source", "z")(base())), null);
});

// A write releases the held Activities waiting on its name, and each release reads all its inputs in the writer's closure,
// so a sibling's write of another input of one commits another state when it runs first.
test("flow: a branch whose write releases a held Activity that reads a name a sibling writes is refused", () => {
  const [first, firstInner] = writer("A", "x", "one");
  const [second, secondInner] = writer("B", "y", "two");
  const beside = (reads: readonly string[], options: Json = {}, dialect = "dataAssociation"): Json => withOptions({
    ...base(), variables: ["x", "y", "z"],
    elements: [start("S"), gateway("P", "parallel"), activity("H", userWork(), { inputs: reads.map((name) => mapping(`i${name}`, variable(name), dialect)) }),
      activity("V", userWork()), gateway("F", "parallel"), ...first, ...second, end("EH"), end("EA"), end("EB")],
    flows: [flow("s", "S", "P"), flow("p1", "P", "H"), flow("p2", "P", "V"), flow("v", "V", "F"), flow("a", "F", "A"), flow("b", "F", "B"),
      flow("h", "H", "EH"), flow("ea", "A", "EA"), flow("eb", "B", "EB"), ...firstInner, ...secondInner],
  }, { branchSchedule: "orderInvariant", ...options });
  assert.equal(refusalOf(beside(["x", "y"])), "flow.concurrentWrite");
  assert.equal(refusalOf(beside(["x", "z"])), null, "the released Activity reads no name the sibling writes");
  assert.equal(refusalOf(beside(["x"])), null, "one input");
});

// R-24: a non-interrupting Event Sub-Process may be held once per trigger, so one write of its input releases every held
// occurrence in an order no input states; each release then writes its start's values, which the next one reads when
// they write its own input.
test("flow: a held Event Sub-Process whose start writes its own input is refused under orderInvariant", () => {
  const program = (outputs: Json[]): Json => {
    const trigger = message({ messageRef: "M", name: text("M") });
    return withOptions({
      ...base(), variables: ["x"],
      elements: [start("S"), activity("W", userWork()), end("E"),
        scope("K", { eventSubProcess: { start: subscription(trigger, outputs), interrupting: false } }, {},
          { inputs: [mapping("ix", variable("x"), "dataAssociation")] }),
        start("KS", trigger, outputs, "K"), end("KE", "none", "K")],
      flows: [flow("s", "S", "W"), flow("w", "W", "E"), flow("k", "KS", "KE")],
    }, { branchSchedule: "orderInvariant" });
  };
  assert.equal(refusalOf(program([mapping("x", variable("payload"), "dataAssociation")])), "flow.concurrentWrite");
  assert.equal(refusalOf(program([])), null, "a start that writes nothing");
});

// R-49: under `activityLocals` a framed occurrence that may hold would stand without its frame; the standards reading
// frames no element, and an unframed Task's hold keeps no frame to miss.
test("flow: a framed element whose Data Input Association may hold is refused under activityLocals alone", () => {
  const inputs = { inputs: [mapping("ix", variable("x"), "dataAssociation")] };
  const program = (envelope: Json, localValues: string): Json => withOptions(continuingBoundaries({
    ...base(), variables: ["x"],
    elements: [start("S"), activity("H", userWork(), envelope), end("E")],
    flows: [flow("s", "S", "H"), flow("h", "H", "E")],
  }), { localValues });
  const bounded = { ...inputs, boundaries: [boundary("TB", signal(), { interrupting: false })] };
  assert.equal(refusalOf(program(bounded, "activityLocals")), "flow.heldFrame");
  assert.equal(refusalOf(program(bounded, "outputSet")), null, "the standards reading");
  assert.equal(refusalOf(program(inputs, "activityLocals")), null, "a Task CIB parses as no scope");
  const heldEventSubProcess = (localValues: string): Json => {
    const trigger = message({ messageRef: "M", name: text("M") });
    return withOptions({
      ...base(), variables: ["x"],
      elements: [start("S"), activity("W", userWork()), end("E"),
        scope("K", { eventSubProcess: { start: subscription(trigger, []), interrupting: false } }, {}, inputs),
        start("KS", trigger, [], "K"), end("KE", "none", "K")],
      flows: [flow("s", "S", "W"), flow("w", "W", "E"), flow("k", "KS", "KE")],
    }, { localValues });
  };
  assert.equal(refusalOf(heldEventSubProcess("activityLocals")), "flow.heldFrame");
  assert.equal(refusalOf(heldEventSubProcess("outputSet")), null, "the standards reading");
});

// Only an Activity that may be held when the split fires is released by its branches' writes: one whose token may rest
// beside the split's. What one token passes before the split, after the join or behind a wait of a branch is not.
test("flow: a held Activity that no token may rest on beside a split leaves its branches free to write its inputs", () => {
  const [first, firstInner] = writer("A", "x", "one");
  const [second, secondInner] = writer("B", "y", "two");
  const held = (id: string, parent: string | null = null): Json => {
    const element = activity(id, userWork(), { inputs: ["x", "y"].map((name) => mapping(`i${name}`, variable(name), "dataAssociation")) });
    const body = element.activity as Json;
    return { activity: { ...body, header: { ...(body.header as Json), parent } } };
  };
  const gathers = (elements: readonly Json[], flows: readonly Json[]): string | null => refusalOf({
    ...base(), variables: ["x", "y"],
    elements: [start("S"), gateway("F", "parallel"), ...first, ...second, ...elements], flows: [...flows, flow("a", "F", "A"), flow("b", "F", "B"), ...firstInner, ...secondInner],
  });
  const joined = [flow("ja", "A", "J"), flow("jb", "B", "J")];
  assert.equal(gathers([gateway("J", "parallel"), held("H"), end("E")], [flow("s", "S", "F"), ...joined, flow("j", "J", "H"), flow("h", "H", "E")]), null, "after the join");
  assert.equal(gathers([gateway("J", "parallel"), held("H"), end("E")], [flow("s", "S", "H"), flow("h", "H", "F"), ...joined, flow("j", "J", "E")]), null, "before the split");
  assert.equal(gathers([gateway("J", "parallel"), activity("U", userWork()), held("H"), end("E")],
    [flow("s", "S", "F"), flow("ja", "A", "U"), flow("u", "U", "H"), flow("h", "H", "J"), flow("jb", "B", "J"), flow("j", "J", "E")]), null, "behind a wait of a branch");
  assert.equal(gathers([gateway("J", "parallel"), held("H"), gateway("F2", "parallel"), activity("U", userWork()), activity("V", userWork()), gateway("J2", "parallel"), end("E")],
    [flow("s", "S", "F"), ...joined, flow("j", "J", "H"), flow("h", "H", "F2"), flow("u", "F2", "U"), flow("v", "F2", "V"), flow("ju", "U", "J2"), flow("jv", "V", "J2"), flow("j2", "J2", "E")]),
  null, "with a later block");
  const side = (attached: Json, after: readonly Json[], flows: readonly Json[]): string | null =>
    gathers([activity("T", userWork(), attached), ...after, end("EA"), end("EB")], [flow("s", "S", "T"), flow("t", "T", "F"), flow("ea", "A", "EA"), flow("eb", "B", "EB"), ...flows]);
  const aside = (interrupting: boolean): string | null => side({ boundaries: [boundary("TB", signal(), { interrupting })] }, [held("H"), end("EH")], [flow("tb", "TB", "H"), flow("h", "H", "EH")]);
  assert.equal(aside(false), "flow.concurrentWrite", "on the path of a boundary that does not interrupt");
  assert.equal(aside(true), null, "on the path of one that does, whose token leaves the split's way");
  assert.equal(side({}, [scope("P", eventSubProcess(signal(), false)), start("PS", signal(), [], "P"), held("H", "P"), end("PE", "none", "P")], [flow("ps", "PS", "H"), flow("h", "H", "PE")]),
    "flow.concurrentWrite", "in an Event Sub-Process");
});

test("flow: Inclusive joins and splits of any shape are admitted", () => {
  assert.equal(refusalOf(diverging("inclusive", simpleBoolean())(base())), null, "a split that may select nothing rolls back");
  assert.equal(refusalOf(region("manual")(base())), null, "a branch no work arms");
  assert.equal(refusalOf(region(userWork(), crossEntry)(base())), null, "an incoming flow from outside the region");
});

test("flow: a dangling flow, list or default reference is refused as il.reference", () => {
  const dangling = withFlows(base(), flow("fx", "T", "Missing"));
  assert.equal(refusalOf(dangling, true), "il.reference");
  const unlisted = withFlows(base(), flow("fx", "S", "E"));
  assert.equal(refusalOf(unlisted, true), "il.reference");
  assert.equal(refusalOf(unlisted), null, "listing the flow at both ends admits it");
  const scoped = endAfter(append(task(scope("T", "embedded"))(base()), start("XS", null, [], "T")), "XS");
  assert.equal(refusalOf(scoped), null);
  assert.equal(refusalOf(withFlows(scoped, flow("fx", "XS", "E"))), "il.reference", "a flow from a Scope's child to an element outside it");
  const outsideDefault = replace(base(), "T", gateway("T", { exclusive: { candidates: ["f2"], default: "f1" } }));
  assert.equal(refusalOf(outsideDefault, true), "il.reference");
  assert.equal(refusalOf(base(), true), null);
});

// The guard `Host.publicFlow` relies on: copies of one authored flow never share a program identifier.
test("flow: a flow identifier repeated anywhere in the program is refused as il.reference", () => {
  const ids = ((base()["flows"] as Array<{ id: string }>).map((entry) => entry.id));
  assert.equal(refusalOf(withFlows(base(), flow(ids[0]!, "S", "E"))), "il.reference");
  assert.equal(refusalOf(withFlows(base(), flow("fx", "S", "E"))), null);
});
