/**
 * Refusal tests of `flow.concurrentInterference` (issue #81): under `BranchSchedule.orderInvariant` a split is refused
 * when one branch may, in the closure that begins them, remove work another branch begins (an Error or Escalation
 * caught by an interrupting catcher around the split, a Terminate End, an interrupting Event Sub-Process), resume a
 * Signal subscription another branch opens, or compensate an Activity another branch completes; and when one later
 * Signal broadcast may resume a subscription each branch left open, in the order the split's closure opened them,
 * with continuations that race or interfere. Which of those happens first is the closure's queue order, which BPMN
 * leaves open (Table 13.1, §13.3.1) and no input states.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, append, base, boundary, callWork, catchEvent, definitionRef, end, errorTrigger, eventSubProcess, escalationTrigger, flow, gateway, loop,
  model, refusalOf, refusalTests, replace, scope, signal, signalThrow, start, terminateThrow, text, throwing, userWork, variable, withFlows,
  withOptions,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

const raiseError: Json = { error: { payload: { code: "E", message: null } } };
const raiseEscalation: Json = { escalation: { payload: { code: "X" } } };
const compensateAll: Json = { compensation: { payload: { activity: null, waitForCompletion: true } } };

const idOf = (element: Json): string => ((Object.values(element)[0] as Json).header as Json).id as string;

type Branch = Readonly<{ elements: Json[]; flows: Json[] }>;

/** A branch running `elements` in sequence inside `parent`, its flows named after `prefix`. */
const branch = (prefix: string, ...elements: Json[]): Branch => ({
  elements,
  flows: elements.slice(1).map((next, index) => flow(`${prefix}${String(index)}`, idOf(elements[index] as Json), idOf(next))),
});

/**
 * `S -> R -> E`, the Sub-Process `R` carrying `boundaries` (each to its own User Task) and holding `RS -> F`, a Parallel
 * fork whose flow `fa` begins branch `first` and `fb` branch `second`.
 */
const forkIn = (first: Branch, second: Branch, boundaries: Json[] = []) => (program: Json): Json => {
  const handlers = boundaries.flatMap((attached) => [activity(`H${attached.id as string}`, userWork()), end(`HE${attached.id as string}`)]);
  const handled = boundaries.flatMap((attached) => [
    flow(`to${attached.id as string}`, attached.id as string, `H${attached.id as string}`),
    flow(`from${attached.id as string}`, `H${attached.id as string}`, `HE${attached.id as string}`),
  ]);
  return {
    ...append(replace(program, "T", scope("R", "embedded", {}, { boundaries: boundaries.map((attached) => ({ ...attached, outgoing: [`to${attached.id as string}`] })) })),
      ...handlers, start("RS", null, [], "R"), gateway("F", "parallel", {}, "R"), ...first.elements, ...second.elements),
    flows: [flow("f1", "S", "R"), flow("f2", "R", "E"), ...handled, flow("rs", "RS", "F"),
      flow("fa", "F", idOf(first.elements[0] as Json)), flow("fb", "F", idOf(second.elements[0] as Json)), ...first.flows, ...second.flows],
  };
};

const errorBoundary = boundary("BE", errorTrigger({ code: "E" }));
const waiting = (id: string): Branch => branch(id, activity(id, userWork(), {}, "R"), end(`${id}End`, "none", "R"));

const rows: Row[] = [
  {
    code: "flow.concurrentInterference",
    description: "a branch whose Error End R's interrupting boundary catches beside a sibling's User Task",
    mutate: forkIn(branch("a", end("A", raiseError, "R")), waiting("U"), [errorBoundary]),
    control: forkIn(branch("a", end("A", "none", "R")), waiting("U"), [errorBoundary]),
  },
  {
    code: "flow.concurrentInterference",
    description: "a branch whose Escalation End an interrupting boundary of R catches beside a sibling's User Task",
    mutate: forkIn(branch("a", end("A", raiseEscalation, "R")), waiting("U"), [boundary("BX", escalationTrigger({ code: "X" }))]),
    control: forkIn(branch("a", end("A", raiseEscalation, "R")), waiting("U"),
      [boundary("BX", escalationTrigger({ code: "X" }), { interrupting: false })]),
  },
  {
    code: "flow.concurrentInterference",
    description: "a branch whose Error an interrupting Event Sub-Process of R catches beside a sibling's User Task",
    // The standards profile refuses every interrupting Event Sub-Process (`profile.interruptedScopeEnd.terminated`).
    mutate: (program) => withOptions(withFlows(append(forkIn(branch("a", end("A", raiseError, "R")), waiting("U"))(program),
      scope("H", eventSubProcess(errorTrigger({ code: "E" }), true), {}, {}, "R"),
      start("HS", errorTrigger({ code: "E" }), [], "H"), end("HE", "none", "H")), flow("hs", "HS", "HE")), { branchSchedule: "orderInvariant", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" }),
    control: (program) => withOptions(withFlows(append(forkIn(branch("a", end("A", "none", "R")), waiting("U"))(program),
      scope("H", eventSubProcess(errorTrigger({ code: "E" }), true), {}, {}, "R"),
      start("HS", errorTrigger({ code: "E" }), [], "H"), end("HE", "none", "H")), flow("hs", "HS", "HE")), { branchSchedule: "orderInvariant", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" }),
  },
  {
    code: "flow.concurrentInterference",
    description: "a branch whose Signal throw resumes the Signal catch a sibling opens",
    mutate: forkIn(branch("a", throwing("A", signalThrow, "R"), end("AEnd", "none", "R")),
      branch("b", catchEvent("C", signal(), [], "R"), activity("U", userWork(), {}, "R"), end("UEnd", "none", "R"))),
    control: forkIn(branch("a", throwing("A", "none", "R"), end("AEnd", "none", "R")),
      branch("b", catchEvent("C", signal(), [], "R"), activity("U", userWork(), {}, "R"), end("UEnd", "none", "R"))),
  },
  {
    code: "flow.concurrentInterference",
    description: "a branch whose Compensation throw may find the record of a Sub-Process a sibling completes",
    mutate: (program) => withFlows(append(forkIn(branch("a", throwing("A", compensateAll, "R"), end("AEnd", "none", "R")),
      branch("b", scope("B", "embedded", {}, { compensationHandlers: ["HB"] }, "R"), end("BEnd", "none", "R")))(program),
    start("BS", null, [], "B"), end("BE", "none", "B"), activity("HB", userWork(), { incoming: [], outgoing: [], forCompensation: true }, "R")),
    flow("bs", "BS", "BE")),
    control: (program) => withFlows(append(forkIn(branch("a", throwing("A", "none", "R"), end("AEnd", "none", "R")),
      branch("b", scope("B", "embedded", {}, { compensationHandlers: ["HB"] }, "R"), end("BEnd", "none", "R")))(program),
    start("BS", null, [], "B"), end("BE", "none", "B"), activity("HB", userWork(), { incoming: [], outgoing: [], forCompensation: true }, "R")),
    flow("bs", "BS", "BE")),
  },
  {
    code: "flow.concurrentInterference",
    description: "two branches' Signal catches one broadcast resumes, one continuing to an Error End R's boundary catches",
    mutate: forkIn(branch("a", catchEvent("CA", signal(), [], "R"), end("A", raiseError, "R")),
      branch("b", catchEvent("CB", signal(), [], "R"), activity("U", userWork(), {}, "R"), end("UEnd", "none", "R")), [errorBoundary]),
    control: forkIn(branch("a", catchEvent("CA", signal(), [], "R"), end("A", "none", "R")),
      branch("b", catchEvent("CB", signal(), [], "R"), activity("U", userWork(), {}, "R"), end("UEnd", "none", "R")), [errorBoundary]),
  },
];

refusalTests("flow interference", rows);

/**
 * `S -> F (Parallel fork)` into `A`, a Call of `Q`, and the sibling path `beside`, each to its own End or, with `joined`, to
 * a Parallel join `J`; `Q` runs `QS -> called...`, ending at `called`'s last element, and holds `inQ` besides (issue #219).
 */
const callBeside = (called: Json[], beside: Json[], options: { joined?: boolean; inQ?: Json[]; inQFlows?: Json[] } = {}) =>
  (program: Json): Json => {
    const joined = options.joined ?? false;
    const chain = (prefix: string, path: string[]): Json[] =>
      path.slice(1).map((next, index) => flow(`${prefix}${String(index)}`, path[index] as string, next));
    const last = idOf(beside.at(-1) as Json);
    const shaped = model([start("S"), gateway("F", "parallel"), activity("A", callWork({ calledElement: text("Q") })), ...beside,
      ...(joined ? [gateway("J", "parallel"), end("E")] : [end("EA"), end("EB")]), start("QS"), ...called, ...(options.inQ ?? [])], [
      flow("s", "S", "F"), flow("fa", "F", "A"), flow("fb", "F", idOf(beside[0] as Json)), ...chain("b", beside.map(idOf)),
      ...chain("q", ["QS", ...called.map(idOf)]), ...(options.inQFlows ?? []),
      ...(joined ? [flow("aj", "A", "J"), flow("bj", last, "J"), flow("j", "J", "E")] : [flow("ae", "A", "EA"), flow("be", last, "EB")]),
    ])(program);
    const children = ["QS", ...called.map(idOf), ...(options.inQ ?? []).filter((element) =>
      ((Object.values(element)[0] as Json).header as Json).parent === null).map(idOf)];
    return { ...shaped, processes: [{ definition: definitionRef("Q"), children, variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] };
  };

/** `Q`'s non-interrupting Event Sub-Process `QH` started by `trigger`, `QHS -> QHE`. */
const calledEventSubProcess: Json[] = [scope("QH", eventSubProcess(signal(), false)), start("QHS", signal(), [], "QH"),
  end("QHE", "none", "QH")];

// A Call's entry begins its called process's none start in the same closure (`Kernel.Feature.Work.Call.invoke`), so what
// that start begins counts in the Call's branch as a Scope's entered children do (issue #219).
const calledRows: Row[] = [
  {
    code: "flow.concurrentInterference",
    description: "a Call whose called process waits at a Signal catch a sibling's Signal throw resumes",
    mutate: callBeside([catchEvent("QK", signal()), end("QE")], [throwing("X", signalThrow)]),
    control: callBeside([activity("QK", userWork()), end("QE")], [throwing("X", signalThrow)]),
  },
  {
    code: "flow.concurrentInterference",
    description: "a Call whose called process waits at a Signal catch a sibling's Signal throw resumes, both joined",
    mutate: callBeside([catchEvent("QK", signal()), end("QE")], [throwing("X", signalThrow)], { joined: true }),
    control: callBeside([activity("QK", userWork()), end("QE")], [throwing("X", signalThrow)], { joined: true }),
  },
  {
    code: "flow.concurrentInterference",
    description: "a Call whose called process's Signal throw resumes the Signal catch a sibling opens",
    mutate: callBeside([throwing("QT", signalThrow), end("QE")], [catchEvent("K", signal()), activity("U", userWork())]),
    control: callBeside([throwing("QT", "none"), end("QE")], [catchEvent("K", signal()), activity("U", userWork())]),
  },
  {
    code: "flow.concurrentInterference",
    description: "a Call whose entry opens its called process's Signal Event Sub-Process beside a sibling's Signal throw",
    mutate: callBeside([activity("QU", userWork()), end("QE")], [throwing("X", signalThrow)],
      { inQ: calledEventSubProcess, inQFlows: [flow("qh", "QHS", "QHE")] }),
    control: callBeside([activity("QU", userWork()), end("QE")], [throwing("X", "none")],
      { inQ: calledEventSubProcess, inQFlows: [flow("qh", "QHS", "QHE")] }),
  },
];

refusalTests("flow interference across a Call", calledRows);

test("flow interference across a Call: removing one Call removes nothing another Call of its called process begins", () => {
  // Both branches call `Q`, which waits at `QU`; `A`'s interrupting Error boundary removes `A` and the called instance
  // `A` starts, never the one `B` starts, so `B`'s entry into `Q` is no work `A`'s removal reaches (claim-intake's shape,
  // `scenarios/open-rows/escalation-call-propagation`).
  const twoCalls = (program: Json): Json => {
    const shaped = callBeside([activity("QU", userWork()), end("QE")], [activity("B", callWork({ calledElement: text("Q") }))])(program);
    return {
      ...append(replace(shaped, "A", activity("A", callWork({ calledElement: text("Q") }),
        { boundaries: [{ ...boundary("BA", errorTrigger({ code: "E" })), outgoing: ["toH"] }] })), activity("H", userWork()), end("HE")),
      flows: [...(shaped.flows as Json[]), flow("toH", "BA", "H"), flow("h", "H", "HE")],
    };
  };
  assert.equal(refusalOf(twoCalls(base())), null);
});

test("flow interference across a Call: a Terminate End in one called instance removes nothing another Call's instance begins", () => {
  // Both branches call `Q`, `QS -> QT`, a Terminate End: `A`'s instance's Terminate removes its own instance's level,
  // never the instance `B` starts, though both begin `QS` and `QT`. The standards profile refuses a called process's
  // Terminate End (`profile.abnormalScopeEnd.withoutOutflow`).
  const twoCalls = callBeside([end("QT", terminateThrow)], [activity("B", callWork({ calledElement: text("Q") })), activity("U", userWork())]);
  assert.equal(refusalOf(withOptions(twoCalls(base()), { branchSchedule: "orderInvariant", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })), null);
});

/**
 * `S -> F (Parallel fork)` into one branch per Call of `Q` in `calls` and, given, `beside`, each to its own End; a Call
 * with a code has an interrupting Error boundary taking it to a User Task. `Q` runs `QS -> QErr`, an Error End raising
 * `E`, and with `handled` holds an interrupting Error Event Sub-Process taking `E` (issue #219).
 */
const errorCalls = (calls: ReadonlyArray<readonly [string, string | null]>, beside: Json | null, handled = false) =>
  (program: Json): Json => {
    const elements: Json[] = [start("S"), gateway("F", "parallel")];
    const flows: Json[] = [flow("s", "S", "F")];
    for (const [id, code] of calls) {
      elements.push(activity(id, callWork({ calledElement: text("Q") }),
        code === null ? {} : { boundaries: [{ ...boundary(`B${id}`, errorTrigger({ code })), outgoing: [`b${id}`] }] }), end(`E${id}`));
      flows.push(flow(`f${id}`, "F", id), flow(`e${id}`, id, `E${id}`));
      if (code !== null) {
        elements.push(activity(`H${id}`, userWork()), end(`HE${id}`));
        flows.push(flow(`b${id}`, `B${id}`, `H${id}`), flow(`h${id}`, `H${id}`, `HE${id}`));
      }
    }
    if (beside !== null) {
      const id = idOf(beside);
      elements.push(beside, end(`E${id}`));
      flows.push(flow(`f${id}`, "F", id), flow(`e${id}`, id, `E${id}`));
    }
    elements.push(start("QS"), end("QErr", { error: { payload: { code: "E", message: null } } }));
    flows.push(flow("q", "QS", "QErr"));
    if (handled) {
      elements.push(scope("QH", eventSubProcess(errorTrigger({ code: "E" }), true)), start("QHS", errorTrigger({ code: "E" }), [], "QH"),
        end("QHE", "none", "QH"));
      flows.push(flow("qh", "QHS", "QHE"));
    }
    const shaped = model(elements, flows)(program);
    return {
      ...(handled ? withOptions(shaped, { branchSchedule: "orderInvariant", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" }) : shaped),
      processes: [{ definition: definitionRef("Q"), children: ["QS", "QErr", ...(handled ? ["QH"] : [])], variables: [], executable: true,
        declarations: [], priorities: { job: null, task: null }, listeners: [] }],
    };
  };

// A called instance's Error reaches only its own Call's catchers and the levels above that Call, never another Call's of
// the same process; it fails the whole instance only when none of those takes it (issue #219). Each control is admitted
// and each refused form races in the schedule oracle (2026-12-09).
const calledErrorRows: Row[] = [
  {
    code: "flow.concurrentInterference",
    description: "a Call whose called process's Error its own boundary does not take, beside a User Task",
    mutate: errorCalls([["A", "F"]], activity("U", userWork())),
    control: errorCalls([["A", "E"]], activity("U", userWork())),
  },
  {
    code: "flow.concurrentInterference",
    description: "two Calls of one process raising an Error, one Call's boundary not taking it",
    mutate: errorCalls([["A", "E"], ["B", "F"]], null),
    control: errorCalls([["A", "E"], ["B", "E"]], null),
  },
  {
    code: "flow.concurrentInterference",
    description: "two Calls of one process raising an Error, one Call with a boundary taking it, the other with none",
    mutate: errorCalls([["A", "E"], ["B", null]], null),
    control: errorCalls([["A", "E"], ["B", null]], null, true),
  },
];

refusalTests("flow interference across a Call's Error", calledErrorRows);

/** `S -> F (Parallel fork) -> A, B` at the process level, where `A` is `first`, an End Event, and `B` a User Task before the End Event `E`. */
const rootFork = (first: Json) => (program: Json): Json => ({
  ...append(replace(program, "T", gateway("T", "parallel")), first, activity("B", userWork())),
  flows: [flow("f1", "S", "T"), flow("a", "T", "A"), flow("b", "T", "B"), flow("bb", "B", "E")],
});

test("flow interference: a process-level Terminate End beside a sibling's User Task is refused", () => {
  assert.equal(refusalOf(rootFork(end("A", terminateThrow))(base())), "flow.concurrentInterference");
  assert.equal(refusalOf(rootFork(end("A", "none"))(base())), null);
});

test("flow interference: an Error caught inside the branch's own Sub-Process removes nothing a sibling begins", () => {
  const own = (program: Json): Json => {
    const forked = forkIn(branch("a", scope("P", "embedded", {}, { boundaries: [boundary("BP", errorTrigger({ code: "E" }), { outgoing: ["toBP"] })] }, "R"),
      end("AEnd", "none", "R")), waiting("U"))(program);
    return {
      ...append(forked, start("PS", null, [], "P"), end("PE", raiseError, "P"), activity("HP", userWork(), {}, "R"), end("HPE", "none", "R")),
      flows: [...(forked.flows as Json[]), flow("ps", "PS", "PE"), flow("toBP", "BP", "HP"), flow("hp", "HP", "HPE")],
    };
  };
  assert.equal(refusalOf(own(base())), null);
});

test("flow interference: CIB's declaration-order schedule admits every interfering split (CIB-OP-0016)", () => {
  const cib = (shape: (program: Json) => Json) => (program: Json): Json => withOptions(shape(program), { branchSchedule: "declarationDepthFirst" });
  for (const row of rows) assert.equal(refusalOf(cib(row.mutate)(base())), null, row.description);
});

/**
 * `S -> M -> E`, a parallel Multi-Instance Sub-Process `M` over `items`, each instance running `MS -> body...`, closed by the
 * body's own End Event or else by `ME`: an instance's removal of the body or resumption of what a sibling instance opens
 * is `multiInstance.concurrentInstances`.
 */
const looping = (...body: Json[]) => (program: Json): Json => {
  const instance = replace(program, "T", scope("M", "embedded", {}, {
    multiInstance: loop({ count: { collection: { items: variable("items") } }, outputDataItem: null }),
    boundaries: [{ ...errorBoundary, outgoing: ["toBE"] }],
  }));
  const closed = ((body.at(-1)?.event as Json | undefined)?.payload as Json | undefined)?.placement === "finish";
  const closing = closed ? [] : [end("ME", "none", "M")];
  const ids = ["MS", ...body.map(idOf), ...closing.map(idOf)];
  return {
    ...append(instance, start("MS", null, [], "M"), ...body, ...closing, activity("HO", userWork()), end("HOE")),
    flows: [flow("f1", "S", "M"), flow("f2", "M", "E"), ...ids.slice(1).map((next, index) => flow(`m${String(index)}`, ids[index] as string, next)),
      flow("toBE", "BE", "HO"), flow("ho", "HO", "HOE")],
  };
};

test("multi-instance interference: an instance whose Error the body's boundary catches is refused", () => {
  assert.equal(refusalOf(looping(throwing("X", "none", "M"), end("XE", raiseError, "M"))(base())), "multiInstance.concurrentInstances");
  assert.equal(refusalOf(looping(throwing("X", "none", "M"), end("XE", "none", "M"))(base())), null);
});

test("multi-instance interference: an instance whose Signal throw resumes a sibling instance's catch is refused", () => {
  assert.equal(refusalOf(looping(catchEvent("C", signal(), [], "M"), throwing("X", signalThrow, "M"))(base())), null,
    "a catch an instance stops at precedes its own throw");
  assert.equal(refusalOf(looping(throwing("X", signalThrow, "M"), catchEvent("C", signal(), [], "M"))(base())), "multiInstance.concurrentInstances");
});

/** The called process `Q`, `QS -> path... -> QE`, as the program's one called process. */
const calling = (program: Json, ...path: Json[]): Json => {
  const ids = ["QS", ...path.map(idOf), "QE"];
  return {
    ...append(program, start("QS"), ...path, end("QE")),
    flows: [...(program.flows as Json[]), ...ids.slice(1).map((next, index) => flow(`q${String(index)}`, ids[index] as string, next))],
    processes: [{ definition: definitionRef("Q"), children: ids, variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  };
};

test("multi-instance interference: a Call instance whose called process's Signal throw resumes a sibling's called catch is refused", () => {
  const instances = (...path: Json[]) => calling(replace(base(), "T",
    activity("T", callWork({ calledElement: text("Q") }), { multiInstance: loop({ outputDataItem: null }) })), ...path);
  assert.equal(refusalOf(instances(throwing("QT", signalThrow), catchEvent("QK", signal()))), "multiInstance.concurrentInstances");
  assert.equal(refusalOf(instances(catchEvent("QK", signal()), throwing("QT", signalThrow))), null,
    "a catch the called instance stops at precedes its own throw");
});

test("multi-instance interference: an instance whose Signal throw resumes the catch a sibling instance's Call opens is refused", () => {
  // `S -> M -> E`, the parallel Multi-Instance Sub-Process `M` running `MS -> X -> C -> ME`, `C` a Call of `Q`; unlike
  // `looping`'s, `M` carries no Error boundary, which any Call's raise would reach.
  const instances = (thrown: Json | string) => calling({
    ...append(replace(base(), "T", scope("M", "embedded", {}, { multiInstance: loop({ outputDataItem: null }) })),
      start("MS", null, [], "M"), throwing("X", thrown, "M"), activity("C", callWork({ calledElement: text("Q") }), {}, "M"), end("ME", "none", "M")),
    flows: [flow("f1", "S", "M"), flow("f2", "M", "E"), flow("m0", "MS", "X"), flow("m1", "X", "C"), flow("m2", "C", "ME")],
  }, catchEvent("QK", signal()));
  assert.equal(refusalOf(instances(signalThrow)), "multiInstance.concurrentInstances");
  assert.equal(refusalOf(instances("none")), null);
});
