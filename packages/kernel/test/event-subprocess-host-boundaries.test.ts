/**
 * An interrupting Event Sub-Process start withdraws the event-triggered boundaries of the Sub-Process it interrupts
 * (#100, CIB-INT-0044): once it starts, the parent is Terminating and "no new Event Handlers can be initiated or
 * started" (BPMN 2.0.2 §13.5.4), and a boundary Event is an Event Handler of its Activity (§10.5.6). Timer, Message,
 * Signal and Conditional boundaries go, interrupting or not; a path a non-interrupting boundary started before stays.
 * A Multi-Instance body keeps its boundaries, since the start interrupts one instance only (§13.5.4), and a Call keeps
 * its boundaries when an Event Sub-Process of the process it calls starts, CIB's reading under the CIB profiles
 * (`message-esp-interrupting/called-abort-then-reminder`).
 *
 * The Sub-Process `R` runs `RS → I → RE` and declares the interrupting Event Sub-Process `H` (`HS → HU → HE`); `R`
 * carries the boundaries the case names, each leading to its own User Task, and is followed by the User Task `F`.
 * The withdrawal happens at the start's firing, so a second receiver of the same stimulus finds the boundary gone; a
 * Signal throw that reaches both runs them in arming order and is refused at admission under `orderInvariant`, and a
 * write that makes both true is one contest the input's ranking decides.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, base, boundary, callWork, catchEvent, definitionRef, duration, end, eventSubProcess, flow, juel, loop, message,
  scope, signal, signalThrow, start, text, throwing, userWork, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const cib = { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed", branchSchedule: "declarationDepthFirst", evaluator: "juel",
  conditionalRetrigger: "eachWrite", submission: "installsVariables" };
const standards = { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed", branchSchedule: "orderInvariant" };

const abort = message({ messageRef: "MA", name: text("abortRegion") });
const hold = message({ messageRef: "MH", name: text("holdRegion") });
const level: Json = {
  condition: {
    payload: {
      condition: juel({ identifier: { name: "level" } }, { integer: { digits: "5" } }, { binary: { payload: { op: "gt", left: 0, right: 1 } } }),
      variableName: null, variableEvents: [],
    },
  },
};

/** The boundary `id` of `R` with `trigger`, leading to the User Task `<id>T`. */
type Attached = Readonly<{ id: string; trigger: Json; interrupting: boolean }>;

/**
 * `S → R → F → E`, `R` running `RS → I → RE` (or `RS → I → X → RE` with the Signal throw `X` when `throws`) with the
 * `boundaries` and the interrupting Event Sub-Process `H` (`HS → HU → HE`) started by `startTrigger`. `R` loops once per
 * item of `items` when `looping`. When `resumes`, the handler first waits at the Signal catch `HC` and each boundary's
 * path first passes the Signal throw `<id>X`, which resumes it.
 */
function region(boundaries: readonly Attached[], startTrigger: Json = abort, shape: { throws?: boolean; looping?: boolean; resumes?: boolean } = {}): Json {
  const program = base();
  const body = shape.throws === true ? ["RS", "I", "X", "RE"] : ["RS", "I", "RE"];
  const path = (prefix: string, [via, element]: [string, Json], from: string, to: string): [Json[], Json[]] =>
    shape.resumes === true ? [[element], [flow(`${prefix}1`, from, via), flow(`${prefix}0`, via, to)]] : [[], [flow(`${prefix}1`, from, to)]];
  const handler = path("H", ["HC", catchEvent("HC", signal(), [], "H")], "HS", "HU");
  const paths = boundaries.map(({ id }) => path(id, [`${id}X`, throwing(`${id}X`, signalThrow)], id, `${id}T`));
  return wired({
    ...program,
    variables: ["level", "items"],
    elements: [
      start("S"),
      scope("R", "embedded", {}, {
        boundaries: boundaries.map(({ id, trigger, interrupting }) => boundary(id, trigger, { interrupting })),
        multiInstance: shape.looping === true ? loop({ outputDataItem: null }) : null,
      }),
      activity("F", userWork()), end("E"),
      start("RS", null, [], "R"), activity("I", userWork(), {}, "R"), end("RE", "none", "R"),
      ...(shape.throws === true ? [throwing("X", signalThrow, "R")] : []),
      scope("H", eventSubProcess(startTrigger, true), {}, {}, "R"), start("HS", startTrigger, [], "H"),
      activity("HU", userWork(), {}, "H"), end("HE", "none", "H"), ...handler[0],
      ...boundaries.flatMap(({ id }) => [activity(`${id}T`, userWork()), end(`${id}E`)]), ...paths.flatMap(([elements]) => elements),
    ],
    flows: [
      flow("f1", "S", "R"), flow("f2", "R", "F"), flow("f3", "F", "E"),
      ...body.slice(1).map((target, index) => flow(`r${index}`, body[index] as string, target)),
      ...handler[1], flow("h2", "HU", "HE"),
      ...paths.flatMap(([, flows]) => flows), ...boundaries.map(({ id }) => flow(`${id}2`, `${id}T`, `${id}E`)),
    ],
  });
}

const deadline: Attached = { id: "D", trigger: duration("PT1H"), interrupting: true };
const held: Attached = { id: "M", trigger: hold, interrupting: true };
const halt: Attached = { id: "G", trigger: signal(), interrupting: true };
const reminder: Attached = { id: "N", trigger: duration("PT30M"), interrupting: false };
const leveled: Attached = { id: "C", trigger: level, interrupting: false };
const every = [deadline, held, halt, reminder, leveled];

function admitted(json: Json, options: Json = cib): Program {
  const decoded = decodeProgram(withOptions(json, options));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

function refusal(json: Json, options: Json): string | null {
  const decoded = decodeProgram(withOptions(json, options));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return admit(decoded.value);
}

const at = (element: string, instance = "I"): Json => ({ processInstanceId: instance, elementId: element, activation: 1 });
const begin = (variables: Json[] = [], over: Json = {}): Json => ({ kind: "start", instanceId: "I", variables, ...over });
const deliver = (element: string, trigger: Json, instance = "I"): Json => ({ kind: "deliver", occurrence: at(element, instance), trigger });
const aborted = deliver("HS", { kind: "message", channel: { kind: "directMessage", messageId: "MA" } });
const fire = (element: string, logicalTimeMs: number): Json => ({ kind: "timerFire", logicalTimeMs, occurrence: at(element) });
const complete = (element: string, values: Json[] = [], over: Json = {}): Json =>
  ({ kind: "command", occurrence: at(element), action: { kind: "completeUserTask", values }, ...over });
const levelOf = (value: number): Json[] => [{ name: "level", value: { kind: "integer", value } }];
const ranked = (...elements: string[]): Json => ({ conditionChoices: elements.map((elementId) => ({ elementId })) });

function run(program: Program, raws: readonly Json[]): Outcome {
  let state: State | null = null;
  let outcome: Outcome | null = null;
  for (const [index, raw] of raws.entries()) {
    const input = stimulusFromJson({ commandId: `c${index}`, ...raw });
    assert.ok(input.ok, input.ok ? "" : input.refusal);
    outcome = step(program, state, input.value[1]);
    if (!outcome.ok) return outcome;
    state = outcome.value;
  }
  assert.ok(outcome !== null);
  return outcome;
}

const waiting = (outcome: Outcome): string[] => {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return valuesOf(outcome.value.openItems).map((item) => item.element).sort();
};
const rejected = (outcome: Outcome): string => {
  assert.ok(!outcome.ok && outcome.failure.tag === "rejected", JSON.stringify(outcome));
  return outcome.failure.tag;
};

test("an interrupting Event Sub-Process start withdraws every event-triggered boundary of the Sub-Process it interrupts", () => {
  const program = admitted(region(every));
  assert.deepEqual(waiting(run(program, [begin()])), ["C", "D", "G", "HS", "I", "M", "N"]);
  assert.deepEqual(waiting(run(program, [begin(), aborted])), ["HU"]);
});

test("a withdrawn interrupting Timer, Message or Signal boundary is stale, so the handler runs on", () => {
  const program = admitted(region(every));
  rejected(run(program, [begin(), aborted, fire("D", 3_600_000)]));
  rejected(run(program, [begin(), aborted, deliver("M", { kind: "message", channel: { kind: "directMessage", messageId: "MH" } })]));
  rejected(run(program, [begin(), aborted, deliver("G", { kind: "signal", name: "S" })]));
  assert.deepEqual(waiting(run(program, [begin(), aborted, complete("HU")])), ["F"]);
});

test("a withdrawn non-interrupting Timer boundary is stale", () => {
  rejected(run(admitted(region(every)), [begin(), aborted, fire("N", 1_800_000)]));
});

test("a handler's write fires no withdrawn non-interrupting Conditional boundary", () => {
  assert.deepEqual(waiting(run(admitted(region(every)), [begin(), aborted, complete("HU", levelOf(9))])), ["F"]);
});

test("a path a non-interrupting boundary started before the interruption runs on beside the handler", () => {
  const program = admitted(region(every));
  assert.deepEqual(waiting(run(program, [begin(), fire("N", 1_800_000), aborted])), ["HU", "NT"]);
  assert.deepEqual(waiting(run(program, [begin(levelOf(9)), aborted])), ["CT", "HU"]);
});

test("a Multi-Instance body keeps its boundaries when one instance's Event Sub-Process interrupts it", () => {
  const program = admitted(region([deadline], abort, { looping: true }), { ...cib, multiInstanceBinding: "loopReferences", multiInstanceCounters: "cibLocals", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt" });
  const items = [{ name: "items", value: { kind: "list", value: [{ kind: "string", value: "i0" }] } }];
  assert.deepEqual(waiting(run(program, [begin(items), aborted])), ["D", "HU"]);
  assert.deepEqual(waiting(run(program, [begin(items), aborted, fire("D", 3_600_000)])), ["DT"]);
});

/** `S → T → E` where `T` calls `Called` (`CS → CW → CE` with the interrupting Event Sub-Process `CH`) and carries `N`. */
function calling(): Json {
  const program = base();
  return wired({
    ...program,
    elements: [
      start("S"), activity("T", callWork(), { boundaries: [boundary("N", duration("PT30M"), { interrupting: false })] }), end("E"),
      activity("NT", userWork()), end("NE"),
      start("CS"), activity("CW", userWork()), end("CE"),
      scope("CH", eventSubProcess(abort, true)), start("CHS", abort, [], "CH"), activity("CHU", userWork(), {}, "CH"), end("CHE", "none", "CH"),
    ],
    flows: [
      flow("f1", "S", "T"), flow("f2", "T", "E"), flow("n1", "N", "NT"), flow("n2", "NT", "NE"),
      flow("c1", "CS", "CW"), flow("c2", "CW", "CE"), flow("h1", "CHS", "CHU"), flow("h2", "CHU", "CHE"),
    ],
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CW", "CE", "CH"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  });
}

test("a Call keeps its boundaries when an Event Sub-Process at the root of the process it calls interrupts", () => {
  const program = admitted(calling());
  const outcome = run(program, [begin(), deliver("CHS", { kind: "message", channel: { kind: "directMessage", messageId: "MA" } }, "call:1:I:1:T:1")]);
  assert.deepEqual(waiting(outcome), ["CHU", "N"]);
});

test("one Signal throw reaching a boundary of its Sub-Process and that Sub-Process's interrupting start fires them in arming order", () => {
  const shape = region([{ id: "G", trigger: signal(), interrupting: false }], signal(), { throws: true });
  assert.deepEqual(waiting(run(admitted(shape), [begin(), complete("I")])), ["GT", "HU"]);
  // CIB refuses one Signal name twice in the Sub-Process's event scope (CIB-LIM-0026), so the pair needs Signal names
  // that address nothing.
  assert.equal(refusal(shape, { ...cib, signalNames: "addresses" }), "signal.duplicateName");
});

test("under orderInvariant such a Signal throw is refused, its order deciding whether the boundary fires", () => {
  assert.equal(refusal(region([{ id: "G", trigger: signal(), interrupting: false }], signal(), { throws: true }), standards),
    "flow.concurrentInterference");
  assert.equal(refusal(region([{ id: "G", trigger: signal(), interrupting: false }], abort, { throws: true }), standards), null);
});

test("a write making true a boundary of its Sub-Process and that Sub-Process's interrupting start is one contest", () => {
  const program = admitted(region([leveled], level));
  assert.deepEqual(run(program, [begin(), complete("I", levelOf(9))]), { ok: false, failure: { tag: "unsupported", code: "conditions-simultaneous" } });
  assert.deepEqual(waiting(run(program, [begin(), complete("I", levelOf(9), ranked("HS"))])), ["HU"]);
  assert.deepEqual(waiting(run(program, [begin(), complete("I", levelOf(9), ranked("C", "HS"))])), ["CT", "HU"]);
});

test("under orderInvariant that contest is refused where the boundary's path resumes the handler's catch, not where the paths are apart", () => {
  // Ranked first, the boundary's path runs on beside the handler, whose catch opens before or after that path's throw.
  const present: Json = { condition: { payload: { condition: { simpleBoolean: { body: { isPresent: { name: "level" } } } }, variableName: null, variableEvents: [] } } };
  assert.equal(refusal(region([{ ...leveled, trigger: present }], present, { resumes: true }), standards), "flow.concurrentInterference");
  assert.equal(refusal(region([{ ...leveled, trigger: present }], present), standards), null);
  assert.equal(refusal(region([{ ...leveled, trigger: present, interrupting: true }], present, { resumes: true }), standards), null);
});

test("Timers due together are separate inputs: the start that fires first withdraws the other's boundary", () => {
  const program = admitted(region([{ id: "N", trigger: duration("PT1H"), interrupting: false }], duration("PT1H")));
  rejected(run(program, [begin(), fire("HS", 3_600_000), fire("N", 3_600_000)]));
  assert.deepEqual(waiting(run(program, [begin(), fire("N", 3_600_000), fire("HS", 3_600_000)])), ["HU", "NT"]);
});
