import assert from "node:assert/strict";
import { test } from "node:test";

import { classifyFinalState, FinalState, undeclaredWaits, unnamedFirings, unstablePopulationStates, type HostViewJson } from "./stable-state.ts";

const occurrence = (elementId: string, role = "element", processInstanceId = "I") => ({ processInstanceId, elementId, activation: 1, role });
const started = (elementId: string, sourceType: string, role = "element", instance = "I") =>
  ({ occurrence: occurrence(elementId, role, instance), sourceType });
const view = (journal: HostViewJson["journal"], status = "running", openWaits: unknown[] = []): HostViewJson => ({ status, openWaits, journal });
// Sub encloses T and Join; Other is a sibling container; the Call C's called process holds CT.
const parents: Readonly<Record<string, string | null>> = { Sub: null, T: "Sub", Join: "Sub", A: null, Other: null, C: null, CT: null, B: null };
const parentOf = (element: string): string | null => parents[element] ?? null;
const classify = (views: HostViewJson[]) => classifyFinalState(views, parentOf);
const reason = (views: HostViewJson[]): string => { const result = classify(views); return result.kind === FinalState.Unstable ? result.reason : result.kind; };

test("a final state that ended or waits is stable", () => {
  assert.deepEqual(classify([view([], "completed")]), { kind: FinalState.Ended });
  assert.deepEqual(classify([]), { kind: FinalState.Ended });
  assert.deepEqual(classify([view([{ started: [started("T", "userTask")], ended: [] }], "running", [{}])]), { kind: FinalState.Waiting });
});

test("a held occurrence and a parked join arrival, inside their containers, are stable leftovers", () => {
  const held = view([{ started: [started("Sub", "subProcess"), started("T", "userTask")], ended: [], ready: [occurrence("T")] }]);
  assert.deepEqual(classify([held]), { kind: FinalState.Leftover });
  // The leftover is folded over every view: the join's arrival began one input before the last view.
  const parked = [
    view([{ started: [started("Sub", "subProcess"), started("Join", "parallelGateway"), started("A", "userTask")], ended: [] }], "running", [{}]),
    view([{ started: [], ended: [{ occurrence: occurrence("A") }] }]),
  ];
  assert.deepEqual(classify(parked), { kind: FinalState.Leftover });
  // A Call encloses its called instance's held occurrence, named by `calledInstanceId`; a Multi-Instance body its element.
  const called = view([{ started: [started("C", "callActivity"), started("CT", "userTask", "element", "call:1:I:1:C:1"),
    started("B", "userTask", "multiInstanceBody"), started("B", "userTask")], ended: [],
  ready: [occurrence("CT", "element", "call:1:I:1:C:1"), occurrence("B")] }]);
  assert.deepEqual(classify([called]), { kind: FinalState.Leftover });
});

test("a task begun without its open wait, a dropped completion and an empty container are unstable", () => {
  assert.match(reason([view([{ started: [started("T", "userTask")], ended: [] }])]), /leaving I\/T#1\/element \(userTask\)/u);
  assert.match(reason([view([{ started: [started("T", "userTask")], ended: [{ occurrence: occurrence("T") }] }])]), /nothing started left/u);
  // A container beside a held occurrence it does not enclose is stranded.
  assert.match(reason([view([{ started: [started("Other", "subProcess"), started("T", "userTask")], ended: [], ready: [occurrence("T")] }])]),
    /leaving I\/Other#1\/element \(subProcess\)$/u);
  assert.match(reason([view([{ started: [started("B", "userTask", "multiInstanceBody")], ended: [] }])]), /multiInstanceBody/u);
  assert.match(reason([{ state: "running" } as unknown as HostViewJson]), /no readable final host view/u);
});

test("a wait only a firing ends names when it is due, whatever its kind; one that another input ends need not", () => {
  const wait = (elementId: string, input: string, rest: object = {}, role?: string) => ({ id: { ...occurrence(elementId), role }, ends: { by: input === "timerFire" ? "host" : "caller", input, ...rest } });
  const timer = wait("Timer", "timerFire", { dueMs: 2_000 });
  assert.deepEqual(unnamedFirings([view([], "running", [timer, wait("Job", "timerFire", { dueMs: 0 }, "job"), wait("Task", "command")])]), []);
  assert.deepEqual(unnamedFirings([view([], "running", [timer]), view([], "running", [wait("Job", "timerFire", {}, "job")]), view([], "completed")]),
    ["Job (job) names no due time"]);
});

test("a wait for a time needs the program to ask for timers, and any wait to declare that it can hold one", () => {
  const wait = (elementId: string, ends: object, role?: string) => ({ id: { ...occurrence(elementId), role }, ends: { by: "host", ...ends } });
  const job = wait("Job", { input: "timerFire", dueMs: 0 }, "job");
  const effect = (dueMs: number | null) => wait("Effect", { input: "effectResult", effect: { dueMs } });
  const undeclared = (timers: boolean, maxConcurrentWaits: number | null, ...openWaits: unknown[]) =>
    undeclaredWaits({ hostRequirements: { timers, maxConcurrentWaits }, hostViews: [view([], "running", openWaits)] });
  assert.deepEqual(undeclared(true, null, job, effect(1_000)), []);
  assert.deepEqual(undeclared(false, null, effect(null)), []);
  assert.deepEqual(undeclared(false, null, job, effect(1_000)),
    ["Job (job)", "Effect (element)"].map((name) => `${name} waits for a time, and the program asks for no timers`));
  assert.deepEqual(undeclared(false, 0, effect(null)), ["Effect (element) is open, and the program declares no wait"]);
});

test("a population state that runs with no open wait is unstable", () => {
  assert.deepEqual(unstablePopulationStates([{ instanceId: "P", status: "completed", openWaits: [] }, { instanceId: "Q", status: "running", openWaits: [{}] }]), []);
  assert.deepEqual(unstablePopulationStates([{ instanceId: "R", status: "running", openWaits: [] }, { instanceId: "S", state: "running" }]),
    ["R: running with no open wait", "S: undefined with no readable open wait"]);
});
