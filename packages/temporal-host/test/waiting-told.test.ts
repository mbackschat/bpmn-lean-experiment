/** What a Run tells of its steps that are due and wait (`waiting-told.ts`), told from views written by hand. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { HostSnapshot } from "../src/host-contract.ts";
import type { HostView, WaitView } from "../src/port.ts";
import { byEffect, effectOf, effectOpen, occurrence } from "./fixtures/host-views.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { heldBack, toldWaiting } = await load("waiting-told") as typeof import("../src/waiting-told.ts");
const { waitingTimers } = await load("waiting-timers") as typeof import("../src/waiting-timers.ts");
const { ArrivalKind, effectKey, timerKey } = await load("host-machine") as typeof import("../src/host-machine.ts");

const noHolds = { issued: 0, open: [] };
const timer = (elementId: string, dueMs: number): WaitView => ({ id: occurrence(elementId), ends: { by: "host", input: "timerFire", dueMs, failures: 0, retries: null } });
const service = (elementId: string, dueMs: number | null = null): WaitView => ({ id: occurrence(elementId), ends: byEffect({ ...effectOf(effectOpen.openWaits[0])!, dueMs }) });
const view = (...openWaits: readonly WaitView[]): HostView => ({ status: "running", openWaits, journal: [] });
const keyOfTimer = (elementId: string, dueMs: number): string => timerKey(occurrence(elementId), dueMs);
const keyOfService = (elementId: string): string => effectKey(occurrence(elementId), 0, null);

type WaitsFor = Partial<Parameters<ReturnType<typeof waitingTimers>["waits"]>[1]>;
/** What is told of `openWaits`, among which the Timers of `waiting` wait and the calls of `out` are out. */
function told(openWaits: readonly WaitView[], waiting: readonly (readonly [elementId: string, dueMs: number, waitsFor: WaitsFor])[],
  { out = [], owes = false, back = new Map(), rests = {} }: { readonly rests?: Readonly<Record<string, string>>; readonly out?: readonly string[]; readonly owes?: boolean; readonly back?: ReadonlyMap<string, number> } = {}): Partial<HostSnapshot> {
  const timers = waitingTimers();
  for (const [elementId, deadlineMs, waitsFor] of waiting) {
    timers.waits({ kind: ArrivalKind.Timer, key: keyOfTimer(elementId, deadlineMs), timer: occurrence(elementId), deadlineMs }, { room: false, settlement: false, behind: [], takenBy: null, ...waitsFor });
  }
  return toldWaiting({ view: view(...openWaits), holds: noHolds, owes, timers, restsBehind: (key) => rests[key] ?? null, isOut: (key) => out.map(keyOfService).includes(key), back }).told;
}

test("each step is told with its date and the first cause that holds, the one due first first", () => {
  const waits = [timer("Full", 30), timer("Behind", 20), timer("Reminder", 10), service("S")];
  const { waitingSteps } = told(waits, [["Full", 30, { room: true, settlement: true, behind: [keyOfTimer("Reminder", 10)] }],
    ["Behind", 20, { settlement: true, behind: [keyOfTimer("Reminder", 10)] }], ["Reminder", 10, { settlement: true }]], { out: ["S"], owes: true });
  assert.deepEqual(waitingSteps, { steps: [
    { occurrence: occurrence("Reminder"), dueMs: 10, cause: "earlierSignals" },
    { occurrence: occurrence("Behind"), dueMs: 20, cause: "earlierDates", follows: occurrence("Reminder") },
    { occurrence: occurrence("Full"), dueMs: 30, cause: "calls" },
  ], moreSteps: 0, awaitedCalls: [occurrence("S")], moreAwaitedCalls: 0 });
});

test("a step is told no more once nothing it waited for is left, nor while no call is out that a full Run waits for", () => {
  assert.deepEqual(told([timer("Behind", 20), timer("Reminder", 11)], [["Behind", 20, { behind: [keyOfTimer("Reminder", 10)] }], ["Reminder", 11, { settlement: true }]]), {});
  assert.deepEqual(told([timer("Full", 30), service("Next")], [["Full", 30, { room: true }]], { back: new Map([[keyOfService("Next"), 5]]) }), {});
});

test("a step that an earlier one would take away is told with it, whatever the earlier one waits for, and no more once that one is over", () => {
  const steps = told([timer("HandOver", 10), timer("Cancel", 20), service("S")], [["HandOver", 10, { room: true }], ["Cancel", 20, { takenBy: keyOfTimer("HandOver", 10) }]], { out: ["S"] }).waitingSteps?.steps;
  assert.deepEqual(steps, [{ occurrence: occurrence("HandOver"), dueMs: 10, cause: "calls" }, { occurrence: occurrence("Cancel"), dueMs: 20, cause: "earlierDates", follows: occurrence("HandOver") }]);
  assert.deepEqual(told([timer("Cancel", 20)], [["Cancel", 20, { takenBy: keyOfTimer("HandOver", 10) }]]), {});
});

test("a date that waits for a place is told with the step that is to end, whatever else it waited for, and no more once that is over", () => {
  const rests = { [keyOfTimer("Reminder", 10)]: keyOfTimer("Wait", 30) };
  assert.deepEqual(told([timer("Reminder", 10), timer("Wait", 30)], [["Reminder", 10, { settlement: true }]], { rests }).waitingSteps?.steps,
    [{ occurrence: occurrence("Reminder"), dueMs: 10, cause: "freePlace", follows: occurrence("Wait"), followsDueMs: 30 }]);
  assert.deepEqual(told([timer("Reminder", 10)], [], { rests }), {});
});

/** What `Last` finds before it, where the firing of each step leaves the steps that `leaves` names, `null` where its step fails, and which were judged for it. */
function takerOfLast(leaves: Readonly<Record<string, readonly string[] | null>>, { held = [], known = [] }: { readonly held?: readonly string[]; readonly known?: readonly string[] } = {}) {
  const timers = waitingTimers();
  const steps = [...Object.keys(leaves), "Last"].map((elementId, index) => timer(elementId, index + 1));
  const without = (names: readonly string[]): HostView => view(...steps.filter(({ id }) => names.includes(id.elementId)));
  const key = (elementId: string): string => keyOfTimer(elementId, steps.findIndex(({ id }) => id.elementId === elementId) + 1);
  // Judged while `Last` was not open yet.
  for (const elementId of known) timers.looked(key(elementId), view(...steps.slice(0, -1)), without(leaves[elementId] ?? []));
  const judged: string[] = [];
  const holds = { issued: held.length, open: held.map((elementId) => ({ work: { key: key(elementId) } })) } as unknown as Parameters<typeof timers.takerOf>[1];
  const find = () => timers.takerOf(view(...steps), holds, key("Last"), ({ timer: { elementId } }) => {
    judged.push(elementId);
    const left = leaves[elementId]!;
    return left === null ? null : without(left);
  });
  const taker = find();
  assert.equal(find(), taker);
  return { taker: Object.keys(leaves).find((elementId) => key(elementId) === taker) ?? null, judged };
}

test("a Timer finds the earlier one that takes it away, each judged once, but for a held one, one whose step fails and one that is taken away itself", () => {
  assert.deepEqual(takerOfLast({ Reminder: ["Taker", "Last"], Taker: ["Reminder"] }), { taker: "Taker", judged: ["Reminder", "Taker"] });
  assert.deepEqual(takerOfLast({ Taker: [] }, { held: ["Taker"] }), { taker: null, judged: [] });
  assert.deepEqual(takerOfLast({ Fails: null }), { taker: null, judged: ["Fails"] });
  assert.deepEqual(takerOfLast({ First: ["Last"], Taken: [] }), { taker: null, judged: ["First"] });
});

test("an earlier Timer is judged again for one that was opened since", () => {
  assert.deepEqual(takerOfLast({ Taker: [] }, { known: ["Taker"] }), { taker: "Taker", judged: ["Taker"] });
});

test("a Timer that an earlier one would take away holds nobody up, and is ready once that one is over or held", () => {
  const timers = waitingTimers();
  const [first, taken, last] = [timer("First", 1), timer("Taken", 2), timer("Last", 3)];
  const arrival = { kind: ArrivalKind.Timer, key: keyOfTimer("Taken", 2), timer: occurrence("Taken"), deadlineMs: 2 } as const;
  timers.waits(arrival, { room: false, settlement: false, behind: [], takenBy: keyOfTimer("First", 1) });
  assert.equal(timers.ready(view(first, taken, last), noHolds, false), null);
  assert.deepEqual(timers.before(view(first, taken, last), noHolds, keyOfTimer("Last", 3)), [keyOfTimer("First", 1)]);
  assert.equal(timers.ready(view(taken, last), noHolds, false), arrival);
  const held = { issued: 1, open: [{ work: { key: keyOfTimer("First", 1) } }] } as unknown as typeof noHolds;
  assert.equal(timers.ready(view(first, taken, last), held, false), arrival);
});

test("a reading is asked for again only while Signals are owed and a Timer is open, a minute after the first date", () => {
  assert.equal(told([timer("Later", 90_000), timer("Sooner", 40_000)], [], { owes: true }).lookAgainAtMs, 100_000);
  assert.deepEqual(told([timer("Later", 90_000)], []), {});
  assert.deepEqual(told([service("S")], [], { owes: true, out: ["S"] }), {});
});

test("sixty-four steps and calls are named at most, and the others counted", () => {
  const numbers = Array.from({ length: 70 }, (_, index) => index);
  const { waitingSteps } = told([...numbers.map((n) => timer(`T${String(n)}`, 1_000 - n)), ...numbers.map((n) => service(`S${String(n)}`))],
    numbers.map((n) => [`T${String(n)}`, 1_000 - n, { room: true }] as const), { out: numbers.map((n) => `S${String(n)}`) });
  assert.deepEqual([waitingSteps?.steps.length, waitingSteps?.moreSteps, waitingSteps?.awaitedCalls.length, waitingSteps?.moreAwaitedCalls], [64, 6, 64, 6]);
  assert.equal(waitingSteps?.steps[0].dueMs, 931);
});

test("a service step that a Run leaves to the next one is due since the Run first left it, and the repeat of a failed one at its own date", () => {
  const now = view(service("Next"), service("Goes"), service("Failed", 900), timer("Tick", 1));
  const first = heldBack(new Map(), now, (key) => key === keyOfService("Goes"), 100);
  assert.deepEqual([...first], [[keyOfService("Next"), 100], [keyOfService("Failed"), 900]]);
  assert.deepEqual([...heldBack(first, now, (key) => key === keyOfService("Goes"), 200)], [...first]);
});
