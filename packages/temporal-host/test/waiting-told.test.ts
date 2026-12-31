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
  { out = [], owes = false, back = new Map() }: { readonly out?: readonly string[]; readonly owes?: boolean; readonly back?: ReadonlyMap<string, number> } = {}): Partial<HostSnapshot> {
  const timers = waitingTimers();
  for (const [elementId, deadlineMs, waitsFor] of waiting) {
    timers.waits({ kind: ArrivalKind.Timer, key: keyOfTimer(elementId, deadlineMs), timer: occurrence(elementId), deadlineMs }, { room: false, settlement: false, behind: [], ...waitsFor });
  }
  return toldWaiting({ view: view(...openWaits), holds: noHolds, owes, timers, isOut: (key) => out.map(keyOfService).includes(key), back }).told;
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
