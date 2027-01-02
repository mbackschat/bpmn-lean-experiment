/**
 * What the host decides of held steps (`held-steps.ts`), over kernel host views: which holds a commit leaves, how the next
 * Run is handed them, the room an admission keeps for them, and when a Run may end while a released step is under way.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Holds } from "../src/held-steps.ts";
import type { CarriedHolds } from "../src/host-contract.ts";
import type { HostView } from "../src/port.ts";
import { byEffect, deadlineWon, effectFailedRunDue, effectOf, effectUnderDeadline, incidentOpen } from "./fixtures/host-views.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const held = await load("held-steps") as typeof import("../src/held-steps.ts");
const { HoldReason, HoldReceived } = await load("host-contract") as typeof import("../src/host-contract.ts");
const { hostWork, mayRoll } = await load("host-machine") as typeof import("../src/host-machine.ts");
const { InputOrigin, judgeCommitted, noCarry } = await load("chain-candidate") as typeof import("../src/chain-candidate.ts");
const { initialCursor, openLog } = await load("publication") as typeof import("../src/publication.ts");
const { canonicalBytes, chainCapacity } = await load("capacity") as typeof import("../src/capacity.ts");

const cause = { reason: HoldReason.AnswerUnreadable, received: HoldReceived.Answer };
/** `view` with each of its work held at 5, in the order of its waits. */
const heldIn = (view: HostView, from: Holds = held.noHolds): Holds => view.openWaits.reduce((holds, wait) => {
  const work = hostWork(wait);
  return work === null ? holds : held.withHold(holds, wait, work, cause, 5);
}, from);

test("the next Run is handed each hold by the place of its work, and reads the same holds from the same state", () => {
  const holds = heldIn(effectUnderDeadline, { issued: 7, open: [] });
  assert.deepEqual(held.heldSteps(holds, effectUnderDeadline, () => false).map(({ number, atMs, occurrence }) => [number, atMs, occurrence.elementId]), [[8, 5, "Task_Probe"], [9, 5, "Deadline"]]);
  const carried = held.carriedHolds(holds, new Map(), effectUnderDeadline);
  assert.deepEqual([carried.issued, carried.open], [9, [[0, 8, 5, "answerUnreadable", "answer"], [1, 9, 5, "answerUnreadable", "answer"]]]);
  assert.deepEqual(held.openedHolds(JSON.parse(JSON.stringify(carried)) as CarriedHolds, effectUnderDeadline), holds);
  assert.throws(() => held.openedHolds(carried, effectFailedRunDue), /handed over with another state/u);
});

test("the next Run is handed the line, each effect by the place of its work, with what is known of one that gave a slot back", () => {
  const { key } = hostWork(effectUnderDeadline.openWaits[0]!)!;
  for (const [back, row] of [[null, [0, 9, null, null]], [{ sinceMs: 4, handlerErrors: null }, [0, 9, 4, null]], [{ sinceMs: 4, handlerErrors: 0 }, [0, 9, 4, 0]]] as const) {
    const line = new Map([[key, { atMs: 9, back }]]);
    const carried = held.carriedHolds(held.noHolds, line, effectUnderDeadline);
    assert.deepEqual([carried.open, carried.line], [[], [row]]);
    assert.deepEqual(held.openedLine(JSON.parse(JSON.stringify(carried)) as CarriedHolds, effectUnderDeadline), line);
  }
});

test("a hold ends when no wait asks for its attempt any more, and only a caller's input that leaves its step open with another is refused", () => {
  const holds = heldIn(effectFailedRunDue);
  const [open] = effectFailedRunDue.openWaits;
  const moved: HostView = { ...effectFailedRunDue, openWaits: [{ ...open!, ends: byEffect({ ...effectOf(open)!, dueMs: 90_000 }) }] };
  const cases: readonly (readonly [HostView, number, boolean])[] = [[effectFailedRunDue, 1, false], [moved, 0, true], [incidentOpen, 0, true], [deadlineWon, 0, false]];
  for (const [view, left, refused] of cases) {
    assert.deepEqual([held.stillHeld(holds, view).open.length, held.changesHeld(holds, view)], [left, refused], view.openWaits[0]!.id.elementId);
  }
});

test("the widest hold takes 72 bytes, an effect in the line takes less, and the frame around all of them 74 of the next Run's argument", () => {
  const works = chainCapacity.pendingActivities + chainCapacity.pendingTimers;
  const row = [chainCapacity.stateBytes, Number.MAX_SAFE_INTEGER, 8_640_000_000_000_000, HoldReason.AnswerUnreadable, HoldReceived.Unknown] as const;
  const member = (open: CarriedHolds["open"], line: CarriedHolds["line"] = []) => canonicalBytes({ holds: { issued: Number.MAX_SAFE_INTEGER, keys: "ffffffff", open, line } }) - 1;
  assert.deepEqual([works, member([]), member([row, row]) - member([row])], [96, 74, 72]);
  const back = [row[0], row[2], row[2], Number.MAX_SAFE_INTEGER] as const;
  assert.ok(member([], [back, back]) - member([], [back]) < 72);
  // The reserve follows from the names, so a longer one would take room from every admission: give a new reason a short name.
  assert.deepEqual(Object.values(HoldReason).filter((reason) => reason.length > HoldReason.AnswerUnreadable.length), []);
  const name = canonicalBytes("holds") + 2;
  assert.deepEqual([name + held.holdReserveBytes(0), held.holdReserveBytes(1) - held.holdReserveBytes(0)], [74, 72]);
  for (const reason of Object.values(HoldReason)) {
    for (const received of Object.values(HoldReceived)) {
      assert.ok(name + held.holdReserveBytes(works) >= member(Array.from({ length: works }, () => [...row.slice(0, 3), reason, received] as unknown as typeof row)));
    }
  }
});

test("an admission keeps 72 bytes for each step the host itself ends, none for another wait, and none where the caller does the work", () => {
  type Frame = Parameters<typeof judgeCommitted<null, null, null>>[0];
  /** The largest program beside which a state whose view is `view` is admitted. */
  const room = (view: HostView, scheduling: string): number => {
    const admits = (programBytes: number): boolean => judgeCommitted({ port: { encodeState: () => null, scriptOf: () => null },
      populationPort: { instanceIdOf: () => "I" }, program: null, programBytes, config: { scheduling, historyEventBudget: null }, population: null } as unknown as Frame,
    openLog(initialCursor), noCarry, { kind: InputOrigin.Chain }, "c", null, view).committed;
    let [low, high] = [0, chainCapacity.continuationBytes as number];
    while (high - low > 1) {
      const middle = Math.floor((low + high) / 2);
      if (admits(middle)) low = middle;
      else high = middle;
    }
    return low;
  };
  const quiet = { status: "running", journal: [] } as const;
  const [effect, timer] = effectUnderDeadline.openWaits;
  const caller = incidentOpen.openWaits[0]!;
  const views: readonly HostView[] = [[], [caller], [effect!], [effect!, timer!, caller]].map((openWaits) => ({ ...quiet, openWaits }));
  const kept = (scheduling: string) => views.map((view) => room(views[0]!, scheduling) - room(view, scheduling));
  assert.deepEqual(kept("durable"), [0, 0, 72, 144]);
  assert.deepEqual(kept("external"), [0, 0, 0, 0]);
});

test("a Run ends only with no Activity under way, no arrival waiting and an instance that goes on", () => {
  const quiet = { activities: 0, arrivals: 0, over: false };
  assert.deepEqual([quiet, { ...quiet, activities: 1 }, { ...quiet, arrivals: 1 }, { ...quiet, over: true }].map(mayRoll), [true, false, false, false]);
});
