/** What the page of the timers makes of a reading by itself: the outcome of the last change, and rows that stay where they are. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PublicTimerStart } from "@bpmn-lean/platform-contracts";

import { changeNotice, inShownOrder, noticeOfReading } from "../src/timer-start-notices.ts";

const at = "2026-12-29T02:00:00.000Z";
const held: PublicTimerStart = {
  processId: "Nightly", version: 4, startEventId: "S", schedule: null, state: "held", revision: 8, pending: true, engineLacks: null, readAt: at,
  setBy: { by: "operator", actorId: "olga", fromVersion: null, at }, nextDueAt: at, startingDueAt: null, lastStart: null, lastStartByHand: null, notMade: [],
};
const change = { timer: held, alsoHeld: [] };

test("a hold is a success only once the engine has confirmed it", () => {
  assert.equal(changeNotice(change).tone, "status");
  assert.deepEqual(noticeOfReading(change, { timerStarts: [held], more: false }), changeNotice(change));
  const confirmed = noticeOfReading(change, { timerStarts: [{ ...held, pending: false }], more: true });
  assert.equal(confirmed.tone, "success");
  assert.match(confirmed.message, /Automatic starts are paused/u);
});

test("a change that somebody made since, or a timer that is gone, is no success of this one", () => {
  for (const timers of [[{ ...held, pending: false, revision: 9 }], []]) {
    const { tone, message } = noticeOfReading(change, { timerStarts: timers, more: false });
    assert.equal(tone, "status");
    assert.match(message, /changed again since/u);
  }
});

test("a timer beyond the cut of the list is not told as changed again", () => {
  const { tone, message } = noticeOfReading(change, { timerStarts: [{ ...held, version: 5 }], more: true });
  assert.equal(tone, "status");
  assert.match(message, /^The list does not show every timer, and not that of .*, so what became of the change is not known here\.$/u);
});

test("a reading leaves the rows where they are until others come or go", () => {
  const [one, two, three] = [1, 2, 3].map((version) => ({ ...held, version }));
  const read = { ...two!, pending: false };
  assert.deepEqual(inShownOrder([two!, one!], [one!, read]), [read, one]);
  assert.deepEqual(inShownOrder([two!, one!], [one!, three!]), [one, three]);
  assert.deepEqual(inShownOrder([two!, one!], [one!]), [one]);
  assert.deepEqual(inShownOrder([], [one!]), [one]);
});
