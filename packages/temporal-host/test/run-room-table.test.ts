/** What a Run of a process chain answers to each way in, below each mark, at it and past it (`run-room.ts`). */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { RoomUse } from "../src/run-room.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { Room, WayIn, runRoom } = await load("run-room") as typeof import("../src/run-room.ts");
const { chainCapacity, chainRolloverDue } = await load("capacity") as typeof import("../src/capacity.ts");
const { DeliveryRefusal, deliveryRefusal } = await load("protocol") as typeof import("../src/protocol.ts");

const quiet: RoomUse = { historyEvents: 0, historyBytes: 0, continueAsNewSuggested: false, updates: 0, retainedPublicationBytes: 0, stepWeightBytes: 0, taken: 1, inFlight: 0 };
const uses = {
  "one below every mark": { updates: 1_499, historyEvents: 15_999, historyBytes: 16 * 1_048_576 - 1, inFlight: 7 },
  "eight Updates of callers under way": { inFlight: 8 },
  "1,500 Updates": { updates: 1_500 },
  "1,500 Updates, eight of callers under way": { updates: 1_500, inFlight: 8 },
  "1,899 Updates": { updates: 1_899 },
  "1,900 Updates": { updates: 1_900 },
  "16,000 Events": { historyEvents: 16_000 },
  "16 MiB of history": { historyBytes: 16 * 1_048_576 },
  "16,000 Events before it took anything": { historyEvents: 16_000, taken: 0 },
  "1,900 Updates and 16,000 Events": { updates: 1_900, historyEvents: 16_000 },
  "a byte below 32 MiB of history": { historyBytes: 32 * 1_048_576 - 1 },
  "32 MiB of history": { historyBytes: 32 * 1_048_576 },
  "32 MiB of history before it took anything": { historyBytes: 32 * 1_048_576, taken: 0 },
  "17 MiB of weight": { historyEvents: 4_096, stepWeightBytes: 15 * 1_048_576 },
  "a byte below 21 MiB of weight": { stepWeightBytes: 21 * 1_048_576 - 1 },
  "21 MiB of weight": { stepWeightBytes: 21 * 1_048_576 },
  "21 MiB of weight before it took anything": { stepWeightBytes: 21 * 1_048_576, taken: 0 },
} as const satisfies Readonly<Record<string, Partial<RoomUse>>>;
type Use = keyof typeof uses;

const take = "take";
/** Of each way in what is not simply taken, as the answer and the mark that it names. */
const table: Readonly<Record<keyof typeof runRoom, Partial<Readonly<Record<Use, string>>>>> = {
  callersInput: {
    "eight Updates of callers under way": "refuseForNow updatesInFlight",
    "1,500 Updates": "takeIfItFrees updates",
    "1,500 Updates, eight of callers under way": "refuseForNow updatesInFlight",
    "1,899 Updates": "takeIfItFrees updates",
    "1,900 Updates": "takeIfItFrees updates",
    "16,000 Events": "takeIfItFrees history",
    "16 MiB of history": "takeIfItFrees history",
    "1,900 Updates and 16,000 Events": "takeIfItFrees updates",
    "a byte below 32 MiB of history": "takeIfItFrees history",
    "32 MiB of history": "takeIfItFrees history",
    "17 MiB of weight": "takeIfItFrees history",
    "a byte below 21 MiB of weight": "takeIfItFrees history",
    "21 MiB of weight": "takeIfItFrees history",
  },
  repeated: {
    "eight Updates of callers under way": "refuseForNow updatesInFlight",
    "1,500 Updates": "refuseForNow updates",
    "1,500 Updates, eight of callers under way": "refuseForNow updates",
    "1,899 Updates": "refuseForNow updates",
    "1,900 Updates": "refuseForNow updates",
    "1,900 Updates and 16,000 Events": "refuseForNow updates",
  },
  settle: {
    "eight Updates of callers under way": "refuseForNow updatesInFlight",
    "1,500 Updates": "refuseForNow updates",
    "1,500 Updates, eight of callers under way": "refuseForNow updates",
    "1,899 Updates": "refuseForNow updates",
    "1,900 Updates": "refuseForNow updates",
    "1,900 Updates and 16,000 Events": "refuseForNow updates",
  },
  holdRelease: {
    "eight Updates of callers under way": "refuseForNow updatesInFlight",
    "1,500 Updates": "refuseForNow updates",
    "1,500 Updates, eight of callers under way": "refuseForNow updates",
    "1,899 Updates": "refuseForNow updates",
    "1,900 Updates": "refuseForNow updates",
    "16,000 Events": "refuseForNow history",
    "16 MiB of history": "refuseForNow history",
    "1,900 Updates and 16,000 Events": "refuseForNow updates",
    "a byte below 32 MiB of history": "refuseForNow history",
    "32 MiB of history": "refuseForNow history",
    "17 MiB of weight": "refuseForNow history",
    "a byte below 21 MiB of weight": "refuseForNow history",
    "21 MiB of weight": "refuseForNow history",
  },
  delivery: { "1,900 Updates": "takeIfItFrees updates", "1,900 Updates and 16,000 Events": "takeIfItFrees updates", "32 MiB of history": "takeIfItFrees history", "21 MiB of weight": "takeIfItFrees history" },
  startQuestion: {},
  refusedRegistration: {},
  wake: { "1,900 Updates": "refuseForGood updates", "1,900 Updates and 16,000 Events": "refuseForGood updates" },
  earlyTimer: { "32 MiB of history": "takeIfItFrees history", "21 MiB of weight": "takeIfItFrees history" },
  lateTimer: {
    "16 MiB of history": "takeIfItFrees history",
    "a byte below 32 MiB of history": "takeIfItFrees history",
    "32 MiB of history": "takeIfItFrees history",
    "17 MiB of weight": "takeIfItFrees history",
    "a byte below 21 MiB of weight": "takeIfItFrees history",
    "21 MiB of weight": "takeIfItFrees history",
  },
  ownOffer: {
    "16,000 Events": "wait history",
    "16 MiB of history": "wait history",
    "16,000 Events before it took anything": "wait history",
    "1,900 Updates and 16,000 Events": "wait history",
    "a byte below 32 MiB of history": "wait history",
    "32 MiB of history": "wait history",
    "32 MiB of history before it took anything": "wait history",
    "17 MiB of weight": "wait history",
    "a byte below 21 MiB of weight": "wait history",
    "21 MiB of weight": "wait history",
    "21 MiB of weight before it took anything": "wait history",
  },
};

for (const way of Object.values(WayIn)) {
  test(`what a Run answers to ${way} at each mark`, () => {
    for (const [name, use] of Object.entries(uses) as (readonly [Use, Partial<RoomUse>])[]) {
      const answer = runRoom[way]({ ...quiet, ...use });
      assert.equal(answer.room === Room.Take ? answer.room : `${answer.room} ${answer.mark}`, table[way][name] ?? take, name);
    }
  });
}

test("the table names every way in and every answer", () => {
  assert.deepEqual(Object.keys(table).sort(), Object.values(WayIn).sort());
  const answers = Object.values(table).flatMap((line) => Object.values(line)).map((answer) => answer.split(" ")[0]);
  assert.deepEqual([...new Set([take, ...answers])].sort(), Object.values(Room).sort());
});

test("a Run that refuses a caller for its Updates or its history is due to go on in the next one", () => {
  for (const use of Object.values(uses)) {
    const used = { ...quiet, ...use };
    if (runRoom[WayIn.CallersInput]({ ...used, inFlight: 0 }).room === Room.TakeIfItFrees) {
      assert.equal(chainRolloverDue(used.taken, used, Number.MAX_SAFE_INTEGER), true, JSON.stringify(use));
    }
  }
});

test("a mark is read at each call", (context) => {
  const marks = chainCapacity as { populationUpdatesPerRun: number };
  const { populationUpdatesPerRun } = marks;
  context.after(() => { marks.populationUpdatesPerRun = populationUpdatesPerRun; });
  marks.populationUpdatesPerRun = 3;
  assert.equal(runRoom[WayIn.Delivery]({ ...quiet, updates: 3 }).room, Room.TakeIfItFrees);
});

test("a refusal of a delivery means what its code says, and any code that no chain of this version refuses one with is unknown", () => {
  assert.deepEqual(["earlier-emit-owed", "run-goes-on", "host.capacity.updates", "host.capacity.history"].map(deliveryRefusal),
    [DeliveryRefusal.OwesEarlier, DeliveryRefusal.GoesOn, DeliveryRefusal.Full, DeliveryRefusal.Full]);
  for (const code of ["host.capacity.ofALaterRelease", "a code of a later release", "toString", ""]) {
    assert.equal(deliveryRefusal(code), DeliveryRefusal.Unknown, code);
  }
});
