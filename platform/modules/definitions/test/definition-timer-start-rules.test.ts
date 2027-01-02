import assert from "node:assert/strict";
import test from "node:test";

import { TimerStartSetter, TimerStartState, TimerStartWish } from "@bpmn-lean/platform-contracts";
import type { StoredTimerStart } from "@bpmn-lean/platform-definitions";
import type { DefinitionTimer, DefinitionTimerAnswer, DefinitionTimerOrder } from "@bpmn-lean/platform-engine-gateway";
import { LeaseMutationResult, RecoveryHandlerOutcomeKind, RecoveryLoop } from "@bpmn-lean/platform-recovery-runtime";

const { answered, changedTimers, hasEnded, neededBy, nextOrder, toPublicTimerStart, wishWithoutRecord } = await import(new URL("../dist/definition-timer-start-rules.js", import.meta.url).href) as
  typeof import("../src/definition-timer-start-rules.ts");

test("without a record, the engine's timer tells what the next version takes over, unless an order ended it", () => {
  const { Active, Held, Finished, Replaced, Stopped } = TimerStartState;
  for (const [state, revision, wish] of [
    [Active, 3, "active"], [Held, 1, "held"], [Finished, 1, "active"], [Stopped, 3, "active"], [Replaced, 1, "active"], [Replaced, 2, null],
  ] as const) assert.equal(wishWithoutRecord(timerOf({ state, revision })), wish, `${state} at ${revision}`);
});

type EngineSide = Readonly<{ state: TimerStartState; revision: number }> | null;

const reference = { processId: "P", version: 1 };
const timerOf = ({ state, revision }: NonNullable<EngineSide>): DefinitionTimer =>
  ({ state, revision, nextDueAt: null, startingDueAt: null, lastStart: null, notMade: [], stoppedBy: null });
const isLive = (state: TimerStartState): boolean => state === TimerStartState.Active || state === TimerStartState.Held;

/** What `changeEngineTimer` promises of one timer, without its dates. */
function ordered(engine: EngineSide, { state, revision }: DefinitionTimerOrder): Readonly<{ engine: EngineSide; answer: DefinitionTimerAnswer }> {
  if (engine === null) {
    if (revision !== 0 || state === TimerStartState.Replaced) return { engine, answer: { kind: "missing" } };
    const begun = { state, revision: 1 };
    return { engine: begun, answer: { kind: "known", timer: timerOf(begun) } };
  }
  if (engine.revision === revision + 1 && engine.state === state) return { engine, answer: { kind: "known", timer: timerOf(engine) } };
  if (engine.revision !== revision || !isLive(engine.state)) return { engine, answer: { kind: "conflict", timer: timerOf(engine) } };
  const next = { state, revision: revision + 1 };
  return { engine: next, answer: { kind: "known", timer: timerOf(next) } };
}

const states = Object.values(TimerStartState);
const sides: readonly EngineSide[] = [null, ...states.flatMap((state) => [1, 2, 3].map((revision) => ({ state, revision })))];
const truths = [false, true];

function* rows(): Generator<StoredTimerStart> {
  for (const wanted of Object.values(TimerStartWish)) for (const known of sides) for (const confirmed of truths) for (const beginsHeld of truths) {
    for (const [setBy, readAtEpochMs] of [[TimerStartSetter.Default, 1], [TimerStartSetter.Operator, 1], [TimerStartSetter.Recovered, null], [TimerStartSetter.Recovered, 1]] as const) {
      // What the rules themselves never write.
      if (known === null && confirmed || known !== null && (readAtEpochMs === null || confirmed && isLive(known.state) && known.state !== wanted)) continue;
      if (wanted === TimerStartWish.Held && !beginsHeld) continue;
      yield {
        reference, startEventId: "S", schedule: null, wanted, revision: 1, setBy, actorId: null, fromVersion: null, setAtEpochMs: 0,
        confirmed, beginsHeld, engine: known === null ? null : timerOf(known), readAtEpochMs, engineLacks: null, marks: [], startByHand: null, writes: 1,
      };
    }
  }
}

/** One pass of the service over one timer: the orders it made and where both sides stand then. */
function pass(row: StoredTimerStart, engineBefore: EngineSide, isSuperseded: boolean) {
  let timer = row;
  let engine = engineBefore;
  const orders: string[] = [];
  do {
    const next = nextOrder(timer, isSuperseded);
    if (next === null || next === "read") {
      timer = answered(timer, null, engine === null ? { kind: "missing" } : { kind: "known", timer: timerOf(engine) }, 2, isSuperseded);
      orders.push("read");
    } else {
      const { engine: after, answer } = ordered(engine, next);
      timer = answered(timer, next, answer, 2, isSuperseded);
      engine = after;
      orders.push(`${next.state}@${next.revision}`);
    }
  } while (nextOrder(timer, isSuperseded) !== null && orders.length < 10);
  return { timer, engine, orders };
}

test("wherever the records and the engine stand, a few orders bring both to one confirmed state", () => {
  let most = 0;
  for (const row of rows()) {
    for (const engineBefore of sides) for (const isSuperseded of truths) {
      // A timer that ended and that Temporal forgot is not begun anew.
      if (hasEnded(row) && engineBefore === null) continue;
      const { timer, engine, orders } = pass(row, engineBefore, isSuperseded);
      const named = () => JSON.stringify({ row, engineBefore, isSuperseded, orders, timer, engine });
      most = Math.max(most, orders.length);
      assert.ok(timer.confirmed, named());
      if (isSuperseded) assert.ok(engine === null || !isLive(engine.state), named());
      else assert.equal(engine?.state, hasEnded(timer) ? timer.engine?.state : timer.wanted, named());
    }
  }
  assert.ok(most <= 4, `the service makes at most four orders in one pass, and ${most} were needed`);
});

test("a hold that the engine was not told is never given up, and a timer the engine holds wakes only by a wish made after", () => {
  for (const row of rows()) {
    if (hasEnded(row)) continue;
    for (const engineBefore of sides) {
      if (engineBefore !== null && !isLive(engineBefore.state)) continue;
      const { timer, orders } = pass(row, engineBefore, false);
      const named = () => JSON.stringify({ row, engineBefore, orders, timer });
      const isUntoldHold = row.wanted === TimerStartWish.Held && !row.confirmed && !(row.setBy === TimerStartSetter.Recovered && row.engine === null);
      if (isUntoldHold) assert.equal(timer.wanted, TimerStartWish.Held, named());
      // Begun held on 0, the engine's first revision is this row's own order, whose answer was lost.
      const isOwnBeginning = row.engine === null && row.beginsHeld && engineBefore?.revision === 1;
      if (engineBefore?.state === TimerStartState.Held && engineBefore.revision > (row.engine?.revision ?? 0) && !isOwnBeginning) assert.equal(timer.wanted, TimerStartWish.Held, named());
      if (engineBefore === null && row.beginsHeld) assert.ok(!orders.some((order) => order === "active@0"), named());
    }
  }
});

test("a version that the engine does not have needs no end of its timer; that of the running one is unconfirmed from then on, with its last reading", () => {
  const rejected = { kind: "rejected", code: "unknown" } as const;
  for (const row of rows()) {
    assert.equal(answered(row, null, rejected, 2, true).engine?.state, TimerStartState.Replaced);
    const { confirmed, engineLacks, engine, readAtEpochMs, wanted } = answered({ ...row, confirmed: true }, null, rejected, 2, false);
    assert.deepEqual([confirmed, engineLacks, engine, readAtEpochMs, wanted], [false, "version", row.engine, row.readAtEpochMs, row.wanted]);
  }
});

test("a hold also holds the later versions, unless the timer was wanted held already", () => {
  const { Active, Held } = TimerStartWish;
  for (const row of rows()) {
    if (hasEnded(row)) continue;
    const later: StoredTimerStart = { ...row, reference: { processId: "P", version: 2 }, wanted: Active, setBy: TimerStartSetter.Deployment, confirmed: false, engine: null, readAtEpochMs: null };
    const { outcome } = changedTimers({ running: 1, replaced: null, newest: 2, timers: [row, later] }, { reference, state: Held, revision: 1, actorId: "olga", atEpochMs: 3 });
    // Nobody decided on this hold: it stands until the engine tells the state from before a loss.
    const isStandIn = row.setBy === TimerStartSetter.Recovered && row.readAtEpochMs === null;
    assert.deepEqual(outcome, { kind: "changed", alsoHeld: row.wanted === Held && !isStandIn ? [] : [2] }, JSON.stringify(row));
  }
});

test("a timer that ended and that the engine forgot stays as it ended", () => {
  for (const row of rows()) if (hasEnded(row)) assert.deepEqual(answered(row, null, { kind: "missing" }, 2, false).engine, row.engine);
});

test("a date that the engine refused is told with the platform's reason where its code has one", () => {
  const at = "2026-12-29T02:00:00.000Z";
  const counted = { count: 1, atLeast: false, firstDueAt: at, lastDueAt: at };
  const entries = [
    { reason: "refused", refusal: "host.capacity.pendingTimers", ...counted }, { reason: "refused", refusal: "definition-not-deployed", ...counted }, { reason: "skipped", refusal: null, ...counted },
  ] as const;
  const [stored] = [...rows()].filter(({ engine }) => engine !== null);
  const told = toPublicTimerStart({ ...stored!, engine: { ...stored!.engine!, notMade: entries } }, 2).notMade;
  assert.deepEqual(told, [{ ...entries[0], refusalReason: "tooManyTimers", done: null }, { ...entries[1], done: null }, { ...entries[2], done: null }]);
});

const nextDate = (atEpochMs: number, schedule: StoredTimerStart["schedule"]): StoredTimerStart => ({
  reference, startEventId: "S", schedule, wanted: TimerStartWish.Active, revision: 1, setBy: TimerStartSetter.Default, actorId: null, fromVersion: null,
  setAtEpochMs: 0, confirmed: true, beginsHeld: false, engine: { ...timerOf({ state: TimerStartState.Active, revision: 1 }), nextDueAt: new Date(atEpochMs).toISOString() },
  readAtEpochMs: 1, engineLacks: null, marks: [], startByHand: null, writes: 1,
});

test("the next date of the running version's timer is one to register a newer version before, which ends that timer", () => {
  const running = nextDate(120_000, null);
  const of = (timer: StoredTimerStart, newest: number, nowEpochMs = 0) => neededBy({ running: 1, replaced: null, newest, timers: [timer] }, nowEpochMs);
  assert.equal(of(running, 2), 120_000, "also where the newer version has no timer");
  assert.equal(of(running, 1), null, "no newer version waits");
  assert.equal(of(running, 2, 120_000), null);
  const held = { ...running, wanted: TimerStartWish.Held, engine: { ...running.engine!, state: TimerStartState.Held } };
  assert.equal(of(held, 2), null, "a held timer starts nothing");
});

test("a registration that ends every worker waits longer each time, however often the timer that it replaces fires", async () => {
  const minuteMs = 60_000;
  const pauses = async (claims: readonly number[], leftBehind: boolean, schedule: NonNullable<StoredTimerStart["schedule"]>): Promise<readonly number[]> => {
    const paused: number[] = [];
    const itemKey = new TextEncoder().encode('["P"]');
    for (const attempt of claims) {
      let isTaken = false;
      const unused = async () => assert.fail("nothing else is written");
      await new RecoveryLoop({
        enqueueCandidates: async () => [{ itemKey, dueInMs: 0, attempts: attempt - 1 }],
        claimFirst: async ({ family, leaseToken, workerId }) => {
          if (isTaken) return null;
          isTaken = true;
          return { family, itemKey, leaseToken, workerId, leaseExpiresAtEpochMs: 1, attempt, leftBehind };
        },
        retry: async (_lease, { retryDelayMs }) => { paused.push(retryDelayMs); return LeaseMutationResult.Applied; },
        applyWhileOwned: unused, complete: unused, fail: unused,
      }, {
        family: "definitions.engine-registration", workerId: Uint8Array.of(1), batchSize: 1, leaseDurationMs: 30_000, itemDeadlineMs: 10_000, retryDelayMs: 1_000, concurrency: 1,
        pollingDelayMs: 250, random: () => 0, createLeaseToken: () => "00000000-0000-4000-8000-000000000001", listCandidateKeys: async () => [itemKey] as never, reportFailure: () => undefined,
        handle: async () => ({ kind: RecoveryHandlerOutcomeKind.Undecided, cause: null }),
        neededBy: async (_key, isLeftBehind) => neededBy({ running: 1, replaced: null, newest: 2, timers: [nextDate(Date.now() + minuteMs / 2, schedule)] }, Date.now(), isLeftBehind),
      }).runOnce();
    }
    return paused;
  };
  const eachMinute = { kind: "cycle", periodMs: minuteMs, repetitions: null } as const;
  // Each second claim only waits.
  assert.deepEqual(await pauses([3, 5, 7, 9, 11], true, eachMinute), [30_000, 30_000, 64_000, 256_000, 270_000]);
  for (const pauseMs of await pauses([7, 9, 11], false, eachMinute)) assert.ok(pauseMs <= minuteMs / 2, `an engine that is away is asked before each date: ${pauseMs}`);
  const [onceMs] = await pauses([9], true, { kind: "date", at: new Date(Date.now() + minuteMs / 2).toISOString() });
  assert.ok(onceMs! <= minuteMs / 2, `no other date follows that one: ${onceMs}`);
});
