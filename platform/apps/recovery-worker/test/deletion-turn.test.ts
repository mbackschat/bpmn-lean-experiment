/** How a Worker deletes ended instances in turns: its pace, its end, and what a failure holds up. What the statements do is asked over the real database elsewhere. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";
import { LeaseMutationResult, RecoveryHandlerOutcomeKind } from "@bpmn-lean/platform-recovery-runtime";

import { InstanceDeletion, InstanceDeletionFailedError, InstanceEntriesDisagreeError } from "../dist/deletion-turn.js";
import type { InstanceDeletionOptions } from "../dist/deletion-turn.js";
import { createRecoveryFailureReporter } from "../dist/recovery-failure-reporter.js";
import { RecoveryWorkerFamily } from "../dist/family-loops.js";

type Steps = NonNullable<InstanceDeletionOptions["steps"]>;
const keyOf = (name: string): string => Buffer.from(name).toString("hex");
const keys = (count: number, prefix = "i"): string[] => Array.from({ length: count }, (_, index) => keyOf(`${prefix}-${String(index)}`));

/**
 * Two stores of instances, those to clear and those to decide on, and three of what goes by its own age, the notes of older ones, the Messages that reached nobody and the Signals, over a clock that only the statements and the pauses move. A transaction that
 * has an instance of `failing` fails, as `tookMs` says how long each takes, and one that sets an instance of `stuck` aside does too. The entries of those
 * of `disagreeing` are told with each decision. Nothing more is written once the attempt is over.
 */
function platform({ toClear = [], toDecide = [], notes = [], messages = [], signals = [], tookMs = () => 10, failing = new Set(), stuck = new Set(), disagreeing = [] }: Readonly<{
  toClear?: string[]; toDecide?: string[]; notes?: string[]; messages?: string[]; signals?: string[]; tookMs?: (at: number, picked: readonly string[]) => number; failing?: Set<string>; stuck?: Set<string>; disagreeing?: readonly string[];
}> = {}) {
  const began = 1_000_000;
  let nowMs = began;
  const [log, reported, rests]: [[what: string, atMs: number][], InstanceDeletionFailedError[], number[]] = [[], [], []];
  const tries = new Map<string, number>();
  let isOwned = true;
  let attemptEndsAtMs = Infinity;
  let restsUntilMs = 0;
  const query = async ({ text, values }: PostgresqlQuery) => {
    if (/INSERT INTO bpmn_platform\.operate_history_deletion_held_back/u.test(text)) {
      const held = (values![0] as readonly Uint8Array[]).map((bytes) => Buffer.from(bytes).toString("hex"));
      if (held.some((key) => stuck.has(key))) throw new Error("the registration cannot be changed");
      log.push([`holds back ${held.map((key) => Buffer.from(key, "hex").toString()).toString()} ${String(values![1])}`, nowMs - began]);
      for (const key of held) {
        tries.set(key, (tries.get(key) ?? 0) + 1);
        for (const list of [toClear, toDecide]) if (list.includes(key)) list.splice(list.indexOf(key), 1);
      }
      return { rows: held.map((key) => ({ key, tries: tries.get(key) })), rowCount: held.length };
    }
    if (/INSERT INTO bpmn_platform\.operate_history_deletion_rest/u.test(text)) {
      rests.push(Number(values![0]));
      restsUntilMs = nowMs + Number(values![0]);
    } else if (/operate_history_deletion_rest/u.test(text) && restsUntilMs > nowMs) return { rows: [{}], rowCount: 1 };
    return { rows: [], rowCount: 0 };
  };
  const work = async (what: string, list: string[], session: { query: typeof query }, { only, except = [], onPicked }: Parameters<Steps["decide"]>[1] & object) => {
    log.push([only === null ? what : `${what} ${Buffer.from(only, "hex").toString()}`, nowMs - began]);
    const picked = only === null ? list.filter((key) => !except.includes(key)).slice(0, 50) : list.filter((key) => key === only);
    onPicked(picked);
    nowMs += tookMs(nowMs - began, picked);
    await session.query({ text: "SELECT" });
    if (picked.some((key) => failing.has(key))) throw new Error("the row cannot be deleted");
    return { picked, done: () => { list.splice(0, list.length, ...list.filter((key) => !picked.includes(key))); } };
  };
  /** What a transaction took away, once it is committed. */
  let pending: (() => void)[] = [];
  const steps = {
    clear: async (session, pick) => {
      const { picked, done } = await work("clears", toClear, session as never, pick);
      pending.push(done);
      return { cleared: picked.length, cameBack: 0, heldBack: 0, disagreeing: [], rows: picked.length, hasMore: picked.length === 50, keepsUp: toClear.length <= 1_000 };
    },
    decide: async (session, pick) => {
      const { picked, done } = await work("decides", toDecide, session as never, pick!);
      pending.push(done);
      return { deleted: picked.length, heldBack: 0, disagreeing: picked.filter((key) => disagreeing.includes(key)) };
    },
  } as Steps;
  const removed: [what: string, count: number, atMs: number][] = [];
  const removes = (what: string, list: string[]): Steps["removeNotes"] => async (session, { only, except, onPicked }) => {
    const picked = (only ?? list).filter((key) => list.includes(key) && !except.includes(key)).slice(0, 1_000);
    onPicked(picked);
    const at = nowMs - began;
    nowMs += picked.length === 0 ? 0 : tookMs(at, picked);
    await session.query({ text: "SELECT" });
    if (picked.some((key) => failing.has(key))) throw new Error("the row cannot be deleted");
    if (picked.length > 0) pending.push(() => { removed.push([what, picked.length, at]); const gone = new Set(picked); list.splice(0, list.length, ...list.filter((key) => !gone.has(key))); });
    return { isFull: picked.length === 1_000 };
  };
  Object.assign(steps, { removeNotes: removes("notes", notes), removeMessages: removes("messages", messages), removeSignals: removes("signals", signals) });
  const engine = { asked: 0 };
  const deletion = new InstanceDeletion({
    steps, now: () => nowMs, pause: async (ms) => { nowMs += ms; }, reportFailure: (error) => { reported.push(error as InstanceDeletionFailedError); },
    retention: { read: async () => { engine.asked += 1; return { retentionMs: 86_400_000, failure: null }; } },
  });
  const controller = new AbortController();
  const applyWhileOwned = async (apply: (session: never) => Promise<void>) => {
    if (!isOwned || nowMs >= attemptEndsAtMs) return LeaseMutationResult.LeaseLost;
    pending = [];
    await apply({ query } as never);
    for (const done of pending) done();
    return LeaseMutationResult.Applied;
  };
  return {
    log, removed, reported, rests, engine, toClear, toDecide, notes, messages, signals, failing, controller,
    loseLease: () => { isOwned = false; },
    /** One turn of ten seconds, which begins `laterMs` after the one before, and not before the rest that it left is over, unless it `isEarly`. */
    turn: async (laterMs = 0, isEarly = false) => {
      nowMs = isEarly ? nowMs + laterMs : Math.max(nowMs + laterMs, restsUntilMs);
      const from = nowMs;
      attemptEndsAtMs = from + 10_000;
      const outcome = await deletion.turn({ applyWhileOwned, deadlineEpochMs: attemptEndsAtMs, signal: controller.signal } as never);
      if (isOwned && nowMs < attemptEndsAtMs && outcome.kind === RecoveryHandlerOutcomeKind.Complete) await outcome.apply!({ query } as never);
      return { outcome, tookMs: nowMs - from };
    },
  };
}

test("a turn clears and decides once a second, ends before its attempt, and rests only for the pause while there is more", async () => {
  const p = platform({ toClear: keys(900), toDecide: keys(900, "d") });
  const { outcome, tookMs } = await p.turn();
  assert.equal(outcome.kind, RecoveryHandlerOutcomeKind.Complete);
  assert.ok(tookMs <= 9_000, String(tookMs));
  const clears = p.log.filter(([what]) => what === "clears").map(([, at]) => at);
  assert.deepEqual(clears, clears.map((_, index) => index * 1_000));
  assert.deepEqual([900 - p.toClear.length, 900 - p.toDecide.length], [clears.length * 50, clears.length * 50]);
  assert.deepEqual(p.rests, [980]);
});

test("a slow database is given as much time for the others as a beat took", async () => {
  const p = platform({ toClear: keys(900), tookMs: () => 700 });
  await p.turn();
  const clears = p.log.filter(([what]) => what === "clears").map(([, at]) => at);
  assert.deepEqual(clears.slice(0, 2), [0, 2_800], "1.4 s for both transactions, and as long a pause");
});

test("a Worker that gets the turn while the pause of the one before lasts does nothing and leaves the pause as it is", async () => {
  const p = platform({ toClear: keys(900), tookMs: () => 700 });
  await p.turn();
  const [done, rests] = [p.log.length, [...p.rests]];
  const { outcome, tookMs } = await p.turn(10, true);
  assert.deepEqual([outcome.kind, tookMs, p.log.length, p.rests], [RecoveryHandlerOutcomeKind.Complete, 0, done, rests]);
  await p.turn();
  assert.ok(p.log.length > done, "once it is over the clearing goes on");
});

test("nothing found is not looked for again for a minute, and nothing is decided while the clearing is behind", async () => {
  const idle = platform();
  assert.equal((await idle.turn()).tookMs, 80, "both questions, as long a pause, and a short one before the Messages and before the Signals");
  assert.deepEqual([idle.rests, idle.log.map(([what]) => what)], [[60_000], ["clears", "decides"]]);
  const behind = platform({ toClear: keys(1_100), toDecide: keys(10, "d") });
  await behind.turn();
  assert.equal(behind.log.findIndex(([what]) => what === "decides") > 1, true, "first the clearing has to come near");
});

for (const [step, list] of [["clears", "toClear"], ["decides", "toDecide"]] as const) {
  test(`one of fifty that fails while a Worker ${step} holds up no other, is told once, and goes at a later try`, async () => {
    const all = keys(100);
    const failing = new Set([all[19]!]);
    const p = platform({ [list]: [...all], failing });
    await p.turn();
    assert.deepEqual([p.toClear, p.toDecide], [[], []], "one is held back, and all others are gone in the same turn");
    assert.deepEqual(p.reported.map(({ key, step: at, tries, cause }) => [key, at, tries, (cause as Error).message]), [[all[19], step === "clears" ? "clearing" : "deciding", 1, "the row cannot be deleted"]]);
    assert.deepEqual(p.log.filter(([what]) => what.startsWith("holds")).map(([what]) => what), ["holds back i-19 failed"]);
    const [first, last] = [p.log.find(([what]) => what === `${step} i-0`)![1], p.log.find(([what]) => what === `${step} i-49`)![1]];
    assert.ok(last - first <= 1_200, `the fifty took ${String(last - first)} ms one by one`);
    p[list].push(all[19]!);
    failing.clear();
    await p.turn(60_000);
    assert.deepEqual([p[list], p.reported.length], [[], 1]);
  });
}

test("those that are still to be tried alone are the first of the next turn", async () => {
  const all = keys(50);
  let slow = true;
  const p = platform({ toClear: [...all], failing: new Set([all[49]!]), tookMs: () => slow ? 400 : 10 });
  await p.turn();
  const tried = p.log.filter(([what]) => what.startsWith("clears i-")).length;
  assert.ok(tried > 0 && tried < 49, String(tried));
  assert.equal(p.reported.length, 0);
  slow = false;
  await p.turn(1_000);
  assert.deepEqual([p.toClear, p.reported.map(({ key }) => key)], [[], [all[49]]]);
});

test("one that alone takes more than a whole turn is held back, and one that began late in a turn is tried again with a whole one", async () => {
  const long = platform({ toClear: keys(1), tookMs: () => 9_500 });
  await long.turn();
  assert.equal(long.reported.length, 0, "the first time it was not alone");
  await long.turn(1_000);
  assert.deepEqual(long.reported.map(({ key }) => key), keys(1));
  const [failing, times] = [new Set(keys(2)), [10, 10, 8_900, 8_900]];
  const late = platform({ toClear: keys(2), failing, tookMs: () => { const ms = times.shift() ?? 10; if (ms > 10) failing.clear(); return ms; } });
  await late.turn();
  assert.deepEqual([late.reported.length, late.toClear, late.rests], [1, [keys(2)[1]], [8_900]], "what was taken back took its time from the others as well");
  await late.turn();
  assert.deepEqual([late.reported.length, late.toClear], [1, []]);
});

for (const [step, list] of [["clears", "toClear"], ["decides", "toDecide"]] as const) {
  test(`one that ${step} for longer than its attempt is held back at the beginning of the next turn, and holds up the others for two turns`, async () => {
    const all = keys(120);
    const p = platform({ [list]: [...all], tookMs: (_, picked) => picked.includes(all[0]!) ? 10_500 : 10 });
    await p.turn();
    await p.turn();
    assert.deepEqual([p[list].length, p.reported.length], [120, 0], "the attempt was over before anything could be written");
    await p.turn();
    assert.deepEqual([p[list], p.reported.map(({ key, tries, cause }) => [key, tries, (cause as Error).constructor.name])], [[], [[all[0], 1, "DeletionTurnOverError"]]]);
    assert.equal(p.log.filter(([what]) => what === `${step} i-0`).length, 1, "it is not tried a second time");
  });
}

for (const [step, list] of [["clears", "toClear"], ["decides", "toDecide"]] as const) {
  test(`one that fails while a Worker ${step} and cannot be set aside either is left out for ten minutes, named, and holds up no other`, async () => {
    const all = keys(120);
    const stuck = all[3]!;
    const p = platform({ [list]: [...all], failing: new Set([stuck]), stuck: new Set([stuck]) });
    const tried = () => p.log.filter(([what]) => what === `${step} i-3`).length;
    await p.turn();
    assert.deepEqual([p[list], tried()], [[stuck], 1]);
    assert.deepEqual(p.reported.map(({ key, tries, cause }) => [key, tries, (cause as Error).message]), [[stuck, null, "the registration cannot be changed"]]);
    p[list].push(keyOf("later"));
    await p.turn(60_000);
    assert.deepEqual([p[list], tried(), p.reported.length], [[stuck], 1, 1]);
    await p.turn(600_000);
    assert.deepEqual([tried(), p.reported.length], [2, 2]);
  });
}

test("old notes, Messages that reached nobody and old Signals go once nothing is left to clear or decide on, a thousand in a transaction, and each has its pause", async () => {
  const p = platform({ toClear: keys(60), notes: keys(2_500, "n"), messages: keys(300, "m"), signals: keys(200, "s"), tookMs: () => 200 });
  await p.turn();
  assert.deepEqual(p.removed.map(([what, count]) => [what, count]), [["notes", 1_000], ["messages", 300], ["signals", 200]]);
  const [notesAt, messagesAt, signalsAt] = p.removed.map(([, , at]) => at) as [number, number, number];
  const last = p.log.at(-1)![1];
  assert.ok(notesAt >= last + 2 * 200 && messagesAt >= notesAt + 2 * 200 && signalsAt >= messagesAt + 2 * 200, JSON.stringify([last, p.removed]));
  assert.ok(p.rests.at(-1)! <= 1_000, "more notes may be there at once");
  await p.turn();
  await p.turn();
  assert.deepEqual([p.notes, p.rests.at(-1), p.reported], [[], 60_000, []]);
});

test("while there is more to clear than fits into a turn no note goes, and one turn without the end of its work leaves them for the next", async () => {
  const p = platform({ toClear: keys(900), notes: keys(10, "n") });
  await p.turn();
  assert.deepEqual([p.removed, p.notes.length], [[], 10]);
  await p.turn();
  await p.turn();
  assert.deepEqual([p.toClear, p.notes], [[], []]);
});

for (const [list, step] of [["notes", "note"], ["messages", "message"], ["signals", "signal"]] as const) {
  test(`one of a thousand ${list} that cannot be removed is left out for ten minutes and named, and the other 999 go in the same turn`, async () => {
    const all = keys(1_000, "n");
    const stuck = all[437]!;
    const p = platform({ [list]: [...all], failing: new Set([stuck]) });
    const { tookMs } = await p.turn();
    assert.deepEqual([p[list], p.reported.map(({ key, step: at, tries, cause }) => [key, at, tries, (cause as Error).message])], [[stuck], [[stuck, step, null, "the row cannot be deleted"]]]);
    assert.ok(tookMs < 9_000, String(tookMs));
    p[list].push(keyOf("later"));
    await p.turn(60_000);
    assert.deepEqual([p[list], p.reported.length], [[stuck], 1]);
    p.failing.clear();
    await p.turn(600_000);
    assert.deepEqual([p[list], p.reported.length], [[], 1]);
  });
}

test("notes that take longer than a turn has are tried in smaller parts in the next ones", async () => {
  const p = platform({ notes: keys(1_000, "n"), tookMs: (_, picked) => picked.length === 1_000 ? 9_100 : picked.length * 5 });
  for (let turn = 0; turn < 4; turn += 1) await p.turn();
  assert.deepEqual([p.notes, p.reported], [[], []]);
});

test("where none of the notes can be removed that is told, and it holds up no instance", async () => {
  const all = keys(1_000, "n");
  const p = platform({ toClear: keys(20), notes: [...all], failing: new Set(all) });
  await p.turn();
  assert.deepEqual([p.toClear, p.reported.length, p.rests], [[], 11, [60_000]]);
  assert.equal((p.reported.at(-1) as Error).message, "the row cannot be deleted");
});

test("where no instance can be set aside the turn itself fails, as that is about none of them", async () => {
  const all = keys(50);
  const p = platform({ toClear: [...all], failing: new Set(all), stuck: new Set(all) });
  await assert.rejects(p.turn(), /the registration cannot be changed/u);
  assert.equal(p.reported.length, 10);
});

test("an instance whose entries disagree is named once its decision is stored, and not where that was taken back", async () => {
  const all = keys(3);
  const p = platform({ toDecide: [...all], disagreeing: [all[1]!] });
  await p.turn();
  assert.deepEqual(p.reported.map((error) => [error.constructor, error.key]), [[InstanceEntriesDisagreeError, all[1]]]);
  const failed = platform({ toDecide: [...all], disagreeing: [all[1]!], failing: new Set([all[1]!]) });
  await failed.turn();
  assert.deepEqual(failed.reported.map((error) => [error.constructor, error.key]), [[InstanceDeletionFailedError, all[1]]]);
});

test("a turn whose lease is lost, or whose Worker stops, sets nobody aside and writes nothing more", async () => {
  const lost = platform({ toClear: keys(50), failing: new Set(keys(50)) });
  lost.loseLease();
  assert.equal((await lost.turn()).outcome.kind, RecoveryHandlerOutcomeKind.Complete);
  assert.deepEqual([lost.log, lost.reported, lost.rests], [[], [], []]);
  const stopped = platform({ toClear: keys(900) });
  stopped.controller.abort();
  stopped.loseLease();
  assert.equal((await stopped.turn()).outcome.kind, RecoveryHandlerOutcomeKind.Complete);
});

test("the engine is asked once in ten minutes for how long it keeps an ended Run", async () => {
  const p = platform();
  for (const laterMs of [0, 60_000, 400_000, 200_000, 0]) await p.turn(laterMs);
  assert.equal(p.engine.asked, 2);
});

test("the log names the instance, the step and how often it failed, and quotes no message of the database", () => {
  const lines: string[] = [];
  const report = createRecoveryFailureReporter({ writeLine: (line) => { lines.push(line); } });
  for (const name of ["order-1", "order-2"]) {
    report(RecoveryWorkerFamily.OperateInstanceDeletion, new InstanceDeletionFailedError(keyOf(name), "clearing", 3, Object.assign(new Error("the key anna is still referenced"), { code: "23503" })));
  }
  report(RecoveryWorkerFamily.OperateInstanceDeletion, new InstanceEntriesDisagreeError(keyOf("order-3"), "deciding"));
  const disagrees = JSON.parse(lines.pop()!);
  assert.deepEqual([disagrees.step, disagrees.processInstanceId, disagrees.tries], ["deciding", "order-3", undefined]);
  assert.match(JSON.stringify(disagrees.error), /action history/u);
  report(RecoveryWorkerFamily.OperateInstanceDeletion, new InstanceDeletionFailedError(keyOf("order-4"), "deciding", null, new Error("refused")));
  const leftOut = JSON.parse(lines.pop()!);
  for (const step of ["message", "signal"] as const) {
    report(RecoveryWorkerFamily.OperateInstanceDeletion, new InstanceDeletionFailedError(keyOf("payment-4711"), step, null, new Error("refused")));
    const sent = JSON.parse(lines.pop()!);
    assert.deepEqual([sent.step, sent.processInstanceId, /^[0-9a-f]{64}$/u.test(sent.itemKeySha256)], [step, undefined, true], "its identifier is what a sender chose");
  }
  assert.deepEqual([leftOut.processInstanceId, "tries" in leftOut], ["order-4", false]);
  const told = lines.map((line) => JSON.parse(line));
  assert.deepEqual(told.map(({ family, step, tries, processInstanceId, error }) => [family, step, tries, processInstanceId, error.cause.code]), [
    ["operate.instance-deletion", "clearing", 3, "order-1", "23503"], ["operate.instance-deletion", "clearing", 3, "order-2", "23503"],
  ]);
  assert.ok(lines.every((line) => !line.includes("anna")));
});
