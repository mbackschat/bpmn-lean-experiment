/** That one instance without an answer holds up no completion and no action of another one, with the settings that a recovery Worker has. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import { LeaseMutationResult, RecoveryHandlerOutcomeKind } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage, RecoveryHandlerContext, RecoveryHandlerOutcome, RecoveryLease, RecoveryLeaseStore } from "@bpmn-lean/platform-recovery-runtime";

import { ClockedStore } from "../../../foundation/recovery-runtime/test/support/lease-stores.ts";
import { movedOnUntilOver, stoppedClock } from "../../../foundation/recovery-runtime/test/support/stopped-clock.ts";
import { readRecoveryWorkerConfig } from "../dist/config.js";
import { createRecoveryLoops, handleIncidentActionRecovery, RecoveryWorkerFamily, recoveryWorkerFamilies } from "../dist/family-loops.js";
import { sendingShares } from "../dist/sending-shares.js";

const config = readRecoveryWorkerConfig({
  PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://runtime@127.0.0.1/platform", PLATFORM_RECOVERY_WORKER_ID: "sender", PLATFORM_PROJECTION_REFRESH_AFTER_MS: "5000",
  PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ profiles: {}, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } }),
});
const sendingFamilies = [RecoveryWorkerFamily.OperateIncidentAction, RecoveryWorkerFamily.WorkCompletion] as const;
type SendingFamily = typeof sendingFamilies[number];

/** How long an engine that works takes, and how long an attempt waits for one that is silent: three quarters of its ten seconds. */
const [answerMs, silentMs] = [30, 7_500];
const keyOf = (id: number): Uint8Array => Uint8Array.of(id >> 8, id & 255);
const idOf = (key: Uint8Array): number => key[0]! * 256 + key[1]!;
const range = (first: number, count: number): number[] => Array.from({ length: count }, (_, index) => first + index);
const after = async (ms: number): Promise<void> => { await new Promise((resolve) => { setTimeout(resolve, ms); }); };
const unsettled: RecoveryHandlerOutcome = { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null };
const settledBy = (apply: () => void): RecoveryHandlerOutcome => ({ kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => { apply(); }, cause: null });

/** What is open, and what was sent of it, when and with what end. */
class Sendings {
  readonly store: ClockedStore;
  readonly open = new Set<number>();
  /** When each item was sent for the first time, and when it was settled. */
  readonly sentAt = new Map<number, number>();
  readonly settledAt = new Map<number, number>();
  readonly underWay = { now: 0, most: 0 };
  sentInAll = 0;

  constructor(store = new ClockedStore()) {
    this.store = store;
  }

  /** Waits as long as `answer` says, `null` for an item that gets no answer. */
  async send(id: number, answer: number | null): Promise<RecoveryHandlerOutcome> {
    assert.equal(this.settledAt.has(id), false, `${String(id)} was sent again after its answer`);
    this.sentInAll += 1;
    if (!this.sentAt.has(id)) this.sentAt.set(id, Date.now());
    this.underWay.most = Math.max(this.underWay.most, this.underWay.now += 1);
    await after(answer ?? silentMs);
    this.underWay.now -= 1;
    return answer === null ? unsettled : settledBy(() => {
      assert.equal(this.settledAt.has(id), false, `${String(id)} was settled twice`);
      this.settledAt.set(id, Date.now());
      this.open.delete(id);
    });
  }
}

/** The family's loop as the Worker makes it, over the lists that the database would give. What `isHeldBack` names is not listed before its first sending. */
function loopOf(
  family: SendingFamily, sendings: Sendings, handle: (id: number, context: RecoveryHandlerContext, lease: RecoveryLease) => Promise<RecoveryHandlerOutcome>,
  isHeldBack: (id: number) => boolean = () => false,
) {
  const { store, open } = sendings;
  const page = (keys: readonly Uint8Array[]) => keys as unknown as RecoveryCandidatePage;
  const shares = sendingShares({
    listUntried: async () => page([...open].filter((id) => !isHeldBack(id)).map(keyOf).filter((key) => store.isNew(key)).slice(0, config.candidateLimit)),
    listUnanswered: async () => page(store.unsettled().slice(0, 32)),
  }, config);
  const nothing = { neededBy: null, listCandidateKeys: async () => page([]), handle: async () => assert.fail("nothing is listed") };
  return createRecoveryLoops({
    store: store as RecoveryLeaseStore, sendingBefore: (_epochMs, work) => work(), confirmStore: async () => undefined,
    workerId: Uint8Array.of(1), batchSize: config.batchSize, leaseDurationMs: config.leaseDurationMs, itemDeadlineMs: config.itemDeadlineMs, retryDelayMs: config.retryDelayMs,
    concurrency: config.concurrencyPerFamily, readingsAtOnce: config.readingsAtOnce, sendingsAtOnce: config.sendingsAtOnce, pollingDelayMs: config.pollingDelayMs,
    createLeaseToken: () => "00000000-0000-4000-8000-000000000001", reportFailure: (_family, error) => { throw error; },
    bindings: recoveryWorkerFamilies.map((each) => each === family
      ? { family, neededBy: null, shares, handle: async (lease, context) => await handle(idOf(lease.itemKey), context, lease) }
      : { family: each, ...nothing }),
  }).find((loop) => loop.family === family)!;
}

type Loop = ReturnType<typeof loopOf>;

/** Lets the loops run until `isOver`, or until `ms` of stopped time have passed, and tells how long each took to end after that. */
async function runUntil(context: TestContext, loops: readonly Loop[], ms: number, isOver: () => boolean = () => false, stepMs = 10): Promise<number> {
  const stop = new AbortController();
  const began = Date.now();
  let stoppedAt = 0;
  const look = () => {
    if (isOver() || Date.now() - began >= ms) { stoppedAt = Date.now(); stop.abort(); } else setTimeout(look, stepMs);
  };
  look();
  await movedOnUntilOver(context, Promise.all(loops.map(async (loop) => { await loop.runUntilAborted(stop.signal, () => undefined); })).then(() => undefined), stepMs);
  return Date.now() - stoppedAt;
}

for (const family of sendingFamilies) {
  test(`one silent instance holds up no other: ${family}`, async (context) => {
    stoppedClock(context);
    const lastAt: number[] = [];
    for (const hasSilent of [false, true]) {
      const sendings = new Sendings();
      const began = Date.now();
      // The silent one is due first.
      for (const id of hasSilent ? range(1, 201) : range(2, 200)) sendings.open.add(id);
      await runUntil(context, [loopOf(family, sendings, async (id) => await sendings.send(id, id === 1 ? null : answerMs))], 60_000, () => sendings.settledAt.size === 200);
      assert.equal(sendings.settledAt.size, 200);
      lastAt.push(Math.max(...sendings.settledAt.values()) - began);
    }
    context.diagnostic(`the last of 200 was settled after ${String(lastAt[0])} ms without and ${String(lastAt[1])} ms with a silent one`);
    assert.ok(lastAt[1]! - lastAt[0]! <= 500, `${String(lastAt[1]! - lastAt[0]!)} ms later`);
  });

  test(`a hundred silent instances hold up no other: ${family}`, async (context) => {
    stoppedClock(context);
    const sendings = new Sendings();
    for (const id of range(1, 300)) sendings.open.add(id);
    // One comes while the others still get their answers, and one while nobody but silent ones is left.
    const late = [[1_000, 1_500], [1_001, 5_000]] as const;
    for (const [id, at] of late) setTimeout(() => { sendings.open.add(id); }, at);
    await runUntil(context, [loopOf(family, sendings, async (id) => await sendings.send(id, id <= 100 ? null : answerMs))], 800_000, () => sendings.settledAt.size === 202);
    const lastOfOthers = Math.max(...range(101, 200).map((id) => sendings.settledAt.get(id)!));
    const tried = range(1, 100).filter((id) => (sendings.sentAt.get(id) ?? Infinity) < lastOfOthers).length;
    const [beside, alone] = late.map(([id, at]) => sendings.sentAt.get(id)! - at);
    context.diagnostic(`the 200 were settled after ${String(lastOfOthers)} ms, beside ${String(tried)} silent ones that were tried; a new one was sent after ${String(beside)} ms, and after ${String(alone)} ms while only silent ones were left`);
    assert.ok(lastOfOthers <= 4_000, `${String(lastOfOthers)} ms`);
    assert.ok(beside! <= 1_000, `${String(beside)} ms`);
    // The Worker cannot tell that from an engine that is silent for all, which it asks once a second, every other time about what is new.
    assert.ok(alone! <= 3_000, `${String(alone)} ms`);
  });
}

test("an engine that answers nobody is asked no more than the bound, and all is settled once it answers", async (context) => {
  stoppedClock(context);
  const sendings = new Sendings();
  const healedAt = 600_000;
  for (const id of range(1, 300)) sendings.open.add(id);
  await runUntil(context, [loopOf(RecoveryWorkerFamily.WorkCompletion, sendings, async (id) => await sendings.send(id, Date.now() >= healedAt ? answerMs : null))], 1_500_000, () => sendings.settledAt.size === 300, 100);
  const last = Math.max(...sendings.settledAt.values()) - healedAt;
  context.diagnostic(`at most ${String(sendings.underWay.most)} at once; the last of 300 was settled ${String(last)} ms after the silence, which took ${String(healedAt)} ms`);
  assert.equal(sendings.settledAt.size, 300);
  assert.ok(sendings.underWay.most <= config.sendingQuestionsAtMost, `${String(sendings.underWay.most)} at once`);
  // The pauses of what failed grow up to five minutes.
  assert.ok(last <= 310_000, `${String(last)} ms`);
});

test("a Retry and a Cancel behind a silent Retry of the same instance are sent at once", async (context) => {
  stoppedClock(context);
  const sendings = new Sendings();
  sendings.open.add(1);
  for (const [id, at] of [[2, 1_000], [3, 2_000]] as const) setTimeout(() => { sendings.open.add(id); }, at);
  await runUntil(context, [loopOf(RecoveryWorkerFamily.OperateIncidentAction, sendings, async (id) => await sendings.send(id, null))], 6_000);
  const waited = [[2, 1_000], [3, 2_000]].map(([id, at]) => sendings.sentAt.get(id!)! - at!);
  context.diagnostic(`sent after ${waited.map((ms) => `${String(ms)} ms`).toString()}`);
  assert.ok(waited.every((ms) => ms <= 500), waited.toString());
});

test("a Retry that the limit of its instance holds back is sent within about a minute once the instance answers", async (context) => {
  stoppedClock(context);
  const sendings = new Sendings();
  // Three are silent until their pauses would have grown to five minutes, and one is given meanwhile.
  const [givenAt, answersFrom] = [590_000, 600_000];
  for (const id of [1, 2, 3]) sendings.open.add(id);
  setTimeout(() => { sendings.open.add(4); }, givenAt);
  const isHeldBack = (id: number) => id === 4 && [1, 2, 3].every((other) => sendings.open.has(other));
  await runUntil(context, [loopOf(
    RecoveryWorkerFamily.OperateIncidentAction, sendings, async (id) => await sendings.send(id, Date.now() >= answersFrom ? answerMs : null), isHeldBack,
  )], 950_000, () => sendings.settledAt.size === 4, 100);
  const waitedMs = (sendings.sentAt.get(4) ?? Infinity) - answersFrom;
  context.diagnostic(`sent ${String(waitedMs)} ms after the instance answered again`);
  // The pause, and before it the attempt that began just before the instance answered.
  assert.ok(waitedMs > 0 && waitedMs <= 60_000 + silentMs + 1_000, `${String(waitedMs)} ms`);
});

test("what a Worker that was killed had under way is settled once by another one", async (context) => {
  stoppedClock(context);
  const sendings = new Sendings();
  for (const id of range(1, 20)) sendings.open.add(id);
  const keys = range(1, 10).map(keyOf);
  await sendings.store.enqueueCandidates({ family: RecoveryWorkerFamily.OperateIncidentAction, candidateKeys: keys });
  const left: RecoveryLease[] = [];
  for (const key of keys) left.push((await sendings.store.claimFirst({ family: RecoveryWorkerFamily.OperateIncidentAction, itemKeys: [key], firstAttempt: false } as never))!);
  // Their leases run out.
  setTimeout(() => { for (const lease of left) void sendings.store.retry(lease, { retryDelayMs: 0 }); }, config.leaseDurationMs);
  await runUntil(context, [loopOf(RecoveryWorkerFamily.OperateIncidentAction, sendings, async (id) => await sendings.send(id, answerMs))], 120_000, () => sendings.settledAt.size === 20);
  const [lastOfNew, lastLeft] = [range(11, 10), range(1, 10)].map((ids) => Math.max(...ids.map((id) => sendings.settledAt.get(id) ?? Infinity)));
  context.diagnostic(`the new ones were settled after ${String(lastOfNew)} ms, and those left behind ${String(lastLeft! - config.leaseDurationMs)} ms after the end of their leases`);
  assert.ok(lastOfNew! <= 1_000);
  assert.ok(lastLeft! - config.leaseDurationMs <= 5_000);
  assert.equal(sendings.sentInAll, 20);
});

test("a Worker told to stop with all its questions under way ends within its time, and nothing is done twice", async (context) => {
  stoppedClock(context);
  const sendings = new Sendings();
  // Every second one gets no answer in time, which a third of them gets at the last moment. So many are asked at once only where about as many answer.
  const isSlow = (id: number) => id % 2 === 1;
  for (const id of range(1, 2_000)) sendings.open.add(id);
  const first = loopOf(RecoveryWorkerFamily.OperateIncidentAction, sendings, async (id) => await sendings.send(id, isSlow(id) ? id % 3 === 0 ? 7_000 : null : answerMs));
  const tookMs = await runUntil(context, [first], 60_000, () => sendings.underWay.now === config.sendingQuestionsAtMost);
  const [sent, settled] = [sendings.sentInAll, sendings.settledAt.size];
  context.diagnostic(`${String(sendings.underWay.most)} under way at the stop, which took ${String(tookMs)} ms; ${String(sent)} sent and ${String(settled)} settled by then`);
  assert.equal(sendings.underWay.most, config.sendingQuestionsAtMost);
  assert.equal(sendings.underWay.now, 0);
  assert.ok(tookMs <= config.itemDeadlineMs, `${String(tookMs)} ms`);
  const second = loopOf(RecoveryWorkerFamily.OperateIncidentAction, sendings, async (id) => await sendings.send(id, answerMs));
  await runUntil(context, [second], 120_000, () => sendings.open.size === 0);
  // Each was settled once (`Sendings.send`), and only those without an answer were sent again.
  assert.equal(sendings.settledAt.size, 2_000);
  assert.equal(sendings.sentInAll, 2_000 + sent - settled);
});

test("a refusal that comes after the action left its place is still the answer to its first sending", async (context) => {
  stoppedClock(context);
  const store = new class extends ClockedStore {
    override applyWhileOwned = (async (_lease: RecoveryLease, apply: Parameters<RecoveryLeaseStore["applyWhileOwned"]>[1]) => {
      await apply({ query: async () => ({ rows: [], rowCount: 0 }) });
      return LeaseMutationResult.Applied;
    }) as never;
  }();
  const sendings = new Sendings(store);
  sendings.open.add(1);
  const stored: string[] = [];
  await runUntil(context, [loopOf(RecoveryWorkerFamily.OperateIncidentAction, sendings, async (id, attempt, lease) => await handleIncidentActionRecovery({
    reconcileAction: async () => ({
      kind: "submission", apply: async () => { stored.push("submitting"); },
      continue: async () => { await after(3_000); return { kind: "complete", cause: null, apply: async () => { stored.push("rejected"); sendings.open.delete(id); } }; },
    }),
  }, lease.itemKey, attempt))], 20_000, () => sendings.open.size === 0);
  assert.deepEqual(stored, ["submitting", "rejected"]);
});
