import assert from "node:assert/strict";
import { AsyncLocalStorage } from "node:async_hooks";
import test from "node:test";

import { LeaseMutationResult, RecoveryHandlerOutcomeKind } from "@bpmn-lean/platform-recovery-runtime";

import { createRecoveryLoops, recoveryWorkerFamilies } from "../dist/family-loops.js";

const bytes = (text: string) => new TextEncoder().encode(text);

test("what a family still has under way when its attempt ends sends the engine nothing any more", async (context) => {
  // The attempts' time is over when the test says so, and not before each family has asked, however slow the computer is.
  context.mock.timers.enable({ apis: ["Date"], now: 1_000_000 });
  const everyFamilyAsked = Promise.withResolvers<void>();
  const limits = new AsyncLocalStorage<number>();
  const sent: string[] = [];
  const ask = (what: string) => { if (Date.now() < (limits.getStore() ?? Infinity)) sent.push(what); };
  const left: Promise<void>[] = [];
  const stop = new AbortController();
  const settled = async () => LeaseMutationResult.Applied;
  const loops = createRecoveryLoops({
    store: {
      enqueueCandidates: async ({ candidateKeys }) => candidateKeys.map((itemKey) => ({ itemKey, dueInMs: 0, attempts: 0 })),
      claimFirst: async ({ family, itemKeys: [itemKey], leaseToken, workerId }) => ({ family, itemKey: itemKey!, leaseToken, workerId, leaseExpiresAtEpochMs: 1, attempt: 1 }),
      applyWhileOwned: settled, complete: settled, retry: settled, fail: settled,
    },
    bindings: recoveryWorkerFamilies.map((family) => ({
      family,
      // Only the runtime's own pager makes a page, from a database.
      listCandidateKeys: async () => [bytes(family)] as never,
      neededBy: null,
      handle: async (_lease, { deadlineEpochMs }) => {
        ask(`${family} in time`);
        const late = (async () => {
          await everyFamilyAsked.promise;
          if (Date.now() < deadlineEpochMs) context.mock.timers.setTime(deadlineEpochMs);
          ask(`${family} late`);
        })();
        left.push(late);
        if (left.length === recoveryWorkerFamilies.length) everyFamilyAsked.resolve();
        await late;
        return { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null };
      },
    })),
    sendingBefore: (epochMs, work) => limits.run(epochMs, work),
    workerId: bytes("worker"),
    batchSize: 1,
    leaseDurationMs: 1_000,
    itemDeadlineMs: 50,
    retryDelayMs: 1_000,
    concurrency: 1,
    readingsAtOnce: 1,
    sendingsAtOnce: 1,
    pollingDelayMs: 1_000,
    createLeaseToken: () => "00000000-0000-4000-8000-000000000001",
    confirmStore: async () => undefined,
    reportFailure: () => undefined,
  });
  await Promise.all(loops.map((loop) => loop.runUntilAborted(stop.signal, async () => {
    if (left.length === recoveryWorkerFamilies.length) stop.abort();
  })));
  await Promise.all(left);
  assert.deepEqual(sent.sort(), recoveryWorkerFamilies.map((family) => `${family} in time`).sort());
});
