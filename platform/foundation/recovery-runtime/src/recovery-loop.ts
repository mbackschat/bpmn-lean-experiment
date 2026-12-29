import { setTimeout as wait } from "node:timers/promises";

import {
  LeaseMutationResult,
  RecoveryHandlerOutcomeKind,
  RecoveryItemGivenUpError,
  recoveryBounds,
} from "./recovery-contracts.js";
import { guardedFailureReport } from "./failure-report.js";
import { recoveryBackoffMs } from "./recovery-backoff.js";
import type {
  FailLeaseInput,
  RecoveryCause,
  RecoveryGivenUp,
  RecoveryHandlerOutcome,
  RecoveryLease,
  RecoveryLeaseStore,
  RecoveryLoopOptions,
  RecoveryLoopObserver,
  RecoveryLoopRun,
  RetryLeaseInput,
} from "./recovery-contracts.js";
import {
  snapshotClaimCandidates,
  snapshotFailure,
  snapshotLease,
  validateBoundedInteger,
  validateNonnegativeBoundedInteger,
} from "./recovery-values.js";
import { isUnrecoverableKey, unrecoverableKeyReason } from "./unrecoverable-key.js";

type MutableRun = {
  claimed: number;
  completed: number;
  retried: number;
  permanentlyFailed: number;
  leaseLost: number;
  errors: number;
};

type SettledField = "completed" | "retried" | "permanentlyFailed";

type Batch = { readonly run: MutableRun; settlementFailure: RecoveryCause };

/** While both are due, one of this many claims takes an item for its first attempt that was never read. */
const claimsPerNeverRead = 4;

/** Likewise one of this many takes an item that somebody asks for, so that half of the claims stay with the round. */
const claimsPerWished = 4;

/** What one batch chooses from: the items never read, by their keys as text, stand first among the keys. */
type Candidates = Readonly<{ keys: readonly Uint8Array[]; neverRead: ReadonlySet<string> }>;

/** One leased item; its lease lasts at least until `endsEpochMs` on this process's clock. */
type Leased = Readonly<{ lease: RecoveryLease; endsEpochMs: number }>;

/**
 * Runs one recovery family with bounded claims, handler concurrency, deadlines, and polling.
 * Handlers execute outside lease transactions; the caller owns loop and runtime shutdown.
 *
 * An item is leased only when its attempt begins, and no attempt outlasts its lease: another Worker takes the item then,
 * and may settle it while a late attempt still sent something. An item that waits behind others is therefore free for
 * any Worker, and its attempts are counted only when they are made.
 */
export class RecoveryLoop {
  readonly #store: RecoveryLeaseStore;
  readonly #options: RecoveryLoopOptions;
  /** How many claims in a row took no such item. It goes on from batch to batch, or a batch of one would always be for a new item. */
  #claimsOfOthers = claimsPerNeverRead - 1;
  /** Likewise for the items asked for. */
  #claimsOfUnasked = claimsPerWished - 1;
  /** How often in a row the look for the items asked for failed, and until when there is no other. */
  #failedLooks = { inARow: 0, againAtEpochMs: 0 };

  constructor(store: RecoveryLeaseStore, options: RecoveryLoopOptions) {
    const validatedClaim = snapshotClaimCandidates({
      family: options.family,
      candidateKeys: [],
      batchSize: options.batchSize,
      leaseDurationMs: options.leaseDurationMs,
      workerId: options.workerId,
      createLeaseToken: options.createLeaseToken,
    });
    validateLoopOptions(options);
    this.#store = store;
    this.#options = {
      ...options,
      family: validatedClaim.family,
      workerId: validatedClaim.workerId,
      reportFailure: guardedFailureReport(options.reportFailure),
    };
  }

  /** Claims and settles at most one configured batch. */
  async runOnce(): Promise<RecoveryLoopRun> {
    return { ...(await this.#runBatch()).run };
  }

  async #runBatch(): Promise<Batch> {
    const batch: Batch = {
      run: { claimed: 0, completed: 0, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 },
      settlementFailure: null,
    };
    const next = this.#claims(await this.#candidates(), batch);
    const lanes = Array.from({ length: Math.min(this.#options.concurrency, this.#options.batchSize) }, async () => {
      for (let leased = await next(); leased !== null; leased = await next()) await this.#handleLease(leased, batch);
    });
    for (const lane of await Promise.allSettled(lanes)) {
      if (lane.status === "rejected") throw lane.reason;
    }
    return batch;
  }

  async #candidates(): Promise<Candidates> {
    const first = await this.#options.listNeverRead?.() ?? [];
    const neverRead = new Set(first.map(keyText));
    const page = await this.#options.listCandidateKeys();
    return { keys: [...first, ...page.filter((key) => !neverRead.has(keyText(key)))], neverRead };
  }

  /**
   * Leases the next due item of `candidates` at each call, `null` once none is due or the batch is full. The claims
   * follow one another, so that a family with nothing to do costs one claim, however many attempts it may make at once.
   * An item is taken once in a batch, though its retry may be due before the batch ends.
   *
   * New items may come faster than they can be read, so they get a share of the claims and not all of them: the items read
   * before would otherwise grow older without a limit. So do the items asked for. They are looked for at each claim that
   * could take one, as whoever asks waits for the answer and a batch may take seconds.
   */
  #claims({ keys, neverRead }: Candidates, batch: Batch): () => Promise<Leased | null> {
    let waiting = keys;
    const taken = new Set<string>();
    let over = false;
    let earlier: Promise<unknown> = Promise.resolve();
    const claim = async (): Promise<Leased | null> => {
      if (over || batch.run.claimed === this.#options.batchSize) return null;
      over = true;
      const wished = (await this.#wished()).filter((key) => !taken.has(keyText(key)));
      const asked = new Set(wished.map(keyText));
      const known = new Set(wished.length === 0 ? [] : waiting.map(keyText));
      const turn = this.#claimsOfOthers >= claimsPerNeverRead - 1;
      // Read before the lease is asked for, which begins later by the database's clock.
      const endsEpochMs = Date.now() + this.#options.leaseDurationMs;
      const [lease] = await this.#store.claimCandidates({
        family: this.#options.family,
        candidateKeys: wished.length === 0 ? waiting : [...waiting, ...wished.filter((key) => !known.has(keyText(key)))],
        ...(neverRead.size === 0 ? {} : {
          // Where it is not their turn they stand behind all others, but not one that is asked for.
          neverRead: { keys: waiting.filter((key) => neverRead.has(keyText(key)) && (turn || !asked.has(keyText(key)))), turn },
        }),
        ...(wished.length === 0 ? {} : { first: wished }),
        batchSize: 1,
        leaseDurationMs: this.#options.leaseDurationMs,
        workerId: this.#options.workerId,
        createLeaseToken: this.#options.createLeaseToken,
      });
      if (lease === undefined) return null;
      over = false;
      batch.run.claimed += 1;
      const claimedKey = keyText(lease.itemKey);
      const wasUnread = lease.attempt === 1 && neverRead.has(claimedKey) && (turn || !asked.has(claimedKey));
      this.#claimsOfOthers = wasUnread ? 0 : this.#claimsOfOthers + 1;
      this.#claimsOfUnasked = lease.attempt === 1 && asked.has(claimedKey) && !wasUnread ? 0 : this.#claimsOfUnasked + 1;
      taken.add(claimedKey);
      waiting = waiting.filter((key) => keyText(key) !== claimedKey);
      return { lease, endsEpochMs };
    };
    return () => {
      const claimed = earlier.then(claim);
      earlier = claimed.catch(() => undefined);
      return claimed;
    };
  }

  /**
   * The items asked for, where this claim may take one. A look that fails is reported and keeps no other item from its claim:
   * the next one follows after a pause, which grows while the looks fail. The claim itself tells whether the store is at fault.
   */
  async #wished(): Promise<readonly Uint8Array[]> {
    const { listWished, retryDelayMs } = this.#options;
    if (listWished === undefined || this.#claimsOfUnasked < claimsPerWished - 1 || Date.now() < this.#failedLooks.againAtEpochMs) return [];
    try {
      const wished = await listWished();
      this.#failedLooks = { inARow: 0, againAtEpochMs: 0 };
      return wished;
    } catch (error: unknown) {
      this.#options.reportFailure(error);
      const inARow = this.#failedLooks.inARow + 1;
      this.#failedLooks = { inARow, againAtEpochMs: Date.now() + recoveryBackoffMs(retryDelayMs, inARow) };
      return [];
    }
  }

  /** Reports each bounded result before polling again, until the caller aborts. */
  async runUntilAborted(
    signal: AbortSignal,
    observeRun: RecoveryLoopObserver,
  ): Promise<void> {
    if (typeof observeRun !== "function") {
      throw new TypeError("recovery observeRun must be a function");
    }
    while (!signal.aborted) {
      const { run, settlementFailure } = await this.#runBatch();
      await observeRun({ ...run }, settlementFailure);
      if (!signal.aborted) {
        try {
          await wait(this.#options.pollingDelayMs, undefined, { signal });
        } catch (error: unknown) {
          if (!signal.aborted) {
            throw error;
          }
        }
      }
    }
  }

  async #handleLease({ lease, endsEpochMs }: Leased, batch: Batch): Promise<void> {
    if (isUnrecoverableKey(lease.itemKey)) {
      await this.#fail(lease, { failureCode: unrecoverableKeyReason, failureEvidence: lease.itemKey }, null, batch);
      return;
    }
    // A claim that took as long as the lease itself: another Worker may have the item by now.
    if (Date.now() >= endsEpochMs) {
      batch.run.leaseLost += 1;
      return;
    }
    const handlerLease = snapshotLease(lease);
    const fencedLease = snapshotLease(lease);
    let outcome: RecoveryHandlerOutcome;
    let writesUnderWay = 0;
    try {
      outcome = await withDeadline(
        Math.min(Date.now() + this.#options.itemDeadlineMs, endsEpochMs),
        async (signal, deadlineEpochMs) =>
          await this.#options.handle(handlerLease, {
            signal,
            deadlineEpochMs,
            applyWhileOwned: async (apply) => {
              if (signal.aborted) return LeaseMutationResult.LeaseLost;
              writesUnderWay += 1;
              try {
                return await this.#store.applyWhileOwned(fencedLease, apply);
              } finally {
                writesUnderWay -= 1;
              }
            },
          }),
      );
    } catch (error: unknown) {
      this.#options.reportFailure(error);
      // A write that outlives its attempt still holds the lease's row. Written now, the retry would only
      // wait for that row until the lock timeout. The lease runs out instead.
      if (writesUnderWay > 0) {
        batch.run.retried += 1;
        return;
      }
      await this.#applyRetry(fencedLease, { retryDelayMs: this.#options.retryDelayMs }, batch);
      return;
    }

    try {
      if (outcome.cause !== null && outcome.kind !== RecoveryHandlerOutcomeKind.Fail) this.#options.reportFailure(outcome.cause.error);
      switch (outcome.kind) {
        case RecoveryHandlerOutcomeKind.Complete: {
          const written: { givenUp: RecoveryGivenUp | void } = { givenUp: undefined };
          const settled = await this.#settle(fencedLease, "completed", async () =>
            await this.#store.complete(fencedLease, async (session) => { written.givenUp = await outcome.apply(session); }), batch);
          if (settled && written.givenUp) this.#options.reportFailure(new RecoveryItemGivenUpError(fencedLease.itemKey, written.givenUp.reason, null));
          return;
        }
        case RecoveryHandlerOutcomeKind.Undecided: {
          const retryDelayMs = recoveryBackoffMs(this.#options.retryDelayMs, fencedLease.attempt);
          await this.#applyRetry(
            fencedLease,
            outcome.apply === undefined ? { retryDelayMs } : { retryDelayMs, apply: outcome.apply },
            batch,
          );
          return;
        }
        case RecoveryHandlerOutcomeKind.Retry:
          await this.#applyRetry(fencedLease, { retryDelayMs: this.#options.retryDelayMs }, batch);
          return;
        case RecoveryHandlerOutcomeKind.Fail:
          await this.#fail(fencedLease, outcome, outcome.cause, batch);
          return;
        default:
          throw new TypeError("recovery handler returned an unknown outcome kind");
      }
    } catch (error: unknown) {
      this.#settlementFailed(error, batch);
    }
  }

  /** An item that is not given up after all, as another Worker has it or the write failed, leaves only the caught error to report. */
  async #fail(lease: RecoveryLease, failure: FailLeaseInput, cause: RecoveryCause, batch: Batch): Promise<void> {
    if (await this.#settle(lease, "permanentlyFailed", async () => await this.#store.fail(lease, snapshotFailure(failure)), batch)) {
      this.#options.reportFailure(new RecoveryItemGivenUpError(lease.itemKey, failure.failureCode, cause));
    } else if (cause !== null) {
      this.#options.reportFailure(cause.error);
    }
  }

  async #applyRetry(
    lease: RecoveryLease,
    input: RetryLeaseInput,
    batch: Batch,
  ): Promise<void> {
    await this.#settle(lease, "retried", async () => await this.#store.retry(lease, input), batch);
  }

  /**
   * Writes what became of an item. A write that lost a wait for another transaction was rolled back whole, the item's domain
   * work with it, so the item is only tried again: the same work may succeed next time, and no other family has to end for it.
   * Says whether `write` itself was stored.
   */
  async #settle(
    lease: RecoveryLease,
    settledField: SettledField,
    write: () => Promise<LeaseMutationResult>,
    batch: Batch,
  ): Promise<boolean> {
    try {
      const result = await write();
      recordMutation(result, batch.run, settledField);
      return result === LeaseMutationResult.Applied;
    } catch (error: unknown) {
      if (!isLostWait(error)) {
        this.#settlementFailed(error, batch);
        return false;
      }
      this.#options.reportFailure(error);
    }
    try {
      recordMutation(await this.#store.retry(lease, { retryDelayMs: this.#options.retryDelayMs }), batch.run, "retried");
    } catch (error: unknown) {
      if (!isLostWait(error)) {
        this.#settlementFailed(error, batch);
        return false;
      }
      // This write waits for the item's own row alone. Whoever has it took the item over after the lease, or was cut off
      // while holding it; either way the item is free again by itself.
      this.#options.reportFailure(error);
      batch.run.retried += 1;
    }
    return false;
  }

  #settlementFailed(error: unknown, batch: Batch): void {
    batch.run.errors += 1;
    batch.settlementFailure ??= { error };
    this.#options.reportFailure(error);
  }
}

/**
 * Whether PostgreSQL ended a statement because of its wait for another transaction: `lock_not_available`, which the lock
 * timeout raises, or `deadlock_detected`. A `serialization_failure` does not occur at the READ COMMITTED of the runtime.
 */
function isLostWait(error: unknown): boolean {
  return error instanceof Error && "code" in error && (error.code === "55P03" || error.code === "40P01");
}

function keyText(key: Uint8Array): string {
  return Buffer.from(key).toString("hex");
}

function validateLoopOptions(options: RecoveryLoopOptions): void {
  validateBoundedInteger(
    options.itemDeadlineMs,
    "itemDeadlineMs",
    recoveryBounds.durationMs,
  );
  if (options.itemDeadlineMs >= options.leaseDurationMs) {
    throw new RangeError("recovery itemDeadlineMs must be less than leaseDurationMs");
  }
  validateNonnegativeBoundedInteger(
    options.retryDelayMs,
    "retryDelayMs",
    recoveryBounds.durationMs,
  );
  validateBoundedInteger(
    options.concurrency,
    "concurrency",
    recoveryBounds.concurrency,
  );
  validateBoundedInteger(
    options.pollingDelayMs,
    "pollingDelayMs",
    recoveryBounds.durationMs,
  );
  if (typeof options.listCandidateKeys !== "function") {
    throw new TypeError("recovery listCandidateKeys must be a function");
  }
  if (typeof options.handle !== "function") {
    throw new TypeError("recovery handle must be a function");
  }
  if (typeof options.reportFailure !== "function") {
    throw new TypeError("recovery reportFailure must be a function");
  }
}

async function withDeadline<Result>(
  deadlineEpochMs: number,
  run: (signal: AbortSignal, deadlineEpochMs: number) => Promise<Result>,
): Promise<Result> {
  const controller = new AbortController();
  let timer: ReturnType<typeof setTimeout> | undefined;
  const expired = new Promise<never>((_resolve, reject) => {
    timer = setTimeout(() => {
      controller.abort();
      reject(new Error("recovery handler deadline exceeded"));
    }, deadlineEpochMs - Date.now());
  });
  try {
    return await Promise.race([run(controller.signal, deadlineEpochMs), expired]);
  } finally {
    if (timer !== undefined) {
      clearTimeout(timer);
    }
  }
}

function recordMutation(
  result: LeaseMutationResult,
  run: MutableRun,
  appliedField: SettledField,
): void {
  switch (result) {
    case LeaseMutationResult.Applied:
      run[appliedField] += 1;
      return;
    case LeaseMutationResult.LeaseLost:
      run.leaseLost += 1;
      return;
  }
}
