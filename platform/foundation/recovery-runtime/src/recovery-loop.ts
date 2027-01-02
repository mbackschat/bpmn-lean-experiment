import { setTimeout as wait } from "node:timers/promises";

import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import {
  LeaseMutationResult,
  RecoveryHandlerOutcomeKind,
  RecoveryItemGivenUpError,
  RecoveryItemLeftBehindError,
  RecoveryItemRefusedError,
  RecoveryRaceLostError,
  recoveryBounds,
} from "./recovery-contracts.js";
import { guardedFailureReport } from "./failure-report.js";
import { longestBackoffMs, longestFamilyPauseMs, recoveryBackoffMs } from "./recovery-backoff.js";
import type {
  FailLeaseInput,
  RecoveryCause,
  RecoveryDatabaseApply,
  RecoveryGivenUp,
  RecoveryHandlerOutcome,
  RecoveryItemFailure,
  RecoveryLease,
  RecoveryLeaseStore,
  RecoveryLoopOptions,
  RecoveryLoopObserver,
  RecoveryLoopRun,
  RetryLeaseInput,
} from "./recovery-contracts.js";
import {
  snapshotFailure,
  snapshotLease,
  snapshotLeaseTerms,
  validateBoundedInteger,
  validateFamily,
  validateNonnegativeBoundedInteger,
} from "./recovery-values.js";
import { RecoveryQueue } from "./recovery-queue.js";
import { NoClaim, RecoveryShareClaims } from "./recovery-share-claims.js";
import type { ShareClaim } from "./recovery-share-claims.js";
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

/** `familyFailure` is what ended the batch early: the list of the family's items, or a claim. */
type Batch = { readonly run: MutableRun; familyFailure: RecoveryCause; storeFailure: RecoveryCause };

/** From this attempt on an item that was left behind waits. The first repeat comes at once, as any Worker may be stopped in the middle of an attempt. */
const leftBehindWaitsFromAttempt = 3;

type Shared = Readonly<{ batch: Batch; claims: RecoveryShareClaims }>;

type ListCandidateKeys = NonNullable<RecoveryLoopOptions["listCandidateKeys"]>;

/** One leased item; its lease lasts at least until `endsEpochMs` on this process's clock. */
type Leased = Readonly<{ lease: RecoveryLease; endsEpochMs: number }>;

/**
 * Runs one recovery family with bounded claims, handler concurrency, deadlines, and polling.
 * Handlers execute outside lease transactions; the caller owns loop and runtime shutdown.
 *
 * An item is leased only when its attempt begins, and no attempt outlasts its lease: another Worker takes the item then,
 * and may settle it while a late attempt still sent something. An item that waits behind others is therefore free for
 * any Worker, and its attempts are counted only when they are made.
 *
 * What fails stays where it fails: an item whose work or write failed is given back, and a family whose list or claim failed
 * asks again after a pause. Each failure is reported. Only a store that is none to work with (`confirmStore`) is an error of the
 * run, since it makes every family's work impossible.
 */
export class RecoveryLoop {
  readonly #store: RecoveryLeaseStore;
  readonly #options: RecoveryLoopOptions;
  /** Where the loop shares its places, and what it did since that was last taken (`#takeShared`). */
  readonly #shared: Shared | null;
  /** What stops `runUntilAborted`, once that was called. */
  #stop: AbortSignal | null = null;

  constructor(store: RecoveryLeaseStore, options: RecoveryLoopOptions) {
    validateFamily(options.family);
    const terms = snapshotLeaseTerms(options);
    validateLoopOptions(options);
    this.#store = store;
    this.#options = {
      ...options,
      ...terms,
      reportFailure: guardedFailureReport(options.reportFailure),
    };
    const { shares } = options;
    if (shares === undefined) {
      this.#shared = null;
    } else {
      const batch = emptyBatch();
      this.#shared = { batch, claims: new RecoveryShareClaims(store, { ...this.#options, onFailure: async () => { await this.#confirmStore(batch); } }, shares) };
    }
  }

  /** Claims and settles at most one configured batch, and with `shares` all that is due; throws where the family's list or a claim failed. */
  async runOnce(): Promise<RecoveryLoopRun> {
    if (this.#shared !== null) await this.#settleShared(this.#shared, null);
    const { run, familyFailure } = this.#shared === null ? await this.#runBatch(this.#options.listCandidateKeys!) : takeShared(this.#shared);
    if (familyFailure !== null) throw familyFailure.error;
    return { ...run };
  }

  async #runBatch(listCandidateKeys: ListCandidateKeys): Promise<Batch> {
    const batch = emptyBatch();
    try {
      await this.#settleItems(batch, listCandidateKeys);
    } catch (error: unknown) {
      this.#options.reportFailure(error);
      batch.familyFailure = { error };
      await this.#confirmStore(batch);
    }
    return batch;
  }

  /**
   * Gives each place that is free to the next item and never waits for a batch to end: until the loop is stopped, or without `observe` until
   * nothing is due. The claims follow one another, as in a batch.
   */
  async #settleShared({ batch, claims }: Shared, observe: (() => Promise<void>) | null): Promise<void> {
    const { leaseDurationMs, pollingDelayMs, reportFailure } = this.#options;
    const attempts = new Set<Promise<unknown>>();
    let observedAtMs = performance.now();
    let hasEnded = false;
    let wake = (_mayGoOn: boolean): void => undefined;
    /** Ends early when the loop is stopped, and when an attempt ends: with `forAttempts` any one, otherwise one after which the claims may go on. */
    const pause = async (ms: number, forAttempts: boolean): Promise<void> => {
      await new Promise<void>((resolve) => {
        const end = () => { clearTimeout(timer); this.#stop?.removeEventListener("abort", end); resolve(); };
        const timer = setTimeout(end, ms);
        this.#stop?.addEventListener("abort", end, { once: true });
        wake = (mayGoOn) => { if (forAttempts || mayGoOn) end(); };
      });
    };
    const settle = async (claim: ShareClaim, endsEpochMs: number): Promise<boolean> => {
      let isAnswered = false;
      try {
        isAnswered = await this.#handleLease({ lease: claim.lease, endsEpochMs }, batch);
      } catch (error: unknown) {
        reportFailure(error);
        await this.#confirmStore(batch);
      }
      return claims.end(claim, isAnswered);
    };
    try {
      while (this.#stop?.aborted !== true) {
        if (observe !== null && (batch.storeFailure !== null || performance.now() - observedAtMs >= pollingDelayMs)) {
          observedAtMs = performance.now();
          await observe();
        }
        hasEnded = false;
        // Read before the lease is asked for, which begins later by the database's clock.
        const endsEpochMs = Date.now() + leaseDurationMs;
        const claimed = await claims.next();
        // No family can go on then, so this is told before any pause.
        if (observe !== null && batch.storeFailure !== null && typeof claimed === "string") continue;
        switch (claimed) {
          case NoClaim.NothingDue:
            if (observe === null && attempts.size === 0) return;
            // The lists rest, though a place is free.
            await pause(pollingDelayMs, observe === null);
            break;
          case NoClaim.NoRoom:
            // An attempt may have ended since the places were counted.
            if (!hasEnded) await pause(Math.min(pollingDelayMs, claims.places.nextChangeInMs(performance.now())), true);
            break;
          default: {
            batch.run.claimed += 1;
            const attempt = settle(claimed, endsEpochMs).then((mayGoOn) => {
              attempts.delete(attempt);
              hasEnded = true;
              wake(mayGoOn);
            });
            attempts.add(attempt);
          }
        }
      }
    } finally {
      await Promise.all(attempts);
      await claims.ended();
    }
  }

  async #settleItems(batch: Batch, listCandidateKeys: ListCandidateKeys): Promise<void> {
    const next = this.#claims(await RecoveryQueue.open(this.#store, this.#options, await listCandidateKeys()), batch);
    const lanes = Array.from({ length: Math.min(this.#options.concurrency, this.#options.batchSize) }, async () => {
      for (let leased = await next(); leased !== null; leased = await next()) await this.#handleLease(leased, batch);
    });
    for (const lane of await Promise.allSettled(lanes)) {
      if (lane.status === "rejected") throw lane.reason;
    }
  }

  /**
   * Leases the next due item of `queue` at each call, `null` once none is due or the batch is full. The claims
   * follow one another, so that a family with nothing to do costs no claim, however many attempts it may make at once.
   * An item is taken once in a batch, though its retry may be due before the batch ends.
   * Once the loop is stopped none is taken any more, so that the stop waits for the attempts under way and not for the batch.
   */
  #claims(queue: RecoveryQueue, batch: Batch): () => Promise<Leased | null> {
    let over = false;
    let earlier: Promise<unknown> = Promise.resolve();
    const claim = async (): Promise<Leased | null> => {
      if (over || this.#stop?.aborted === true || batch.run.claimed === this.#options.batchSize) return null;
      over = true;
      // Read before the lease is asked for, which begins later by the database's clock.
      const endsEpochMs = Date.now() + this.#options.leaseDurationMs;
      const lease = await queue.claim();
      if (lease === null) return null;
      over = false;
      batch.run.claimed += 1;
      return { lease, endsEpochMs };
    };
    return () => {
      const claimed = earlier.then(claim);
      earlier = claimed.catch(() => undefined);
      return claimed;
    };
  }

  /** Reports each bounded result before polling again, until the caller aborts. */
  async runUntilAborted(
    signal: AbortSignal,
    observeRun: RecoveryLoopObserver,
  ): Promise<void> {
    this.#stop = signal;
    if (typeof observeRun !== "function") {
      throw new TypeError("recovery observeRun must be a function");
    }
    const shared = this.#shared;
    if (shared !== null) {
      const observe = async () => {
        const { run, storeFailure, familyFailure } = takeShared(shared);
        await observeRun(run, storeFailure, familyFailure);
      };
      await this.#settleShared(shared, observe);
      await observe();
      return;
    }
    let failuresInARow = 0;
    while (!signal.aborted) {
      const { run, familyFailure, storeFailure } = await this.#runBatch(this.#options.listCandidateKeys!);
      failuresInARow = familyFailure === null ? 0 : run.claimed > 0 ? 1 : failuresInARow + 1;
      await observeRun({ ...run }, storeFailure, familyFailure);
      if (!signal.aborted) {
        const { pollingDelayMs, retryDelayMs } = this.#options;
        try {
          await wait(failuresInARow === 0 ? pollingDelayMs : recoveryBackoffMs(retryDelayMs, failuresInARow, longestFamilyPauseMs), undefined, { signal });
        } catch (error: unknown) {
          if (!signal.aborted) {
            throw error;
          }
        }
      }
    }
  }

  /** Says whether the attempt ended with an answer, which an item that is settled or given up had. */
  async #handleLease({ lease, endsEpochMs }: Leased, batch: Batch): Promise<boolean> {
    if (isUnrecoverableKey(lease.itemKey)) {
      await this.#fail({ lease, endsEpochMs }, { failureCode: unrecoverableKeyReason, failureEvidence: lease.itemKey }, null, batch);
      return false;
    }
    // A claim that took as long as the lease itself: another Worker may have the item by now.
    if (Date.now() >= endsEpochMs) {
      batch.run.leaseLost += 1;
      return false;
    }
    const handlerLease = snapshotLease(lease);
    const fencedLease = snapshotLease(lease);
    const fenced: Leased = { lease: fencedLease, endsEpochMs };
    if (lease.leftBehind === true && lease.attempt >= leftBehindWaitsFromAttempt && this.#options.handlesLeftBehind !== true) {
      await this.#putOff(fenced, batch);
      return false;
    }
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
        return false;
      }
      await this.#applyRetry(fenced, { retryDelayMs: await this.#pauseAfter(error, fenced) }, batch);
      return false;
    }

    try {
      if (outcome.cause !== null && outcome.kind !== RecoveryHandlerOutcomeKind.Fail) this.#options.reportFailure(outcome.cause.error);
      switch (outcome.kind) {
        case RecoveryHandlerOutcomeKind.Complete: {
          const written: { givenUp: RecoveryGivenUp | void } = { givenUp: undefined };
          const own = new OwnFailure();
          const settled = await this.#settle(fenced, "completed", async () =>
            await this.#store.complete(fencedLease, async (session) => { written.givenUp = await own.watch(session, outcome.apply); }), batch, { own, ifFailed: outcome.ifFailed });
          if (settled && written.givenUp) this.#options.reportFailure(new RecoveryItemGivenUpError(fencedLease.itemKey, written.givenUp.reason, written.givenUp.cause ?? null));
          return true;
        }
        case RecoveryHandlerOutcomeKind.Undecided: {
          const retryDelayMs = await this.#growingPauseMs(fenced);
          const own = new OwnFailure();
          const { apply } = outcome;
          await this.#applyRetry(
            fenced,
            apply === undefined ? { retryDelayMs } : { retryDelayMs, apply: async (session) => { await own.watch(session, apply); } },
            batch,
            { own, ifFailed: outcome.ifFailed },
          );
          return false;
        }
        case RecoveryHandlerOutcomeKind.Fail:
          await this.#fail(fenced, outcome, outcome.cause, batch);
          return true;
        default:
          throw new TypeError("recovery handler returned an unknown outcome kind");
      }
    } catch (error: unknown) {
      this.#options.reportFailure(error);
      await this.#applyRetry(fenced, { retryDelayMs: await this.#growingPauseMs(fenced) }, batch);
      return false;
    }
  }

  /**
   * Gives an item that was left behind its pause before the attempt and not after it, since a Worker that ends in the attempt pauses for
   * nobody. Otherwise the next Worker would take the item at once and end as well, and with it the work of every family. The attempt
   * after the pause is made. The pause is at least as long as a lease, or as half of the longest pause where that is shorter, in a family with short pauses
   * too, so that the others get time as well; only a moment by which the item is needed ends it before (`neededBy`). As much again is left to
   * chance, up to the longest pause: whatever was lost in one hang counts the same and would come back together each time, and with the item
   * that hangs one that only needs longer than that one.
   * How many attempts in a row were left behind is not stored, so an item that failed in other ways before waits as after one more failure.
   */
  async #putOff(leased: Leased, batch: Batch): Promise<void> {
    const { leaseDurationMs, longestItemPauseMs, random = Math.random, reportFailure, retryDelayMs } = this.#options;
    const { itemKey, attempt } = leased.lease;
    reportFailure(new RecoveryItemLeftBehindError(itemKey, attempt - 1));
    const byChanceMs = Math.min(leaseDurationMs, longestBackoffMs / 2);
    const growingMs = Math.max(byChanceMs, recoveryBackoffMs(retryDelayMs, attempt, longestItemPauseMs));
    const chance = random();
    const pauseMs = Math.min(growingMs, longestBackoffMs - byChanceMs) + Math.floor(chance * byChanceMs);
    await this.#applyRetry(leased, { retryDelayMs: await this.#beforeItIsNeeded(leased, pauseMs, chance) }, batch);
  }

  /** An attempt that lost to another transaction may well succeed soon. Any other failure may last, as an engine that takes a question and never answers does. */
  async #pauseAfter(error: unknown, leased: Leased): Promise<number> {
    return isLostToAnother(error) ? this.#options.retryDelayMs : await this.#growingPauseMs(leased);
  }

  async #growingPauseMs(leased: Leased): Promise<number> {
    const { longestItemPauseMs, retryDelayMs } = this.#options;
    return await this.#beforeItIsNeeded(leased, recoveryBackoffMs(retryDelayMs, leased.lease.attempt, longestItemPauseMs));
  }

  /**
   * `pauseMs`, or less where the item is needed before. For one that was left behind, `chance` is what was drawn for it and ends the pause
   * earlier still, as many items can have one date: by so much at most that the lease of the next attempt lasts beyond the date, or the
   * item could end one more Worker before it.
   */
  async #beforeItIsNeeded({ lease, endsEpochMs }: Leased, pauseMs: number, chance?: number): Promise<number> {
    const { itemDeadlineMs, leaseDurationMs, neededBy, reportFailure, retryDelayMs } = this.#options;
    if (neededBy === undefined || pauseMs <= retryDelayMs) return pauseMs;
    try {
      const neededByEpochMs = await withDeadline(Math.min(Date.now() + itemDeadlineMs, endsEpochMs), async () => await neededBy(lease.itemKey.slice(), chance !== undefined));
      const leftMs = neededByEpochMs === null ? 0 : neededByEpochMs - Date.now();
      const earlierMs = itemDeadlineMs + Math.floor((chance ?? 0) * (leaseDurationMs - itemDeadlineMs));
      return leftMs <= 0 ? pauseMs : Math.min(pauseMs, Math.max(retryDelayMs, leftMs - earlierMs));
    } catch (error: unknown) {
      reportFailure(error);
      return pauseMs;
    }
  }

  /** An item that is not given up after all, as another Worker has it or the write failed, leaves only the caught error to report. */
  async #fail(leased: Leased, failure: FailLeaseInput, cause: RecoveryCause, batch: Batch): Promise<void> {
    const { lease } = leased;
    if (await this.#settle(leased, "permanentlyFailed", async () => await this.#store.fail(lease, snapshotFailure(failure)), batch)) {
      this.#options.reportFailure(new RecoveryItemGivenUpError(lease.itemKey, failure.failureCode, cause));
    } else if (cause !== null) {
      this.#options.reportFailure(cause.error);
    }
  }

  async #applyRetry(
    leased: Leased,
    input: RetryLeaseInput,
    batch: Batch,
    onFailure?: OnFailure,
  ): Promise<void> {
    await this.#settle(leased, "retried", async () => await this.#store.retry(leased.lease, input), batch, onFailure);
  }

  /**
   * Writes what became of an item. A write that failed was rolled back whole, the item's domain work with it, so the item is
   * given back and tried again. Only where the connection was cut during the commit may it have been stored all the same; the
   * lease is gone then, and giving the item back changes nothing. After a wait or a race lost to another transaction the same
   * work may well succeed soon; any other failure may last as long as the item's data stay as they are, so its next attempts
   * come ever later. An item that the store refused for good is given up instead. Says whether `write` is known to be stored.
   */
  async #settle(
    leased: Leased,
    settledField: SettledField,
    write: () => Promise<LeaseMutationResult>,
    batch: Batch,
    onFailure?: OnFailure,
  ): Promise<boolean> {
    let failed: unknown;
    let failure: RecoveryItemFailure | null;
    try {
      const result = await write();
      recordMutation(result, batch.run, settledField);
      return result === LeaseMutationResult.Applied;
    } catch (error: unknown) {
      if (error instanceof RecoveryItemRefusedError) {
        await this.#fail(leased, error, { error }, batch);
        return false;
      }
      this.#options.reportFailure(error);
      failed = error;
      failure = areRefusedValues(error) ? "refusedValues" : !isLostToAnother(error) && onFailure?.own.error === error ? "threw" : null;
    }
    if (!isLostToAnother(failed) && !await this.#confirmStore(batch)) return false;
    try {
      const retryDelayMs = await this.#pauseAfter(failed, leased);
      const ifFailed = onFailure?.ifFailed;
      const input = failure === null || ifFailed === undefined ? { retryDelayMs } : { retryDelayMs, apply: async (session: PostgresqlSession) => { await ifFailed(session, failure); } };
      recordMutation(await this.#store.retry(leased.lease, input), batch.run, "retried");
    } catch (error: unknown) {
      // The lease runs out, so that the item is free again by itself.
      this.#options.reportFailure(error);
      batch.run.retried += 1;
    }
    return false;
  }

  /** Whether the store is one to work with, asked after something failed. */
  async #confirmStore(batch: Batch): Promise<boolean> {
    try {
      await this.#options.confirmStore?.();
      return true;
    } catch (error: unknown) {
      batch.run.errors += 1;
      batch.storeFailure ??= { error };
      this.#options.reportFailure(error);
      return false;
    }
  }
}

function emptyBatch(): Batch {
  return { run: { claimed: 0, completed: 0, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 }, familyFailure: null, storeFailure: null };
}

/** What was done since the last call, while attempts go on that count for the next one. */
function takeShared({ batch, claims }: Shared): Batch {
  const taken: Batch = { run: { ...batch.run }, familyFailure: claims.failure, storeFailure: batch.storeFailure };
  Object.assign(batch.run, emptyBatch().run);
  batch.storeFailure = null;
  return taken;
}

function isLostToAnother(error: unknown): boolean {
  return error instanceof RecoveryRaceLostError || isLostWait(error);
}

/**
 * Whether PostgreSQL ended a statement because of its wait for another transaction: `lock_not_available`, which the lock
 * timeout raises, or `deadlock_detected`. A `serialization_failure` does not occur at the READ COMMITTED of the runtime.
 */
function isLostWait(error: unknown): boolean {
  return error instanceof Error && "code" in error && (error.code === "55P03" || error.code === "40P01");
}

type OnFailure = Readonly<{ own: OwnFailure; ifFailed: Extract<RecoveryHandlerOutcome, { apply: unknown }>["ifFailed"] }>;

/** What the work of one write threw by itself, which no statement of it did. */
class OwnFailure {
  error: unknown = undefined;

  async watch<Applied>(session: PostgresqlSession, apply: (session: PostgresqlSession) => Promise<Applied>): Promise<Applied> {
    const ofStatements = new Set<unknown>();
    try {
      return await apply({
        query: async (query) => {
          try {
            return await session.query(query);
          } catch (error: unknown) {
            ofStatements.add(error);
            throw error;
          }
        },
      });
    } catch (error: unknown) {
      if (!ofStatements.has(error)) this.error = error;
      throw error;
    }
  }
}

/** Whether PostgreSQL refused the values of a statement: a data exception or a constraint. */
function areRefusedValues(error: unknown): boolean {
  return error instanceof Error && "code" in error && typeof error.code === "string" && /^2[23][0-9A-Z]{3}$/u.test(error.code);
}

function validateLoopOptions(options: RecoveryLoopOptions): void {
  validateBoundedInteger(options.batchSize, "batchSize", recoveryBounds.batchSize);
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
  if (options.longestItemPauseMs !== undefined) {
    validateNonnegativeBoundedInteger(options.longestItemPauseMs, "longestItemPauseMs", recoveryBounds.durationMs);
  }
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
  if (typeof options.createLeaseToken !== "function") {
    throw new TypeError("recovery createLeaseToken must be a function");
  }
  if (options.shares === undefined) {
    if (typeof options.listCandidateKeys !== "function") throw new TypeError("recovery listCandidateKeys must be a function");
  } else {
    validateBoundedInteger(options.shares.pageSize, "pageSize", recoveryBounds.candidateCount);
    validateBoundedInteger(options.shares.attemptsAtMost, "attemptsAtMost", Number.MAX_SAFE_INTEGER);
    if (options.shares.attemptsAtMost < options.concurrency) throw new RangeError("recovery attemptsAtMost must not be less than concurrency");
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
