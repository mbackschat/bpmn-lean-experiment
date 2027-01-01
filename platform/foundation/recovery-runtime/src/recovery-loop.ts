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
  RecoveryShare,
  RecoveryShares,
  RetryLeaseInput,
} from "./recovery-contracts.js";
import {
  keyText,
  snapshotFailure,
  snapshotLease,
  snapshotLeaseTerms,
  validateBoundedInteger,
  validateFamily,
  validateNonnegativeBoundedInteger,
} from "./recovery-values.js";
import { RecoveryQueue } from "./recovery-queue.js";
import type { ClaimedCandidate } from "./recovery-queue.js";
import type { RecoveryQueueCandidates } from "./recovery-queue.js";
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

/** While both are due, one of this many claims takes an item of the backlog for its first attempt. */
const claimsPerBacklog = 4;

/** Likewise one of this many takes an item that somebody asks for, so that half of the claims stay with the round. */
const claimsPerWished = 4;

/** From this attempt on an item that was left behind waits. The first repeat comes at once, as any Worker may be stopped in the middle of an attempt. */
const leftBehindWaitsFromAttempt = 3;

/** One leased item; its lease lasts at least until `endsEpochMs` on this process's clock. */
type Leased = Readonly<{ lease: RecoveryLease; endsEpochMs: number }>;

/** An attempt under way where the loop shares its places. */
type Running = { readonly share: RecoveryShare | null; readonly beganAtMs: number; readonly question: AbortController; readonly isLatest: boolean; isBeside: boolean };

/** The items of one share: a page of its list, which is asked for again once it is used up or old. */
class SharedList {
  #queue: RecoveryQueue | null = null;
  #listedAtMs = -Infinity;
  /** Whether the page is not the whole list, and whether any item of it was taken. */
  #isFull = false;
  #gave = false;

  constructor(
    private readonly list: RecoveryShare["list"],
    private readonly open: (page: Awaited<ReturnType<RecoveryShare["list"]>>) => Promise<RecoveryQueue>,
    private readonly terms: Readonly<{ pageSize: number; refreshMs: number; pollingDelayMs: number }>,
  ) {}

  async claim(latest: boolean): Promise<ClaimedCandidate | null> {
    const ageMs = performance.now() - this.#listedAtMs;
    const isDue = this.#queue === null ? (this.#isFull && this.#gave) || ageMs >= this.terms.pollingDelayMs : !this.#isFull && ageMs >= this.terms.refreshMs;
    if (isDue) {
      this.#listedAtMs = performance.now();
      const page = await this.list();
      this.#queue = await this.open(page);
      [this.#isFull, this.#gave] = [page.length >= this.terms.pageSize, false];
    }
    const claimed = this.#queue === null ? null : latest ? await this.#queue.claimLatest() : await this.#queue.claimOther();
    if (claimed === null) this.#queue = null;
    else this.#gave = true;
    return claimed;
  }
}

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
  /** How many claims in a row took no such item. It goes on from batch to batch, or a batch of one would always be for the backlog. */
  #claimsOfOthers = claimsPerBacklog - 1;
  /** Likewise for the items asked for. */
  #claimsOfUnasked = claimsPerWished - 1;
  /** The items still asked for after a reading, as text, the one read last at the end. */
  #askedAgain: readonly string[] = [];
  /** How often in a row a look for the items of these lists failed, and until when there is no other. */
  readonly #failedLooks = { listWished: { inARow: 0, againAtEpochMs: 0 }, listAtRest: { inARow: 0, againAtEpochMs: 0 } };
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
  }

  /** Claims and settles at most one configured batch, and throws where the family's list or a claim failed. */
  async runOnce(): Promise<RecoveryLoopRun> {
    const { run, familyFailure } = await this.#runBatch();
    if (familyFailure !== null) throw familyFailure.error;
    return { ...run };
  }

  async #runBatch(): Promise<Batch> {
    const batch: Batch = {
      run: { claimed: 0, completed: 0, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 },
      familyFailure: null,
      storeFailure: null,
    };
    try {
      await this.#settleItems(batch);
    } catch (error: unknown) {
      this.#options.reportFailure(error);
      batch.familyFailure = { error };
      await this.#confirmStore(batch);
    }
    return batch;
  }

  /**
   * Gives each place that is free to the next item of a share until the loop is stopped, and never waits for a batch. One claim follows
   * the other, as in a batch. Every fourth is for what somebody asks for and every fourth for the other shares in turns, as news alone could
   * fill all places for good.
   */
  async #settleShares(batch: Batch, shares: RecoveryShares): Promise<void> {
    const { concurrency, leaseDurationMs, pollingDelayMs } = this.#options;
    const open = async (keys: readonly Uint8Array[]) => await RecoveryQueue.open(this.#store, this.#options, { keys });
    const terms = { pageSize: shares.pageSize, refreshMs: shares.refreshMs, pollingDelayMs };
    const news = new SharedList(shares.news, open, terms);
    const others = shares.others.map((share) => ({ share, list: new SharedList(share.list, open, terms) }));
    const running = new Set<Running>();
    const attempts = new Set<Promise<void>>();
    const failed: { cause: RecoveryCause } = { cause: null };
    let [claims, turnOfOthers, lastTaken, hasEnded] = [0, 0, "", false];
    let wake = (): void => undefined;
    let takesLatest = false;

    const isWaiting = (one: Running) => !one.question.signal.aborted;
    const inPlaces = () => [...running].filter((one) => !one.isBeside).length;
    const of = (share: RecoveryShare) => [...running].filter((one) => one.share === share).length;
    /** Ends or moves the questions that are old, the oldest first, as `running` has them in the order in which they began. */
    const judgeOld = () => {
      const old = [...running].filter((one) => isWaiting(one) && performance.now() - one.beganAtMs >= shares.oldAfterMs);
      if (shares.oldQuestions === "beside") for (const one of old) one.isBeside = true;
      const held = shares.oldQuestions === "half" ? old : old.filter((one) => one.share?.isBeside !== true);
      const allowed = shares.oldQuestions === "half" ? Math.floor(concurrency / 2) : concurrency;
      for (const one of held.slice(0, Math.max(0, held.length - allowed))) one.question.abort();
    };
    const untilNextIsOldMs = () => {
      const [first] = [...running].filter((one) => isWaiting(one) && performance.now() - one.beganAtMs < shares.oldAfterMs);
      return first === undefined ? pollingDelayMs : Math.max(1, Math.ceil(first.beganAtMs + shares.oldAfterMs - performance.now()));
    };
    const ofOthers = async (isIn: (share: RecoveryShare) => boolean): Promise<readonly [ClaimedCandidate, RecoveryShare] | null> => {
      for (let index = 0; index < others.length; index += 1) {
        const { share, list } = others[(turnOfOthers + index) % others.length]!;
        if (!isIn(share)) continue;
        const claimed = await list.claim(false);
        if (claimed === null) continue;
        turnOfOthers = (turnOfOthers + index + 1) % others.length;
        return [claimed, share];
      }
      return null;
    };
    const next = async (hasPlace: boolean): Promise<readonly [ClaimedCandidate, RecoveryShare | null] | null> => {
      takesLatest = false;
      const beside = await ofOthers((share) => share.isBeside && of(share) < share.atMost);
      if (beside !== null || !hasPlace) return beside;
      const turn = claims % 4;
      const asked = async () => await this.#claimAsked((key) => key !== lastTaken);
      const within = async () => await ofOthers((share) => !share.isBeside && of(share) < share.atMost);
      const ofNews = async () => {
        takesLatest = shares.latestToo && [...running].filter((one) => one.isLatest && !one.isBeside).length < Math.ceil(concurrency / 2);
        const claimed = await news.claim(takesLatest);
        takesLatest &&= claimed !== null;
        return claimed;
      };
      const ofLoop = (claimed: ClaimedCandidate | null) => claimed === null ? null : [claimed, null] as const;
      return (turn === 0 ? ofLoop(await asked()) : null)
        ?? (turn === 2 ? await within() : null)
        ?? ofLoop(await ofNews())
        ?? (turn === 0 ? null : ofLoop(await asked()))
        ?? (turn === 2 ? null : await within())
        ?? await ofOthers((share) => !share.isBeside && !share.isHard)
        ?? ofLoop(await this.#claimAtRest());
    };

    try {
      while (this.#stop?.aborted !== true && failed.cause === null) {
        judgeOld();
        hasEnded = false;
        const hasPlace = inPlaces() < concurrency;
        // Read before the lease is asked for, which begins later by the database's clock.
        const endsEpochMs = Date.now() + leaseDurationMs;
        const claimed = await next(hasPlace);
        if (claimed !== null) {
          const [{ lease }, share] = claimed;
          [claims, lastTaken] = [claims + 1, keyText(lease.itemKey)];
          batch.run.claimed += 1;
          const one: Running = { share, beganAtMs: performance.now(), question: new AbortController(), isLatest: takesLatest, isBeside: share?.isBeside === true };
          running.add(one);
          const attempt = this.#handleLease({ lease, endsEpochMs }, batch, one.question.signal)
            .catch((error: unknown) => { failed.cause ??= { error }; })
            .finally(() => { running.delete(one); attempts.delete(attempt); hasEnded = true; wake(); });
          attempts.add(attempt);
          continue;
        }
        // While a place is free nothing was due, so the lists rest. Otherwise the next attempt that ends gives its place to the next item.
        const waitMs = Math.min(pollingDelayMs, untilNextIsOldMs());
        if (hasPlace) await wait(waitMs);
        else if (!hasEnded) {
          await new Promise<void>((resolve) => {
            const timer = setTimeout(resolve, waitMs);
            wake = () => { clearTimeout(timer); resolve(); };
          });
        }
      }
    } finally {
      await Promise.all(attempts);
    }
    if (failed.cause !== null) throw failed.cause.error;
  }

  async #settleItems(batch: Batch): Promise<void> {
    const { shares } = this.#options;
    if (shares !== undefined) {
      await this.#settleShares(batch, shares);
      return;
    }
    const next = this.#claims(await RecoveryQueue.open(this.#store, this.#options, await this.#candidates()), batch);
    const lanes = Array.from({ length: Math.min(this.#options.concurrency, this.#options.batchSize) }, async () => {
      for (let leased = await next(); leased !== null; leased = await next()) await this.#handleLease(leased, batch);
    });
    for (const lane of await Promise.allSettled(lanes)) {
      if (lane.status === "rejected") throw lane.reason;
    }
  }

  async #candidates(): Promise<RecoveryQueueCandidates> {
    const page = await this.#options.listCandidateKeys();
    const due = new Set(page.map(keyText));
    const backlog = (await this.#options.listBacklog?.() ?? []).filter((key) => !due.has(keyText(key)));
    return { keys: [...page, ...backlog], backlog };
  }

  /**
   * Leases the next due item of `queue` at each call, `null` once none is due or the batch is full. The claims
   * follow one another, so that a family with nothing to do costs no claim, however many attempts it may make at once.
   * An item is taken once in a batch, though its retry may be due before the batch ends; only one that is asked for may come again.
   * Once the loop is stopped none is taken any more, so that the stop waits for the attempts under way and not for the batch.
   *
   * A backlog may take longer than the others can wait, so it gets a share of the claims and not all of them. So do the items asked for.
   */
  #claims(queue: RecoveryQueue, batch: Batch): () => Promise<Leased | null> {
    const taken: string[] = [];
    let over = false;
    let earlier: Promise<unknown> = Promise.resolve();
    const claim = async (): Promise<Leased | null> => {
      if (over || this.#stop?.aborted === true || batch.run.claimed === this.#options.batchSize) return null;
      over = true;
      // Read before the lease is asked for, which begins later by the database's clock.
      const endsEpochMs = Date.now() + this.#options.leaseDurationMs;
      const claimed = await this.#claimNext(queue, taken);
      if (claimed === null) return null;
      taken.push(keyText(claimed.lease.itemKey));
      over = false;
      batch.run.claimed += 1;
      return { lease: claimed.lease, endsEpochMs };
    };
    return () => {
      const claimed = earlier.then(claim);
      earlier = claimed.catch(() => undefined);
      return claimed;
    };
  }

  /**
   * A kind whose turn it is comes before the round and otherwise after it, so that no claim is lost while anything is due.
   *
   * One reading may not be all that an item asked for needs, as a long history is read in parts. So it may have several turns in a
   * batch, which takes seconds, but never two in a row. Out of its turn it comes only if the batch has not taken it yet. So where
   * nothing else is due the batch ends and the pause follows: an instance that moves on faster than it is read would otherwise be
   * asked without one.
   */
  async #claimNext(queue: RecoveryQueue, taken: readonly string[]): Promise<ClaimedCandidate | null> {
    const backlogTurn = this.#claimsOfOthers >= claimsPerBacklog - 1;
    const askedTurn = this.#claimsOfUnasked >= claimsPerWished - 1;
    const backlog = async () => this.#count(await queue.claimUntried(), { asked: false });
    const asked = async () => this.#count(await this.#claimAsked((key) => askedTurn ? key !== taken.at(-1) : !taken.includes(key)), { asked: true });
    return (backlogTurn ? await backlog() : null)
      ?? (askedTurn ? await asked() : null)
      ?? this.#count(await queue.claimOther(), { asked: false })
      ?? (backlogTurn ? null : await backlog())
      ?? (askedTurn ? null : await asked())
      ?? await this.#claimAtRest();
  }

  async #claimAtRest(): Promise<ClaimedCandidate | null> {
    const keys = await this.#looked("listAtRest");
    return keys.length === 0 ? null : await (await RecoveryQueue.openAsked(this.#store, this.#options, keys)).claim(true);
  }

  /** What `kind` names. A look that fails is reported, and the next one follows after a pause, which grows while the looks fail. */
  async #looked(kind: "listWished" | "listAtRest"): Promise<readonly Uint8Array[]> {
    const { [kind]: list } = this.#options;
    if (list === undefined || Date.now() < this.#failedLooks[kind].againAtEpochMs) return [];
    try {
      const keys = await list();
      this.#failedLooks[kind] = { inARow: 0, againAtEpochMs: 0 };
      return keys;
    } catch (error: unknown) {
      this.#options.reportFailure(error);
      const inARow = this.#failedLooks[kind].inARow + 1;
      this.#failedLooks[kind] = { inARow, againAtEpochMs: Date.now() + recoveryBackoffMs(this.#options.retryDelayMs, inARow) };
      return [];
    }
  }

  #count(claimed: ClaimedCandidate | null, { asked }: Readonly<{ asked: boolean }>): ClaimedCandidate | null {
    if (claimed === null) return null;
    this.#claimsOfOthers = claimed.firstReading && !asked ? 0 : this.#claimsOfOthers + 1;
    this.#claimsOfUnasked = asked ? 0 : this.#claimsOfUnasked + 1;
    return claimed;
  }

  /**
   * Leases an item that is asked for now, as whoever asks waits for the answer and a batch may take seconds. A look that fails keeps no
   * other item from its claim, which itself tells whether the store is at fault.
   *
   * A reading that was not enough leaves no trace in the lease, so the loop itself remembers whose turn it was. Otherwise the item
   * asked for first would take every turn for as long as it is asked for.
   */
  async #claimAsked(mayCome: (key: string) => boolean): Promise<ClaimedCandidate | null> {
    const keys = await this.#looked("listWished");
    const asked = new Set(keys.map(keyText));
    this.#askedAgain = this.#askedAgain.filter((key) => asked.has(key));
    const turn = (key: Uint8Array) => this.#askedAgain.indexOf(keyText(key));
    const next = keys.filter((key) => mayCome(keyText(key))).toSorted((left, right) => turn(left) - turn(right));
    if (next.length === 0) return null;
    const claimed = await (await RecoveryQueue.openAsked(this.#store, this.#options, next)).claimUntried();
    if (claimed !== null) {
      const key = keyText(claimed.lease.itemKey);
      this.#askedAgain = [...this.#askedAgain.filter((other) => other !== key), key];
    }
    return claimed;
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
    let failuresInARow = 0;
    while (!signal.aborted) {
      const { run, familyFailure, storeFailure } = await this.#runBatch();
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

  async #handleLease({ lease, endsEpochMs }: Leased, batch: Batch, endQuestion?: AbortSignal): Promise<void> {
    if (isUnrecoverableKey(lease.itemKey)) {
      await this.#fail({ lease, endsEpochMs }, { failureCode: unrecoverableKeyReason, failureEvidence: lease.itemKey }, null, batch);
      return;
    }
    // A claim that took as long as the lease itself: another Worker may have the item by now.
    if (Date.now() >= endsEpochMs) {
      batch.run.leaseLost += 1;
      return;
    }
    const handlerLease = snapshotLease(lease);
    const fencedLease = snapshotLease(lease);
    const fenced: Leased = { lease: fencedLease, endsEpochMs };
    if (lease.leftBehind === true && lease.attempt >= leftBehindWaitsFromAttempt && this.#options.handlesLeftBehind !== true) {
      await this.#putOff(fenced, batch);
      return;
    }
    let outcome: RecoveryHandlerOutcome;
    let writesUnderWay = 0;
    try {
      outcome = await withDeadline(
        Math.min(Date.now() + this.#options.itemDeadlineMs, endsEpochMs),
        async (signal, deadlineEpochMs) =>
          await this.#options.handle(handlerLease, {
            signal,
            ...(endQuestion === undefined ? {} : { endQuestion }),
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
      await this.#applyRetry(fenced, { retryDelayMs: await this.#pauseAfter(error, fenced) }, batch);
      return;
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
          return;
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
          return;
        }
        case RecoveryHandlerOutcomeKind.Fail:
          await this.#fail(fenced, outcome, outcome.cause, batch);
          return;
        default:
          throw new TypeError("recovery handler returned an unknown outcome kind");
      }
    } catch (error: unknown) {
      this.#options.reportFailure(error);
      await this.#applyRetry(fenced, { retryDelayMs: await this.#growingPauseMs(fenced) }, batch);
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
