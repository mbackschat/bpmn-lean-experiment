import type { RecoveryLease, RecoveryLeaseStore, WaitingCandidate } from "./recovery-contracts.js";
import { keyText } from "./recovery-values.js";

/**
 * How many of the first due items one claim offers. It takes one of them, so more than one only spares a claim for each item that
 * another Worker took meanwhile.
 */
const offeredPerClaim = 8;

export type RecoveryQueueOptions = Readonly<{
  family: string;
  workerId: Uint8Array;
  leaseDurationMs: number;
  createLeaseToken: () => string;
}>;

export type RecoveryQueueCandidates = Readonly<{
  keys: readonly Uint8Array[];
  /** Which of `keys` have a share of the claims of their own. */
  backlog?: readonly Uint8Array[];
}>;

/** One leased item; `firstReading` says that it is of the backlog and this is its first attempt. */
export type ClaimedCandidate = Readonly<{ lease: RecoveryLease; firstReading: boolean }>;

/**
 * The candidates of one batch in the order in which they became due, read once. Each claim offers the database only the first
 * few of them, so the work for a batch grows evenly with its items; to order all of them anew for each item would let it grow with
 * their square.
 *
 * The order is only a proposal, and the claim judges by the row as it is then. An item that another Worker holds, settled or put
 * off meanwhile is passed over for good, as the next batch has it again. One that becomes due later keeps the place that its time
 * gives it, behind every item due before.
 */
export class RecoveryQueue {
  readonly #store: RecoveryLeaseStore;
  readonly #options: RecoveryQueueOptions;
  /** By the clock of this process, which only moves forward. */
  readonly #readAtMs: number;
  /** Items of the backlog that had no attempt yet, and all others. */
  readonly #firstReadings: WaitingCandidate[] = [];
  readonly #others: WaitingCandidate[] = [];

  private constructor(store: RecoveryLeaseStore, options: RecoveryQueueOptions, waiting: readonly WaitingCandidate[], backlog: readonly Uint8Array[]) {
    this.#store = store;
    this.#options = options;
    this.#readAtMs = performance.now();
    const untried = new Set(backlog.map(keyText));
    for (const candidate of waiting) {
      (candidate.attempts === 0 && untried.has(keyText(candidate.itemKey)) ? this.#firstReadings : this.#others).push(candidate);
    }
  }

  static async open(store: RecoveryLeaseStore, options: RecoveryQueueOptions, { keys, backlog = [] }: RecoveryQueueCandidates): Promise<RecoveryQueue> {
    return new RecoveryQueue(store, options, await store.enqueueCandidates({ family: options.family, candidateKeys: keys }), backlog);
  }

  /** The items that somebody asks for, for `claimUntried`, in the order of `keys` and not in the one in which they became due. */
  static async openAsked(store: RecoveryLeaseStore, options: RecoveryQueueOptions, keys: readonly Uint8Array[]): Promise<RecoveryQueue> {
    const waiting = new Map((await store.enqueueCandidates({ family: options.family, candidateKeys: keys, sparesAbandoned: true })).map((each) => [keyText(each.itemKey), each]));
    return new RecoveryQueue(store, options, keys.flatMap((key) => waiting.get(keyText(key)) ?? []), keys);
  }

  /**
   * Leases the item that has been due longest, `null` where none is due. On their `turn` the first readings come before all others,
   * and otherwise after them. An item whose first attempt failed may take the whole deadline each time, so it waits like the others.
   */
  async claim(turn: boolean): Promise<ClaimedCandidate | null> {
    return (turn ? await this.claimUntried() : null) ?? await this.claimOther() ?? (turn ? null : await this.claimUntried());
  }

  /** Leases the first of the first readings that is due and still had no attempt. */
  async claimUntried(): Promise<ClaimedCandidate | null> {
    const lease = await this.#claimFrom(this.#firstReadings, true);
    return lease === null ? null : { lease, firstReading: true };
  }

  /** Leases the first of all others that is due. */
  async claimOther(): Promise<ClaimedCandidate | null> {
    const lease = await this.#claimFrom(this.#others, false);
    return lease === null ? null : { lease, firstReading: false };
  }

  /** Leases the one of all others that became due last. */
  async claimLatest(): Promise<ClaimedCandidate | null> {
    for (;;) {
      const sinceReadMs = performance.now() - this.#readAtMs;
      const end = this.#others.findLastIndex(({ dueInMs }) => dueInMs <= sinceReadMs) + 1;
      if (end === 0) return null;
      const from = Math.max(0, end - offeredPerClaim);
      const offered = this.#others.slice(from, end).map(({ itemKey }) => itemKey).toReversed();
      const { family, workerId, leaseDurationMs, createLeaseToken } = this.#options;
      const lease = await this.#store.claimFirst({ family, itemKeys: offered, firstAttempt: false, workerId, leaseDurationMs, leaseToken: createLeaseToken() });
      const tried = lease === null ? offered.length : offered.findIndex((key) => keyText(key) === keyText(lease.itemKey)) + 1;
      this.#others.splice(end - tried, tried);
      if (lease !== null) return { lease, firstReading: false };
    }
  }

  async #claimFrom(waiting: WaitingCandidate[], firstAttempt: boolean): Promise<RecoveryLease | null> {
    for (;;) {
      const sinceReadMs = performance.now() - this.#readAtMs;
      const first = waiting.slice(0, offeredPerClaim);
      const offered = first.filter(({ dueInMs }) => dueInMs <= sinceReadMs).map(({ itemKey }) => itemKey);
      if (offered.length === 0) return null;
      const { family, workerId, leaseDurationMs, createLeaseToken } = this.#options;
      const lease = await this.#store.claimFirst({ family, itemKeys: offered, firstAttempt, workerId, leaseDurationMs, leaseToken: createLeaseToken() });
      const offeredKeys = offered.map(keyText);
      const tried = new Set(lease === null ? offeredKeys : offeredKeys.slice(0, offeredKeys.indexOf(keyText(lease.itemKey)) + 1));
      waiting.splice(0, first.length, ...first.filter(({ itemKey }) => !tried.has(keyText(itemKey))));
      if (lease !== null) return lease;
    }
  }
}
