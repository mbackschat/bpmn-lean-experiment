import { longestLeaseWaitMs } from "./recovery-backoff.js";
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
  /** What a family's items wait after an attempt that settled nothing (`RecoveryLoopOptions`), for a queue of such a family. */
  retryDelayMs?: number;
  longestItemPauseMs?: number;
  createLeaseToken: () => string;
}>;

/**
 * The candidates of one page in the order in which they became due, read once. Each claim offers the database only the first
 * few of them, so the work for a page grows evenly with its items; to order all of them anew for each item would let it grow with
 * their square.
 *
 * The order is only a proposal, and the claim judges by the row as it is then. An item that another Worker holds, settled or put
 * off meanwhile is passed over for good, as the next page has it again. One that becomes due later keeps the place that its time
 * gives it, behind every item due before.
 */
export class RecoveryQueue {
  readonly #store: RecoveryLeaseStore;
  readonly #options: RecoveryQueueOptions;
  /** By the clock of this process, which only moves forward. */
  readonly #readAtMs: number;
  #waiting: readonly WaitingCandidate[];

  private constructor(store: RecoveryLeaseStore, options: RecoveryQueueOptions, waiting: readonly WaitingCandidate[]) {
    this.#store = store;
    this.#options = options;
    this.#readAtMs = performance.now();
    this.#waiting = waiting;
  }

  static async open(store: RecoveryLeaseStore, options: RecoveryQueueOptions, keys: readonly Uint8Array[]): Promise<RecoveryQueue> {
    return new RecoveryQueue(store, options, await store.enqueueCandidates({ family: options.family, candidateKeys: keys, longestWaitMs: longestLeaseWaitMs(options) }));
  }

  /** The items that somebody asks for, in the order of `keys` and not in the one in which they became due. */
  static async openAsked(store: RecoveryLeaseStore, options: RecoveryQueueOptions, keys: readonly Uint8Array[]): Promise<RecoveryQueue> {
    const listed = await store.enqueueCandidates({ family: options.family, candidateKeys: keys, sparesAbandoned: true, longestWaitMs: longestLeaseWaitMs(options) });
    const waiting = new Map(listed.map((each) => [keyText(each.itemKey), each]));
    return new RecoveryQueue(store, options, keys.flatMap((key) => waiting.get(keyText(key)) ?? []));
  }

  /** Takes out the items of `keys`, which are given as text. */
  leaveOut(keys: ReadonlySet<string>): void {
    if (keys.size > 0) this.#waiting = this.#waiting.filter(({ itemKey }) => !keys.has(keyText(itemKey)));
  }

  /** Leases the item that has been due longest, `null` where none is due. */
  async claim(): Promise<RecoveryLease | null> {
    return await this.#claimFrom(false, (due) => due.slice(0, offeredPerClaim));
  }

  /** Leases the one that became due last. */
  async claimLatest(): Promise<RecoveryLease | null> {
    return await this.#claimFrom(false, (due) => due.slice(-offeredPerClaim).toReversed());
  }

  /** Leases the first one that still had no attempt. */
  async claimUntried(): Promise<RecoveryLease | null> {
    return await this.#claimFrom(true, (due) => due.filter(({ attempts }) => attempts === 0).slice(0, offeredPerClaim));
  }

  async #claimFrom(firstAttempt: boolean, choose: (due: readonly WaitingCandidate[]) => readonly WaitingCandidate[]): Promise<RecoveryLease | null> {
    for (;;) {
      const sinceReadMs = performance.now() - this.#readAtMs;
      const offered = choose(this.#waiting.filter(({ dueInMs }) => dueInMs <= sinceReadMs));
      if (offered.length === 0) return null;
      const { family, workerId, leaseDurationMs, createLeaseToken } = this.#options;
      const itemKeys = offered.map(({ itemKey }) => itemKey);
      const lease = await this.#store.claimFirst({
        family, itemKeys, firstAttempt, workerId, leaseDurationMs, longestWaitMs: longestLeaseWaitMs(this.#options), leaseToken: createLeaseToken(),
      });
      const taken = lease === null ? offered.length : itemKeys.map(keyText).indexOf(keyText(lease.itemKey)) + 1;
      const tried = new Set(offered.slice(0, taken));
      this.#waiting = this.#waiting.filter((candidate) => !tried.has(candidate));
      if (lease !== null) return lease;
    }
  }
}
