/** Stand-ins for the leases of the shared database, and the options of a loop over them. */
import assert from "node:assert/strict";

import { LeaseMutationResult, RecoveryHandlerOutcomeKind } from "../../dist/index.js";
import type { ClaimFirstInput, EnqueueCandidatesInput, FailLeaseInput, RecoveryLease, RecoveryLeaseStore, RecoveryLoopOptions, RetryLeaseInput, WaitingCandidate } from "../../dist/index.js";

/** What a claim says beside its keys. */
export const terms = { firstAttempt: false, leaseDurationMs: 1_000, workerId: Uint8Array.of(1), leaseToken: "00000000-0000-4000-8000-000000000001" };

/** Of a loop that takes its items from one list. */
type OneListOptions = Extract<RecoveryLoopOptions, { shares?: undefined }>;

export function loopOptions(
  overrides: Partial<OneListOptions> = {},
): OneListOptions {
  return {
    family: "ordinary-test",
    workerId: Uint8Array.of(9),
    batchSize: 10,
    leaseDurationMs: 1_000,
    itemDeadlineMs: 100,
    retryDelayMs: 50,
    concurrency: 1,
    pollingDelayMs: 10,
    createLeaseToken: () => "00000000-0000-4000-8000-000000000001",
    listCandidateKeys: async () => [Uint8Array.of(1)] as never,
    handle: async () => ({
      kind: RecoveryHandlerOutcomeKind.Complete,
      apply: async () => undefined,
      cause: null,
    }),
    reportFailure: () => undefined,
    ...overrides,
  };
}

export function lease(id: number): RecoveryLease {
  return {
    family: "ordinary-test",
    itemKey: Uint8Array.of(id),
    leaseToken: `00000000-0000-4000-8000-${id.toString().padStart(12, "0")}`,
    workerId: Uint8Array.of(9),
    leaseExpiresAtEpochMs: 1,
    attempt: 1,
  };
}

export const keyId = (key: Uint8Array): string => Buffer.from(key).toString("hex");

/** Keeps a queue as the database does: a candidate gets its place when it is first supplied and a new one after it was completed. */
export class QueueStore implements RecoveryLeaseStore {
  readonly #queue: string[] = [];
  readonly #attempts = new Map<string, number>();

  async enqueueCandidates({ candidateKeys }: EnqueueCandidatesInput): Promise<readonly WaitingCandidate[]> {
    const supplied = new Map(candidateKeys.map((key) => [keyId(key), key]));
    for (const id of supplied.keys()) if (!this.#queue.includes(id)) this.#queue.push(id);
    return this.#queue.filter((id) => supplied.has(id)).map((id) => ({ itemKey: supplied.get(id)!, dueInMs: 0, attempts: this.#attempts.get(id) ?? 0 }));
  }

  async claimFirst({ itemKeys, firstAttempt }: ClaimFirstInput): Promise<RecoveryLease | null> {
    const itemKey = itemKeys.find((key) => this.#queue.includes(keyId(key)) && !(firstAttempt && this.#attempts.has(keyId(key))));
    if (itemKey === undefined) return null;
    const id = keyId(itemKey);
    this.#queue.splice(this.#queue.indexOf(id), 1);
    const attempt = (this.#attempts.get(id) ?? 0) + 1;
    this.#attempts.set(id, attempt);
    return { ...lease(1), itemKey, attempt };
  }

  async retry({ itemKey }: RecoveryLease): Promise<LeaseMutationResult> {
    this.#queue.push(keyId(itemKey));
    return LeaseMutationResult.Applied;
  }

  async complete({ itemKey }: RecoveryLease, apply: Parameters<RecoveryLeaseStore["complete"]>[1]): Promise<LeaseMutationResult> {
    this.#attempts.delete(keyId(itemKey));
    await apply({ query: async () => ({ rows: [], rowCount: 0 }) });
    return LeaseMutationResult.Applied;
  }

  applyWhileOwned = async () => assert.fail("no intermediate write");
  fail = async () => assert.fail("no failure");
}

/** Leases each of `leases` once, whatever was listed. */
export class FakeLeaseStore implements RecoveryLeaseStore {
  readonly #leases: RecoveryLease[];
  claimOpen = false;
  /** The transactions of outcomes under way, and how many were begun in all. */
  outcomeTransactions = 0;
  outcomeWrites = 0;
  maximumOutcomeTransactions = 0;
  readonly intermediateLeaseTokens: string[] = [];
  readonly retryDelaysMs: number[] = [];
  readonly failures: FailLeaseInput[] = [];
  /** What the next transactions of outcomes fail with. */
  readonly outcomeErrors: Error[] = [];

  constructor(leases: readonly RecoveryLease[]) {
    this.#leases = [...leases];
  }

  async enqueueCandidates(): Promise<readonly WaitingCandidate[]> {
    return this.#leases.map(({ itemKey, attempt }) => ({ itemKey, dueInMs: 0, attempts: attempt - 1 }));
  }

  async claimFirst({ itemKeys }: ClaimFirstInput): Promise<RecoveryLease | null> {
    this.claimOpen = true;
    await Promise.resolve();
    this.claimOpen = false;
    const place = this.#leases.findIndex((held) => itemKeys.some((key) => keyId(key) === keyId(held.itemKey)));
    return place < 0 ? null : this.#leases.splice(place, 1)[0]!;
  }

  async complete(
    _lease: RecoveryLease,
    apply: Parameters<RecoveryLeaseStore["complete"]>[1],
  ): Promise<LeaseMutationResult> {
    return await this.#inOutcomeTransaction(async () => {
      await apply({ query: async () => ({ rows: [], rowCount: 0 }) });
    });
  }

  async applyWhileOwned(
    claimed: RecoveryLease,
    apply: Parameters<RecoveryLeaseStore["applyWhileOwned"]>[1],
  ): Promise<LeaseMutationResult> {
    this.intermediateLeaseTokens.push(claimed.leaseToken);
    return await this.#inOutcomeTransaction(async () => {
      await apply({ query: async () => ({ rows: [], rowCount: 0 }) });
    });
  }

  async retry(
    _lease: RecoveryLease,
    { retryDelayMs, apply }: RetryLeaseInput,
  ): Promise<LeaseMutationResult> {
    this.retryDelaysMs.push(retryDelayMs);
    return await this.#inOutcomeTransaction(async () => {
      await apply?.({ query: async () => ({ rows: [], rowCount: 0 }) });
    });
  }

  async fail(
    _lease: RecoveryLease,
    input: FailLeaseInput,
  ): Promise<LeaseMutationResult> {
    this.failures.push(input);
    return await this.#inOutcomeTransaction(async () => undefined);
  }

  async #inOutcomeTransaction(run: () => Promise<void>): Promise<LeaseMutationResult> {
    this.outcomeTransactions += 1;
    this.outcomeWrites += 1;
    this.maximumOutcomeTransactions = Math.max(
      this.maximumOutcomeTransactions,
      this.outcomeTransactions,
    );
    try {
      const refused = this.outcomeErrors.shift();
      if (refused !== undefined) throw refused;
      await run();
      return LeaseMutationResult.Applied;
    } finally {
      this.outcomeTransactions -= 1;
    }
  }
}

/** Keeps the leases as the database does by the clock of this process: what is under way is nobody else's, and what was given back waits for its pause. */
export class ClockedStore implements RecoveryLeaseStore {
  readonly #rows = new Map<string, { itemKey: Uint8Array; dueAt: number; attempts: number; isLeased: boolean }>();

  /** The items whose attempts settled nothing and that are due again. */
  unsettled(): Uint8Array[] {
    return this.#due().filter(({ attempts }) => attempts > 0).map(({ itemKey }) => itemKey);
  }

  /** How many items have a row. */
  get size(): number {
    return this.#rows.size;
  }

  /** Whether nobody has the item and no attempt of it stayed without a result, as the list of the news has it. */
  isNew(itemKey: Uint8Array): boolean {
    return (this.#rows.get(keyId(itemKey))?.attempts ?? 0) === 0;
  }

  async enqueueCandidates({ candidateKeys }: EnqueueCandidatesInput): Promise<readonly WaitingCandidate[]> {
    for (const itemKey of candidateKeys) if (!this.#rows.has(keyId(itemKey))) this.#rows.set(keyId(itemKey), { itemKey, dueAt: Date.now(), attempts: 0, isLeased: false });
    return candidateKeys.map((key) => this.#rows.get(keyId(key))!).toSorted((left, right) => left.dueAt - right.dueAt)
      .map(({ itemKey, dueAt, attempts }) => ({ itemKey, attempts, dueInMs: Math.max(0, dueAt - Date.now()) }));
  }

  async claimFirst({ itemKeys, firstAttempt }: ClaimFirstInput): Promise<RecoveryLease | null> {
    const due = this.#due();
    const row = itemKeys.map((key) => due.find(({ itemKey }) => keyId(itemKey) === keyId(key))).find((each) => each !== undefined && !(firstAttempt && each.attempts > 0));
    if (row === undefined) return null;
    row.isLeased = true;
    row.attempts += 1;
    return { ...lease(1), itemKey: row.itemKey, attempt: row.attempts };
  }

  async complete({ itemKey }: RecoveryLease, apply: Parameters<RecoveryLeaseStore["complete"]>[1]): Promise<LeaseMutationResult> {
    await apply({ query: async () => ({ rows: [], rowCount: 0 }) });
    this.#rows.delete(keyId(itemKey));
    return LeaseMutationResult.Applied;
  }

  async retry({ itemKey }: RecoveryLease, { retryDelayMs }: RetryLeaseInput): Promise<LeaseMutationResult> {
    Object.assign(this.#rows.get(keyId(itemKey))!, { isLeased: false, dueAt: Date.now() + retryDelayMs });
    return LeaseMutationResult.Applied;
  }

  applyWhileOwned = async () => assert.fail("no intermediate write");
  fail = async () => assert.fail("no failure");

  #due() {
    return [...this.#rows.values()].filter(({ isLeased, dueAt }) => !isLeased && dueAt <= Date.now()).toSorted((left, right) => left.dueAt - right.dueAt);
  }
}
