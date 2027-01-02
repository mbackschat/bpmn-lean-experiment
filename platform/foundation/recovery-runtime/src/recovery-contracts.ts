import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

import type { FailureReport } from "./failure-report.js";

export const recoveryBounds = Object.freeze({
  familyBytes: 128,
  itemKeyBytes: 4_096,
  workerIdBytes: 1_024,
  candidateCount: 10_000,
  batchSize: 1_000,
  offeredKeys: 100,
  durationMs: 86_400_000,
  concurrency: 1_000,
  failureCodeBytes: 128,
  failureEvidenceBytes: 4_096,
});

export type RecoveryLease = Readonly<{
  family: string;
  itemKey: Uint8Array;
  leaseToken: string;
  workerId: Uint8Array;
  leaseExpiresAtEpochMs: number;
  attempt: number;
  /** Whether the attempt before wrote nothing until its lease ran out, as one whose Worker ended does. */
  leftBehind?: boolean;
}>;

export type EnqueueCandidatesInput = Readonly<{
  family: string;
  candidateKeys: readonly Uint8Array[];
  /** How far ahead the time of a row can be (`longestLeaseWaitMs`), five minutes when absent. */
  longestWaitMs?: number;
  /**
   * Leaves the family's abandoned rows as they are. After a long outage the items of a batch under way look abandoned to whoever
   * does not name them, and would lose their places and their counts of attempts.
   */
  sparesAbandoned?: boolean;
}>;

/** An item that is due, or will be `dueInMs` after it was read. `attempts` counts those since it last completed. */
export type WaitingCandidate = Readonly<{ itemKey: Uint8Array; dueInMs: number; attempts: number }>;

export type ClaimFirstInput = Readonly<{
  family: string;
  /** What the claim chooses from, at most `recoveryBounds.offeredKeys`, the first one before the others. */
  itemKeys: readonly Uint8Array[];
  /** Whether only an item that had no attempt yet is taken. */
  firstAttempt: boolean;
  /** As for `EnqueueCandidatesInput`. */
  longestWaitMs?: number;
  leaseDurationMs: number;
  workerId: Uint8Array;
  leaseToken: string;
}>;

export enum LeaseMutationResult {
  Applied = "applied",
  LeaseLost = "leaseLost",
}

export type RetryLeaseInput = Readonly<{
  retryDelayMs: number;
  /** Database-only domain work that commits with the lease's return. */
  apply?: RecoveryDatabaseApply;
}>;

export type FailLeaseInput = Readonly<{
  failureCode: string;
  failureEvidence: Uint8Array;
}>;

export type RecoveryDatabaseApply = (
  session: PostgresqlSession,
) => Promise<void>;

/**
 * Owns private lease transitions only. `claimFirst` commits before returning; outcome methods
 * compare the exact token and never invoke a completion callback after ownership is lost.
 */
export interface RecoveryLeaseStore {
  /** Gives each candidate a place in the family's queue and tells all of them in its order, the ones given up for good left out. */
  enqueueCandidates(input: EnqueueCandidatesInput): Promise<readonly WaitingCandidate[]>;
  /** Leases the first of the items that is due and that nobody else holds; `null` where there is none. */
  claimFirst(input: ClaimFirstInput): Promise<RecoveryLease | null>;
  applyWhileOwned(
    lease: RecoveryLease,
    apply: RecoveryDatabaseApply,
  ): Promise<LeaseMutationResult>;
  complete(
    lease: RecoveryLease,
    apply: RecoveryDatabaseApply,
  ): Promise<LeaseMutationResult>;
  retry(
    lease: RecoveryLease,
    input: RetryLeaseInput,
  ): Promise<LeaseMutationResult>;
  fail(
    lease: RecoveryLease,
    input: FailLeaseInput,
  ): Promise<LeaseMutationResult>;
}

/**
 * What an attempt makes of its item. `Complete` ends the lease and with it the count of attempts, so an item that is still
 * a candidate afterwards is asked for again at the next poll, without end. An item the attempt could not decide is
 * therefore `Undecided`: it keeps its lease row, and the loop lets it wait longer after every attempt, up to the family's
 * `longestItemPauseMs`. So does an item whose attempt threw.
 *
 * The count is of leases taken since the item last completed, not of questions the engine was asked: a handler that threw
 * and a lease that expired raise it as well. An item that turns out undecided only after many of those, as
 * after an outage, therefore waits the longest delay at once.
 */
export enum RecoveryHandlerOutcomeKind {
  Complete = "complete",
  Undecided = "undecided",
  Fail = "fail",
}

/**
 * The error an attempt caught and answered with an outcome, `null` where it caught none. Every outcome says which, so that
 * no attempt can lose a cause unseen. The loop reports it; it is never stored.
 */
export type RecoveryCause = Readonly<{ error: unknown }> | null;

/** That a write ended its item for good without what the item was for. `reason` is one of a few fixed codes and quotes nothing stored. */
export type RecoveryGivenUp = Readonly<{ reason: string; cause?: RecoveryCause }>;

/**
 * How a write failed for its item alone: PostgreSQL refused its values (classes 22 and 23 of its error codes), or its own work threw
 * between two statements. A statement that failed in any other way tells of the database, which every item would meet.
 */
export type RecoveryItemFailure = "refusedValues" | "threw";

/**
 * `ifFailed` is written with the return of the item where `apply` failed for the item alone: it may stay so for good, and this is what
 * somebody can learn of it. Any other failure may pass by itself.
 */
type WrittenOutcome<Applied> = Readonly<{
  apply: (session: PostgresqlSession) => Promise<Applied>; ifFailed?: (session: PostgresqlSession, failure: RecoveryItemFailure) => Promise<void>;
}>;

export type RecoveryHandlerOutcome = Readonly<{ cause: RecoveryCause }> & (
  | Readonly<{ kind: RecoveryHandlerOutcomeKind.Complete }> & WrittenOutcome<RecoveryGivenUp | void>
  | Readonly<{ kind: RecoveryHandlerOutcomeKind.Undecided }> & Partial<WrittenOutcome<void>>
  | Readonly<{
      kind: RecoveryHandlerOutcomeKind.Fail;
      failureCode: string;
      failureEvidence: Uint8Array;
    }>
);

/** A process-clock handler deadline and cooperative signal, never a PostgreSQL cancellation promise. */
export type RecoveryHandlerContext = Readonly<{
  deadlineEpochMs: number;
  signal: AbortSignal;
  /** Begins no write once the attempt's time is over, and says then that the lease is lost. */
  applyWhileOwned: (apply: RecoveryDatabaseApply) => Promise<LeaseMutationResult>;
}>;

declare const pagedByRecoveryRuntime: unique symbol;

/**
 * One bounded candidate page, which only `RecoveryCandidatePager` makes: a loop takes nothing else, so
 * no family can page in a way that keeps part of its population from its turn. With `holdsBack` the list has more items, which it names only once
 * others have their answer (`RecoveryCandidatePopulation`).
 */
export type RecoveryCandidatePage = readonly Uint8Array[] & Readonly<{ [pagedByRecoveryRuntime]: true; holdsBack?: true }>;

/**
 * How a loop shares its places among several lists of due items, instead of taking one page after the other as a batch. An item that gets
 * no answer then holds up none of any list for longer than half a second, and a list that fails stops its own items alone. A full page of
 * which only such items are left is given up for the next one.
 *
 * An item that gets its answer late is not given up before its attempt ends, so more attempts are under way than there are places: as a rule
 * twice as many at most (`RecoveryPlaces`), and `attemptsAtMost` in any case.
 */
export type RecoveryShares = Readonly<{
  /**
   * The items that come first and may have every place. Those of a page that became due last and those that have waited longest take turns, so
   * that neither what is new waits behind many that get no answer, nor what is old while more and more comes in.
   */
  listNews: () => Promise<RecoveryCandidatePage>;
  /** The items whose last attempt settled nothing, which the other lists may leave out. One is tried at a time, beside the places, and more in free places once one of them was answered. */
  listUnsettled: () => Promise<RecoveryCandidatePage>;
  /** The others. One of four claims is for them in turns, and those of one list hold `places` at most while others are due. */
  listOthers: readonly Readonly<{ list: () => Promise<RecoveryCandidatePage>; places: number }>[];
  /**
   * Which items somebody asks to be read now, the one asked for first at the front, whether or not another list has them. One of four
   * claims is for them. It is asked anew at each such claim, and
   * the lease rows of all that it names are then looked up, so it must be cheap, short and leave out an item that was read since.
   * One whose reading fails keeps its pause and then waits like the others, and one that is named again after its reading has its
   * next turn after all others named.
   */
  listWished: () => Promise<RecoveryCandidatePage>;
  /**
   * Which items to take while nothing else is due, the one to be taken first at the front, for work that has a pace of its own: it is asked
   * anew before each such claim, and one of what it names is taken.
   */
  listAtRest: () => Promise<RecoveryCandidatePage>;
  /** How many items a page of `listNews` or `listOthers` has at most, so that one of fewer is known to be the whole list. */
  pageSize: number;
  /** The most attempts under way at once. Where it is no more than `concurrency`, an item without an answer holds its place, as in a batch. */
  attemptsAtMost: number;
}>;

/** Where a loop takes its items from: page by page from the one list `listCandidateKeys`, or as `shares` say. */
export type RecoveryCandidateSource =
  | Readonly<{ listCandidateKeys: () => Promise<RecoveryCandidatePage>; shares?: undefined }>
  | Readonly<{ shares: RecoveryShares; listCandidateKeys?: undefined }>;

export type RecoveryLoopOptions = RecoveryCandidateSource & Readonly<{
  family: string;
  workerId: Uint8Array;
  batchSize: number;
  leaseDurationMs: number;
  itemDeadlineMs: number;
  retryDelayMs: number;
  /** The longest pause of an item that was not settled, five minutes when absent; shorter where many wait for the one item. */
  longestItemPauseMs?: number;
  concurrency: number;
  pollingDelayMs: number;
  createLeaseToken: () => string;
  /** At least 0 and less than 1, `Math.random` without it. */
  random?: () => number;
  handle: (
    lease: RecoveryLease,
    context: RecoveryHandlerContext,
  ) => Promise<RecoveryHandlerOutcome>;
  /**
   * The moment by which an item has to be done, after which its work is lost or means something else, as a start planned for a date, and
   * `null` where there is none. It is asked before each pause longer than the family's first one. A pause then ends one attempt's time
   * before that moment at the latest. An item that ends its Workers so gets one attempt earlier and no more, as its lease then lasts longer
   * than what is left. So with `isLeftBehind`, where the pause is for such an item, name no moment that others follow, as the dates of a timer
   * do: each would end the pause anew, and one Worker after another. Where it fails, its error is told and the pause keeps its length.
   */
  neededBy?: (itemKey: Uint8Array, isLeftBehind: boolean) => Promise<number | null>;
  /** Asked after a list, a claim or a write failed, and throws where the store is not one that this program can work with. Without it none is taken for that. */
  confirmStore?: () => Promise<void>;
  /**
   * Whether `handle` itself sees to an item with `leftBehind`, for a family that stores how many attempts in a row settled nothing.
   * For any other the loop has such an item wait from the third attempt on.
   */
  handlesLeftBehind?: boolean;
  /**
   * Told each error the loop or a handler caught, before the item is settled, and a `RecoveryItemGivenUpError` once for each
   * item that is given up for good, after that is stored; the error behind it is then its cause and has no report of its
   * own. Told a `RecoveryItemLeftBehindError` each time the loop has an item wait that was left behind. What it throws changes nothing.
   */
  reportFailure: FailureReport;
}>;

export type RecoveryLoopRun = Readonly<{
  claimed: number;
  completed: number;
  /** Items that are taken again, those whose write failed too: after their delay, or after their lease where nothing could be written of them. */
  retried: number;
  permanentlyFailed: number;
  leaseLost: number;
  errors: number;
}>;

/**
 * `run.errors` counts how often something failed and the store then turned out to be none to work with (`confirmStore`), and
 * `storeFailure` is the first error that told so. No family can go on then. `familyFailure` is the error of the family's list or
 * of a claim, which ended the batch.
 */
export type RecoveryLoopObserver = (
  run: RecoveryLoopRun,
  storeFailure: RecoveryCause,
  familyFailure: RecoveryCause,
) => void | Promise<void>;

/** An item that no Worker takes again. The same item has no second one, unless its stored failure is removed by hand. */
export class RecoveryItemGivenUpError extends Error {
  readonly itemKey: Uint8Array;
  readonly reason: string;

  constructor(itemKey: Uint8Array, reason: string, cause: RecoveryCause) {
    super(`recovery gave an item up for good: ${reason}`, cause === null ? undefined : { cause: cause.error });
    this.name = "RecoveryItemGivenUpError";
    this.itemKey = Uint8Array.from(itemKey);
    this.reason = reason;
  }
}

/** That an item waits because the attempt before wrote nothing until its lease ran out. `claims` is how often it was taken before since it last completed, also where it then only waited. */
export class RecoveryItemLeftBehindError extends Error {
  readonly itemKey: Uint8Array;
  readonly claims: number;

  constructor(itemKey: Uint8Array, claims: number) {
    super("an attempt at a recovery item wrote nothing until its lease ran out");
    this.name = "RecoveryItemLeftBehindError";
    this.itemKey = Uint8Array.from(itemKey);
    this.claims = claims;
  }
}

/**
 * What an item's write throws where another writer changed the item's data since they were read. That is no fault: nothing was
 * written, and the same work, done anew, may well succeed at once.
 */
export class RecoveryRaceLostError extends Error {}

/**
 * What an item's write throws where the store refused it for what the item's data say, so that no later attempt could store
 * them either. Nothing was written, and the item is given up for good with this code and evidence.
 */
export class RecoveryItemRefusedError extends Error {
  readonly failureCode: string;
  readonly failureEvidence: Uint8Array;

  constructor(failureCode: string, failureEvidence: Uint8Array, cause: unknown) {
    super(`the store refused an item for good: ${failureCode}`, { cause });
    this.name = "RecoveryItemRefusedError";
    this.failureCode = failureCode;
    this.failureEvidence = Uint8Array.from(failureEvidence);
  }
}

export class InvalidRecoveryInputError extends Error {
  readonly field: string;

  constructor(field: string, reason: string) {
    super(`invalid recovery ${field}: ${reason}`);
    this.name = "InvalidRecoveryInputError";
    this.field = field;
  }
}

export class RecoveryLeaseIntegrityError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "RecoveryLeaseIntegrityError";
  }
}
