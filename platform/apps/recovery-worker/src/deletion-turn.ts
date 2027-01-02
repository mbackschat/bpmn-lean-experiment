/** The turns in which the recovery Workers delete ended instances, one Worker at a time. The lease of the family's one item holds the others off. */
import { setTimeout as pauseFor } from "node:timers/promises";

import { DeletionObstacle } from "@bpmn-lean/platform-contracts";
import { askHeldBackAgain, holdBack, isDeletionResting, longestDeletionRestMs, restFromDeletion } from "@bpmn-lean/platform-operate";
import type { EngineRetention } from "@bpmn-lean/platform-operate";
import { isConnectionLost } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { LeaseMutationResult, RecoveryHandlerOutcomeKind, RecoveryLeaseLostError } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryHandlerContext, RecoveryHandlerOutcome } from "@bpmn-lean/platform-recovery-runtime";

import { clearDeletions } from "./deletion-clearing.js";
import { decidedAtOnce, decideDeletions } from "./deletion-decision.js";
import { removeMessagesToNobody, removeOldNotes, removeOldSignals } from "./deletion-leftovers.js";
import type { PickOfLeftovers } from "./deletion-leftovers.js";

type Session = Pick<PostgresqlSession, "query">;
type Context = Pick<RecoveryHandlerContext, "applyWhileOwned" | "deadlineEpochMs" | "signal">;

/** What a transaction does of an instance. */
export const DeletionStep = Object.freeze({ Clearing: "clearing", Deciding: "deciding" } as const);
export type DeletionStep = typeof DeletionStep[keyof typeof DeletionStep];

/** What a transaction removes by its own age: the note of an instance that was deleted long ago, a Message that reached nobody, or a Signal. */
export const LeftoverStep = Object.freeze({ Note: "note", Message: "message", Signal: "signal" } as const);
export type LeftoverStep = typeof LeftoverStep[keyof typeof LeftoverStep];

/** One after the other at most, and after each a pause at least as long as it took, so that this never takes more than half of the time. */
const everyMs = 1_000;
/** The same for one of the fifty that are tried alone. */
const aloneEveryMs = everyMs / decidedAtOnce;
/** How much earlier than its attempt a turn ends, so that its last statements still come through. */
const endsEarlierMs = 1_000;
/** A transaction begins only where there is time for one that takes four times as long as the longest of the turn. */
const [leastLeftMs, mostLeftMs] = [1_000, 5_000] as const;
/** How many of those that were held back may be picked again after one turn, which is more than are decided on in it. */
const askedAgainAtOnce = 500;
/** How long one that could not even be set aside is left out, as long as one that could waits at first, and how many of them at most. */
const [leftOutForMs, leftOutAtMost] = [600_000, 10] as const;
/** How many of a part that failed are tried together next. One that fails alone is left out. */
const smallerPart = 10;
/** How long the time is kept for which Temporal keeps an ended Run. */
const retentionKnownForMs = 600_000;

/**
 * An ended instance that could not be decided on or cleared. It is held back, so that it holds up no other, and tried again later. Without `tries` the database
 * refused that as well, `cause` is why, and only this Worker leaves the instance out for a while. So it is with what is left of older ones: of a Message or a Signal `key`
 * has the bytes of its identifier.
 */
export class InstanceDeletionFailedError extends Error {
  constructor(readonly key: string, readonly step: DeletionStep | LeftoverStep, readonly tries: number | null, cause: unknown) {
    super("an ended instance could not be deleted", { cause });
    this.name = "InstanceDeletionFailedError";
  }
}

/** An ended instance stays since one of its entries has the number of an entry of another instance in the other record. That never ends by itself, so somebody has to hear of it. */
export class InstanceEntriesDisagreeError extends Error {
  constructor(readonly key: string, readonly step: DeletionStep) {
    super("the two records of the action history disagree about an ended instance");
    this.name = "InstanceEntriesDisagreeError";
  }
}

/** The time of the turn was over between two statements, so the transaction was taken back. Only one that had the whole turn says something of its instances. */
class DeletionTurnOverError extends Error {}

export type InstanceDeletionOptions = Readonly<{
  retention: Pick<EngineRetention, "read">;
  reportFailure: (error: unknown) => void;
  steps?: Readonly<{ decide: typeof decideDeletions; clear: typeof clearDeletions; removeNotes: typeof removeOldNotes; removeMessages: typeof removeMessagesToNobody; removeSignals: typeof removeOldSignals }>;
  now?: () => number;
  pause?: (ms: number, signal: AbortSignal) => Promise<unknown>;
}>;

/** What came of one beat: whether more may be found at once, and how soon after it began the next one may. */
type Beat = Readonly<{ hasMore: boolean; everyMs: number }>;

/**
 * Takes one turn after the other: decides on instances whose days are over and clears those that were decided on an hour before, at most 50 of each
 * in a second. A transaction that fails is taken back for all its instances, so they are then tried one by one, and one that fails alone is held
 * back. Which are still to be tried alone is kept from one turn to the next, so a turn that is over after the first failure loses nothing.
 *
 * Once nothing is left to clear or decide on, old notes, Messages that reached nobody and old Signals go. They never make a turn fail, or they would hold up the instances.
 */
export class InstanceDeletion {
  readonly #suspects: Record<DeletionStep, string[]> = { clearing: [], deciding: [] };
  /** What failed alone and is not set aside yet, as its attempt was over by then. It is set aside before anything else is tried, and not tried a second time. */
  #failed: Readonly<{ key: string; error: unknown }> | null = null;
  /** Those that could not be set aside either, with the time until which they are left out. */
  readonly #leftOut = new Map<string, number>();
  readonly #leftoversLeftOut: Readonly<Record<LeftoverStep, Map<string, number>>> = { note: new Map(), message: new Map(), signal: new Map() };
  /** The parts of what failed together that are still to be tried. */
  readonly #parts: Record<LeftoverStep, (readonly string[])[]> = { note: [], message: [], signal: [] };
  readonly #options: Required<InstanceDeletionOptions>;
  #retention: Readonly<{ ms: number | null; askedAtMs: number }> | null = null;

  constructor(options: InstanceDeletionOptions) {
    this.#options = {
      steps: { decide: decideDeletions, clear: clearDeletions, removeNotes: removeOldNotes, removeMessages: removeMessagesToNobody, removeSignals: removeOldSignals }, now: Date.now, pause: async (ms, signal) => await pauseFor(ms, undefined, { signal }), ...options,
    };
  }

  async turn(context: Context): Promise<RecoveryHandlerOutcome> {
    const { now, pause } = this.#options;
    const endsAtMs = context.deadlineEpochMs - endsEarlierMs;
    const resting = (forMs: number): RecoveryHandlerOutcome => ({
      kind: RecoveryHandlerOutcomeKind.Complete, cause: null, apply: async (session) => { await restFromDeletion(session, forMs); },
    });
    const nothing: RecoveryHandlerOutcome = { kind: RecoveryHandlerOutcomeKind.Complete, cause: null, apply: async () => undefined };
    let isFirst = true;
    let beganAtMs = now();
    try {
      // Whoever listed the item while the turn before was being stored has not seen the rest which that one left.
      const isResting = await this.#owned(context, endsAtMs, async (session) => {
        if (await isDeletionResting(session)) return true;
        await askHeldBackAgain(session, askedAgainAtOnce);
        return false;
      });
      if (isResting) return nothing;
      const retentionMs = await this.#retentionMs();
      for (let longestMs = 0;; isFirst = false) {
        beganAtMs = now();
        const { hasMore, everyMs: least } = await this.#beat(context, endsAtMs, retentionMs, isFirst);
        const tookMs = now() - beganAtMs;
        if (!hasMore) return resting(await this.#leftovers(context, endsAtMs, retentionMs, tookMs));
        longestMs = Math.max(longestMs, tookMs);
        const restMs = Math.max(least - tookMs, tookMs);
        if (now() + restMs + Math.min(mostLeftMs, Math.max(leastLeftMs, 4 * longestMs)) > endsAtMs) return resting(Math.min(restMs, longestDeletionRestMs));
        await pause(restMs, context.signal);
      }
    } catch (error: unknown) {
      // Another Worker has the turn, or this one is to stop.
      if (error instanceof RecoveryLeaseLostError || context.signal.aborted) return nothing;
      if (error instanceof DeletionTurnOverError && !isFirst) return resting(Math.min(now() - beganAtMs, longestDeletionRestMs));
      throw error;
    }
  }

  async #beat(context: Context, endsAtMs: number, retentionMs: number | null, isFirst: boolean): Promise<Beat> {
    for (const step of [DeletionStep.Clearing, DeletionStep.Deciding]) {
      const { [step]: [key] } = this.#suspects;
      if (key === undefined) continue;
      await this.#alone(context, endsAtMs, step, key, retentionMs, isFirst);
      this.#suspects[step].shift();
      return { hasMore: true, everyMs: aloneEveryMs };
    }
    const { clear, decide } = this.#options.steps;
    const cleared = await this.#together(context, endsAtMs, DeletionStep.Clearing, async (session, onPicked) => await clear(session, { only: null, except: this.#except(), onPicked, retentionMs }));
    if (cleared === null) return { hasMore: true, everyMs };
    if (!cleared.keepsUp) return { hasMore: true, everyMs };
    const decided = await this.#together(context, endsAtMs, DeletionStep.Deciding, async (session, onPicked) => await decide(session, { only: null, except: this.#except(), onPicked }));
    return { hasMore: cleared.hasMore || decided === null || decided.deleted + decided.heldBack >= decidedAtOnce, everyMs };
  }

  /** Removes old notes, Messages that reached nobody and old Signals, and answers how long to rest. `restMs` is the pause that the last transaction still has to have. */
  async #leftovers(context: Context, endsAtMs: number, retentionMs: number | null, restMs: number): Promise<number> {
    const { now, pause, steps: { removeNotes, removeMessages, removeSignals } } = this.#options;
    let hasMore = false;
    for (const [step, remove] of [[LeftoverStep.Note, removeNotes], [LeftoverStep.Message, removeMessages], [LeftoverStep.Signal, removeSignals]] as const) {
      const parts = this.#parts[step];
      const leftOut = this.#leftoversLeftOut[step];
      do {
        if (now() + restMs + leastLeftMs > endsAtMs) return Math.min(Math.max(everyMs, restMs), longestDeletionRestMs);
        await pause(restMs, context.signal);
        const beganAtMs = now();
        const only = parts.shift() ?? null;
        let picked: readonly string[] = [];
        const pick: PickOfLeftovers = { only, except: this.#except(leftOut), onPicked: (keys) => { picked = keys; }, retentionMs };
        try {
          const { isFull } = await this.#owned(context, endsAtMs, async (session) => await remove(session, pick));
          hasMore ||= isFull;
        } catch (error: unknown) {
          if (endsTheTurn(error) || context.signal.aborted) throw error;
          const isOver = error instanceof DeletionTurnOverError;
          const [key] = picked;
          if (picked.length > 1) parts.unshift(...partsOf(picked, picked.length > smallerPart ? smallerPart : 1));
          else if (isOver) parts.unshift(...picked.length === 0 ? [] : [picked]);
          else if (key !== undefined && this.#except(leftOut).length < leftOutAtMost) {
            leftOut.set(key, now() + leftOutForMs);
            this.#options.reportFailure(new InstanceDeletionFailedError(key, step, null, error));
          } else {
            // It is about none of them.
            parts.length = 0;
            this.#options.reportFailure(error);
          }
        }
        restMs = Math.max(aloneEveryMs, now() - beganAtMs);
      } while (parts.length > 0);
    }
    return hasMore ? Math.min(Math.max(everyMs, restMs), longestDeletionRestMs) : longestDeletionRestMs;
  }

  /** `null` where the transaction failed and its instances are to be tried one by one. */
  async #together<Result extends Readonly<{ disagreeing: readonly string[] }>>(
    context: Context, endsAtMs: number, step: DeletionStep, run: (session: Session, onPicked: (keys: readonly string[]) => void) => Promise<Result>,
  ): Promise<Result | null> {
    let picked: readonly string[] = [];
    try {
      const result = await this.#owned(context, endsAtMs, async (session) => await run(session, (keys) => { picked = keys; }));
      this.#tell(step, result);
      return result;
    } catch (error: unknown) {
      // Nothing was picked yet, so the failure is about none of them.
      if (endsTheTurn(error) || picked.length === 0) throw error;
      this.#suspects[step] = [...picked];
      return null;
    }
  }

  async #alone(context: Context, endsAtMs: number, step: DeletionStep, key: string, retentionMs: number | null, isFirst: boolean): Promise<void> {
    const { clear, decide } = this.#options.steps;
    const pick = { only: key, onPicked: () => undefined };
    if (this.#failed?.key !== key) {
      this.#failed = null;
      try {
        this.#tell(step, await this.#owned(context, endsAtMs, async (session) => step === DeletionStep.Clearing ? await clear(session, { ...pick, retentionMs }) : await decide(session, pick)));
        return;
      } catch (error: unknown) {
        if (endsTheTurn(error) || (error instanceof DeletionTurnOverError && !isFirst)) throw error;
        this.#failed = { key, error };
      }
    }
    await this.#setAside(context, step, this.#failed);
    this.#failed = null;
  }

  /** Once the transaction is stored, and not where it was taken back. */
  #tell(step: DeletionStep, { disagreeing }: Readonly<{ disagreeing: readonly string[] }>): void {
    for (const key of disagreeing) this.#options.reportFailure(new InstanceEntriesDisagreeError(key, step));
  }

  /**
   * The transaction that failed is taken back whole, so a second one under the same lease says so of its instance. Where that fails too, as where the registration can
   * be read and not changed, the instance is left out for a while, or nothing else would ever come. Where it fails for many, it is about none of them, and the turn fails.
   */
  async #setAside(context: Context, step: DeletionStep, { key, error }: Readonly<{ key: string; error: unknown }>): Promise<void> {
    let held;
    try {
      held = (await this.#owned(context, null, async (session) => await holdBack(session, [{ key, obstacle: DeletionObstacle.Failed }]))).get(key);
    } catch (refusal: unknown) {
      if (endsTheTurn(refusal) || context.signal.aborted || this.#except().length >= leftOutAtMost) throw refusal;
      this.#leftOut.set(key, this.#options.now() + leftOutForMs);
      this.#options.reportFailure(new InstanceDeletionFailedError(key, step, null, refusal));
      return;
    }
    // Another Worker may have cleared it since.
    if (held !== undefined) this.#options.reportFailure(new InstanceDeletionFailedError(key, step, held.tries, error));
  }

  /** Those that are left out now. A time further ahead is from before the clock was put back. */
  #except(leftOut = this.#leftOut): readonly string[] {
    const nowMs = this.#options.now();
    for (const [key, untilMs] of leftOut) if (untilMs <= nowMs || untilMs > nowMs + leftOutForMs) leftOut.delete(key);
    return [...leftOut.keys()];
  }

  /** Runs a transaction that proves the lease first. No statement of it begins after `endsAtMs`, or one on a slow database could go on long after its attempt. */
  async #owned<Result>(context: Context, endsAtMs: number | null, run: (session: Session) => Promise<Result>): Promise<Result> {
    const { now } = this.#options;
    let written: Readonly<{ result: Result }> | undefined;
    const mutation = await context.applyWhileOwned(async (session) => {
      const query: Session["query"] = async (statement) => {
        if (endsAtMs !== null && now() > endsAtMs) throw new DeletionTurnOverError("the time of the turn is over");
        return await session.query(statement);
      };
      written = { result: await run({ query }) };
    });
    if (mutation !== LeaseMutationResult.Applied || written === undefined) throw new RecoveryLeaseLostError();
    return written.result;
  }

  /** Asked of the engine once in ten minutes at most, also where it does not answer. What it told last holds until then. */
  async #retentionMs(): Promise<number | null> {
    const askedAtMs = this.#options.now();
    if (this.#retention === null || Math.abs(askedAtMs - this.#retention.askedAtMs) >= retentionKnownForMs) {
      this.#retention = { ms: (await this.#options.retention.read()).retentionMs, askedAtMs };
    }
    return this.#retention.ms;
  }
}

const partsOf = (keys: readonly string[], length: number): readonly (readonly string[])[] =>
  Array.from({ length: Math.ceil(keys.length / length) }, (_, index) => keys.slice(index * length, (index + 1) * length));

/** Whether a failure says nothing of the instances, and the next transaction would fail as well. */
function endsTheTurn(error: unknown): boolean {
  return error instanceof RecoveryLeaseLostError || isConnectionLost(error);
}
