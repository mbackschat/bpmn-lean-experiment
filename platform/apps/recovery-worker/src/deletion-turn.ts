/** The turns in which the recovery Workers delete ended instances, one Worker at a time. The lease of the family's one item holds the others off. */
import { setTimeout as pauseFor } from "node:timers/promises";

import { DeletionObstacle } from "@bpmn-lean/platform-contracts";
import { askHeldBackAgain, holdBack, longestDeletionRestMs, restFromDeletion } from "@bpmn-lean/platform-operate";
import type { EngineRetention } from "@bpmn-lean/platform-operate";
import { isConnectionLost } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { LeaseMutationResult, RecoveryHandlerOutcomeKind, RecoveryLeaseLostError } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryHandlerContext, RecoveryHandlerOutcome } from "@bpmn-lean/platform-recovery-runtime";

import { clearDeletions } from "./deletion-clearing.js";
import { decidedAtOnce, decideDeletions } from "./deletion-decision.js";

type Session = Pick<PostgresqlSession, "query">;
type Context = Pick<RecoveryHandlerContext, "applyWhileOwned" | "deadlineEpochMs" | "signal">;

/** What a transaction does of an instance. */
export const DeletionStep = Object.freeze({ Clearing: "clearing", Deciding: "deciding" } as const);
export type DeletionStep = typeof DeletionStep[keyof typeof DeletionStep];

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
/** How long the time is kept for which Temporal keeps an ended Run. */
const retentionKnownForMs = 600_000;

/** An ended instance that could not be decided on or cleared. It is held back, so that it holds up no other, and tried again later. */
export class InstanceDeletionFailedError extends Error {
  constructor(readonly key: string, readonly step: DeletionStep, readonly tries: number, cause: unknown) {
    super("an ended instance could not be deleted", { cause });
    this.name = "InstanceDeletionFailedError";
  }
}

/** The time of the turn was over between two statements, so the transaction was taken back. Only one that had the whole turn says something of its instances. */
class DeletionTurnOverError extends Error {}

export type InstanceDeletionOptions = Readonly<{
  retention: Pick<EngineRetention, "read">;
  reportFailure: (error: unknown) => void;
  steps?: Readonly<{ decide: typeof decideDeletions; clear: typeof clearDeletions }>;
  now?: () => number;
  pause?: (ms: number, signal: AbortSignal) => Promise<unknown>;
}>;

/** What came of one beat: whether more may be found at once, and how soon after it began the next one may. */
type Beat = Readonly<{ hasMore: boolean; everyMs: number }>;

/**
 * Takes one turn after the other: decides on instances whose days are over and clears those that were decided on an hour before, at most 50 of each
 * in a second. A transaction that fails is taken back for all its instances, so they are then tried one by one, and one that fails alone is held
 * back. Which are still to be tried alone is kept from one turn to the next, so a turn that is over after the first failure loses nothing.
 */
export class InstanceDeletion {
  readonly #suspects: Record<DeletionStep, string[]> = { clearing: [], deciding: [] };
  /** What failed alone and is not set aside yet, as its attempt was over by then. It is set aside before anything else is tried, and not tried a second time. */
  #failed: Readonly<{ key: string; error: unknown }> | null = null;
  readonly #options: Required<InstanceDeletionOptions>;
  #retention: Readonly<{ ms: number | null; askedAtMs: number }> | null = null;

  constructor(options: InstanceDeletionOptions) {
    this.#options = {
      steps: { decide: decideDeletions, clear: clearDeletions }, now: Date.now, pause: async (ms, signal) => await pauseFor(ms, undefined, { signal }), ...options,
    };
  }

  async turn(context: Context): Promise<RecoveryHandlerOutcome> {
    const { now, pause } = this.#options;
    const endsAtMs = context.deadlineEpochMs - endsEarlierMs;
    const resting = (forMs: number): RecoveryHandlerOutcome => ({
      kind: RecoveryHandlerOutcomeKind.Complete, cause: null, apply: async (session) => { await restFromDeletion(session, forMs); },
    });
    let isFirst = true;
    try {
      await this.#owned(context, endsAtMs, async (session) => { await askHeldBackAgain(session, askedAgainAtOnce); });
      const retentionMs = await this.#retentionMs();
      for (let longestMs = 0;; isFirst = false) {
        const beganAtMs = now();
        const { hasMore, everyMs: least } = await this.#beat(context, endsAtMs, retentionMs, isFirst);
        const tookMs = now() - beganAtMs;
        if (!hasMore) return resting(longestDeletionRestMs);
        longestMs = Math.max(longestMs, tookMs);
        const restMs = Math.max(least - tookMs, tookMs);
        if (now() + restMs + Math.min(mostLeftMs, Math.max(leastLeftMs, 4 * longestMs)) > endsAtMs) return resting(Math.min(restMs, longestDeletionRestMs));
        await pause(restMs, context.signal);
      }
    } catch (error: unknown) {
      // Another Worker has the turn, or this one is to stop.
      if (error instanceof RecoveryLeaseLostError || context.signal.aborted) return { kind: RecoveryHandlerOutcomeKind.Complete, cause: null, apply: async () => undefined };
      if (error instanceof DeletionTurnOverError && !isFirst) return resting(0);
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
    const cleared = await this.#together(context, endsAtMs, DeletionStep.Clearing, async (session, onPicked) => await clear(session, { only: null, onPicked, retentionMs }));
    if (cleared === null) return { hasMore: true, everyMs };
    if (!cleared.keepsUp) return { hasMore: true, everyMs };
    const decided = await this.#together(context, endsAtMs, DeletionStep.Deciding, async (session, onPicked) => await decide(session, { only: null, onPicked }));
    return { hasMore: cleared.hasMore || decided === null || decided.deleted + decided.heldBack >= decidedAtOnce, everyMs };
  }

  /** `null` where the transaction failed and its instances are to be tried one by one. */
  async #together<Result>(
    context: Context, endsAtMs: number, step: DeletionStep, run: (session: Session, onPicked: (keys: readonly string[]) => void) => Promise<Result>,
  ): Promise<Result | null> {
    let picked: readonly string[] = [];
    try {
      return await this.#owned(context, endsAtMs, async (session) => await run(session, (keys) => { picked = keys; }));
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
        await this.#owned(context, endsAtMs, async (session) => {
          if (step === DeletionStep.Clearing) await clear(session, { ...pick, retentionMs });
          else await decide(session, pick);
        });
        return;
      } catch (error: unknown) {
        if (endsTheTurn(error) || (error instanceof DeletionTurnOverError && !isFirst)) throw error;
        this.#failed = { key, error };
      }
    }
    await this.#setAside(context, step, this.#failed);
    this.#failed = null;
  }

  /** The transaction that failed is taken back whole, so a second one under the same lease says so of its instance. */
  async #setAside(context: Context, step: DeletionStep, { key, error }: Readonly<{ key: string; error: unknown }>): Promise<void> {
    const tries = (await this.#owned(context, null, async (session) => await holdBack(session, [{ key, obstacle: DeletionObstacle.Failed }]))).get(key);
    // Another Worker may have cleared it since.
    if (tries !== undefined) this.#options.reportFailure(new InstanceDeletionFailedError(key, step, tries, error));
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

/** Whether a failure says nothing of the instances, and the next transaction would fail as well. */
function endsTheTurn(error: unknown): boolean {
  return error instanceof RecoveryLeaseLostError || isConnectionLost(error);
}
