/**
 * How Temporal repeats the Activities of the host: without an end of its own, since a CIB-visible failure is a returned
 * result, never an exhausted retry. A handler's errors end by a count of their own (`handler-errors.ts`). A request the service refuses as invalid is a failure of its own type,
 * and the Workflow that schedules the Activity decides whether that one is repeated too.
 */
import type { ActivityOptions } from "@temporalio/workflow";

/**
 * The Worker's own heartbeats while a handler runs (`handler-errors.ts`). Its SDK passes them on at most every 48 s, 0.8 of the
 * heartbeat timeout below, and the latest by itself (1.27.0, `sdk-core/crates/sdk-core/src/worker/activities.rs`).
 */
export const attemptBeatMs = 20_000;

/** The longest time one attempt of an effect may take, whatever its handler's Worker allows it (`EffectRegistration.timeoutMs`). */
export const longestAttemptMs = 86_400_000;

/** The type of an Activity's failure whose request the service will never take (`population-activities.ts`). */
export const invalidRequestType = "TemporalInvalidArgument";

/** Repeats every failure but one that is final by itself. */
export const transportRetry = {
  initialInterval: "1s",
  backoffCoefficient: 2,
  maximumInterval: "1m",
} satisfies NonNullable<ActivityOptions["retry"]>;

/** The same, but a request the service refuses as invalid fails the Activity at once. */
export const refusableRetry = {
  ...transportRetry,
  nonRetryableErrorTypes: [invalidRequestType],
} satisfies NonNullable<ActivityOptions["retry"]>;

/**
 * An effect's Activity. Temporal keeps these for every attempt, so they hold what no handler needs to have changed: a Worker that was
 * lost is noticed by its missing heartbeats, and the handler's own time is its Worker's to keep.
 */
export const effectActivityOptions = {
  startToCloseTimeout: longestAttemptMs,
  heartbeatTimeout: 60_000,
  retry: transportRetry,
} satisfies ActivityOptions;

/** A Script's Activity. A Script holds the thread of its Worker, which cannot heartbeat meanwhile, so a lost one is noticed only by this time. */
export const scriptActivityOptions = { startToCloseTimeout: 60_000, retry: transportRetry } satisfies ActivityOptions;
