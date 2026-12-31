/**
 * How Temporal repeats the Activities of the host: without an end of its own, since a CIB-visible failure is a returned
 * result, never an exhausted retry. A handler's errors end by a count of their own (`handler-errors.ts`). A request the service refuses as invalid is a failure of its own type,
 * and the Workflow that schedules the Activity decides whether that one is repeated too.
 */
import type { ActivityOptions } from "@temporalio/workflow";

import { longestAttemptMs } from "./handler-contract.js";
import { retryPauses } from "./retry-pauses.js";

/** The type of an Activity's failure whose request the service will never take (`population-activities.ts`). */
export const invalidRequestType = "TemporalInvalidArgument";

/** The type of the failure of a Script's attempt that got no process (`ScriptNotBegun`), since Temporal takes an error's name for it. */
export const scriptNotBegunType = "ScriptNotBegun";

/** The type of the failure of a handler's attempt that ran out of its time (`handler-errors.ts`). */
export const handlerTimeoutType = "HandlerTimeout";

/** The type of the failure by which a Worker gives a step back whose handler does not answer (`handler-errors.ts`). */
export const unansweredType = "HandlerUnanswered";

/** Repeats every failure but one that is final by itself. */
export const transportRetry = retryPauses satisfies NonNullable<ActivityOptions["retry"]>;

/** The same, but a request the service refuses as invalid fails the Activity at once. */
export const refusableRetry = {
  ...transportRetry,
  nonRetryableErrorTypes: [invalidRequestType],
} satisfies NonNullable<ActivityOptions["retry"]>;

/**
 * What an effect's attempt may last beyond the longest call. The server's time for it begins before the Worker's own, so with equal
 * ones the server would end the longest call first: its handler would hear nothing, and its step would keep the slot.
 */
export const attemptEndMs = 300_000;

/**
 * An effect's Activity. Temporal keeps these for every attempt, so they hold what no handler needs to have changed: a Worker that was
 * lost is noticed by its missing heartbeats, and the handler's own time is its Worker's to keep.
 */
export const effectActivityOptions = {
  startToCloseTimeout: longestAttemptMs + attemptEndMs,
  heartbeatTimeout: 60_000,
  retry: transportRetry,
} satisfies ActivityOptions;

/** A Script's Activity (`script-activity.ts`), which waits for a process before it is taken (`scriptQueue`) and seldom after. Without a heartbeat timeout a Worker that was lost is noticed only by this time. */
export const scriptActivityOptions = { startToCloseTimeout: 60_000, retry: transportRetry } satisfies ActivityOptions;

/** What an attempt of a Script keeps of that time to begin it, to end one that overruns its limit and to report the result. */
export const scriptReportMs = 5_000;

/** The longest limit a Worker may be given for one Script: a longer one could not be kept, since the attempt would end before it. */
export const longestScriptMs = scriptActivityOptions.startToCloseTimeout - scriptReportMs;
