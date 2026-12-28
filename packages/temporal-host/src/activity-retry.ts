/**
 * How Temporal repeats the Activities of the host: without an end of its own, since a CIB-visible failure is a returned
 * result, never an exhausted retry. A handler's errors end by a count of their own (`handler-errors.ts`). A request the service refuses as invalid is a failure of its own type,
 * and the Workflow that schedules the Activity decides whether that one is repeated too.
 */
import type { ActivityOptions } from "@temporalio/workflow";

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
