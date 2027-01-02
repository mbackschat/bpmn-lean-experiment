/**
 * How the failures of a handler's attempt are named that a reader or the Workflow tells apart. Apart from `activity-retry.ts`, whose
 * types are the Workflow SDK's, since the Worker of a handler must not reach that one (`temporal-package-boundary.ts`).
 */

/** The type of the failure of an attempt whose handler let its time pass (`handler-errors.ts`). */
export const handlerTimeoutType = "HandlerTimeout";

/** The type of the failure by which a Worker gives a step back whose handler does not answer (`handler-errors.ts`). */
export const unansweredType = "HandlerUnanswered";
