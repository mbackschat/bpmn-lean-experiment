/** When the server attempts an Activity again, by the options it was scheduled with. */
import { ApplicationFailure } from "@temporalio/client";

type Span = number | `${number}${"ms" | "s" | "m"}`;
export const milliseconds = (span: Span): number => {
  if (typeof span === "number") return span;
  const [, count, unit] = /^(\d+)(ms|s|m)$/u.exec(span) ?? [];
  if (unit === undefined) throw new Error(`the stand-in reads no time ${span}`);
  return Number(count) * { ms: 1, s: 1_000, m: 60_000 }[unit as "ms" | "s" | "m"];
};
type Retry = Readonly<{ initialInterval?: Span; backoffCoefficient?: number; maximumInterval?: Span; maximumAttempts?: number; nonRetryableErrorTypes?: readonly string[] }>;
export type Timed = Readonly<{ startToCloseTimeout: Span; scheduleToCloseTimeout?: Span; scheduleToStartTimeout?: Span; taskQueue?: string; retry?: Retry }>;

/**
 * The pause after the attempt `attempt` failed with `error`, `null` for an answer that was lost, or why there is no next one.
 * The server decides that; SDK 1.27.0 states the same rule for the attempts it decides itself (`@temporalio/core-bridge`,
 * `sdk-core/crates/sdk-core/src/retry_logic.rs`, `should_retry`), and what it makes of an error that is no
 * `ApplicationFailure` (`@temporalio/common` `failure.js`, `ensureApplicationFailure`).
 */
export function pauseAfter(attempt: number, error: unknown, { initialInterval = "1s", backoffCoefficient = 2, maximumInterval, maximumAttempts = 0, nonRetryableErrorTypes = [] }: Retry): number | "NON_RETRYABLE_FAILURE" | "MAXIMUM_ATTEMPTS_REACHED" {
  if (maximumAttempts > 0 && attempt >= maximumAttempts) return "MAXIMUM_ATTEMPTS_REACHED";
  const failure = error instanceof ApplicationFailure ? error : null;
  const type = failure === null ? (error as Error | null)?.constructor.name : failure.type;
  if (failure?.nonRetryable === true || nonRetryableErrorTypes.some((named) => named.toLowerCase() === type?.toLowerCase())) return "NON_RETRYABLE_FAILURE";
  if (failure?.nextRetryDelay != null) return milliseconds(failure.nextRetryDelay as Span);
  const first = milliseconds(initialInterval);
  return Math.min(maximumInterval === undefined ? 100 * first : milliseconds(maximumInterval), first * backoffCoefficient ** (attempt - 1));
}
