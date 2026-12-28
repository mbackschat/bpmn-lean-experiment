/**
 * What a handler of an effect is asked, given and expected to answer: the contract of `@bpmn-lean/effect-handlers`, whose
 * README says what of it is still open. It names neither Temporal nor the kernel, so a handler is written and tested without
 * either.
 */
import type { Binding, EffectResult, OccurrenceId } from "./port.js";

export { EffectResultKind, type Binding, type EffectResult, type JsonValue, type OccurrenceId } from "./port.js";

/** What names a handler, exactly as the program's binding states it. */
export interface HandlerKey {
  readonly protocol: string;
  readonly operation: string;
}

/**
 * What a handler is asked. `occurrence` is the step, the same through every retry and repair. `arguments` are the inputs its model declares,
 * and `failures` counts the incidents it has had. Which variables a handler is given and when they are read is still open, as
 * is whether a number of the run takes the place of `failures`.
 */
export interface HandlerRequest extends HandlerKey {
  readonly occurrence: OccurrenceId;
  readonly arguments: readonly Binding[];
  readonly failures: number;
}

/** What a handler is given beside its request. */
export interface EffectContext {
  /**
   * An opaque text, stable across transport retries and Workflow Runs for one run of the effect, and no other run's in the Namespace,
   * whichever population it belongs to; a handler with external writes honours it. The run after a failed one has a key of
   * its own, also where the handler had succeeded and what follows the element failed, so a write that must happen once an
   * element needs a business key. Only an instance started again under a used identity, which takes its predecessor to have
   * left retention, repeats that one's keys.
   *
   * The attempt that a release of a held step permits has the held one's key. A handler that answers a known key with the
   * answer it stored brings the unusable one again, so whoever repairs it must repair that stored answer too.
   */
  readonly idempotencyKey: string;
  /**
   * Aborted once nobody waits for this attempt any more, and at once when its Worker is told to stop or soon after its Activity was
   * paused in Temporal, though an answer still counts then. Who hands it to a request that writes breaks that request off, and does not know whether the write happened.
   */
  readonly cancellationSignal: AbortSignal;
  /**
   * What the attempt before this one gave `heartbeat` in the same run, `undefined` when there is nothing: the last after an error,
   * and after a lost Worker perhaps one from up to 50 seconds before. Nothing either where no
   * Worker took this attempt for so long that the step gave its slot back meanwhile (`effect-slots.ts`). So `undefined` is no sign
   * of a first call, and progress that must not be lost belongs outside, under the `idempotencyKey`.
   */
  readonly heartbeatDetails: unknown;
  /**
   * Tells the server that this attempt is alive and keeps `details` for the next one, should this one fail or be lost. They must be a
   * JSON value of at most 64 KiB; any other throws here. Each call replaces what the last one left, by nothing without `details`.
   * The Worker sends the first at once and then the latest about every 50 seconds, and with an error or at the end of the time whatever
   * it still holds.
   */
  readonly heartbeat: (details?: unknown) => void;
}

/** How long one call of a handler may take whose registration does not say, in milliseconds. A trial value of 2026-12-28. */
export const handlerTimeoutMs = 30_000;

/**
 * The Worker's own heartbeats while a handler runs (`handler-errors.ts`). Its SDK passes them on at most every 48 s, 0.8 of the
 * heartbeat timeout (`effectActivityOptions`), and the latest by itself (1.27.0, `sdk-core/crates/sdk-core/src/worker/activities.rs`).
 */
export const attemptBeatMs = 20_000;

/** The longest time one attempt of an effect may take, whatever its handler's Worker allows it (`EffectRegistration.timeoutMs`). */
export const longestAttemptMs = 86_400_000;

/** How many errors of its handler end one run of an effect. A trial value of 2026-12-28, which no measurement chose. */
export const handlerErrorBudget = 5;

/**
 * Answers one run of an effect; its answer names each output once. An attempt whose time is over (`EffectRegistration.timeoutMs`),
 * or whose effect was withdrawn, is abandoned, not ended: the handler may still run, its answer is dropped, and Temporal's
 * next attempt may call it again beside the first, under the same idempotency key. A handler that can stop early listens to
 * `EffectContext.cancellationSignal`; one that never returns holds what it uses for as long as its Worker lives.
 *
 * A handler that throws is called again, after 1, 2, 4 and 8 seconds, until its `handlerErrorBudget`th error in one run, which
 * is that run's technical failure (`handler-errors.ts`). One that knows its failure to be such answers `technicalFailure`
 * itself, or a `businessFailure`. An error that Temporal's SDK marks as not retryable
 * (`ApplicationFailure.nonRetryable`) holds the step at once.
 *
 * The answer is what the handler returns. Nothing else is to complete its Activity, by its task token or otherwise: a handler that
 * throws `CompleteAsyncError` for it is refused, and its step is held. An answer given from outside all the same is checked in
 * the Workflow, and one the host cannot use holds the step too.
 */
export type EffectHandler = (request: HandlerRequest, context: EffectContext) => Promise<EffectResult>;

/** A handler and the one protocol and operation it answers. */
export interface EffectRegistration extends HandlerKey {
  readonly handler: EffectHandler;
  /**
   * How long one call may take, in milliseconds: a whole number from 1,000 to 86,400,000, a day, `handlerTimeoutMs` without it. The
   * Worker that serves the handler keeps this time, so a changed one holds from the next attempt of every step, one that is open
   * already included. A handler that holds its thread for about a minute is called again before, since its Worker seems lost then.
   */
  readonly timeoutMs?: number;
}
