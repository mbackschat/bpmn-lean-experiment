/**
 * The refusal codes of `completeWork` that say something to whoever completes the task. Every other code names a property of
 * the model or the host, and the outcome beside it says as much as such a person can use.
 */
import { CapacityBound, capacityCode } from "@bpmn-lean/temporal-host/host";

/** No such task is open in the instance, or no longer. */
export const engineTaskNotOpenCode = "unknown-user-task";

/** A submitted value lies outside what the engine stores, or all of them together are more than one command carries. */
export const engineValueTooLargeCodes: readonly string[] = ["value-outside-domain", capacityCode(CapacityBound.Stimulus)];

/** With these values the instance would hold, publish or send a handler more at once than the engine takes. */
export const engineInstanceDataTooLargeCodes: readonly string[] =
  [CapacityBound.State, CapacityBound.PublicationBatch, CapacityBound.Continuation, CapacityBound.EffectRequest].map(capacityCode);

/** After the completion more Timers would be due in the instance than the engine keeps. */
export const engineTooManyTimersCode = capacityCode(CapacityBound.PendingTimers);
