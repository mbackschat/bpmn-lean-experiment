/**
 * The refusal codes that say something to whoever completes a task or publishes a Message. Every other code names a property of
 * the model or the host, and the outcome beside it says as much as such a person can use.
 */
import { cascadeStopCode } from "@bpmn-lean/kernel";
import { CapacityBound, capacityCode, chainGoneCode, deploymentLostCode, fanOutCapacityCode, historyBudgetCode, keyUnusableCodes } from "@bpmn-lean/temporal-host/host";

/** No such task is open in the instance, or no longer. */
export const engineTaskNotOpenCode = "unknown-user-task";

/** A Data Output, or the output data item of a loop's instance, got no value, and no output parameter reads it, which fails first. */
export const engineEntriesExpectedCode = "output-unavailable";

/**
 * The instance would end at a step that has output parameters, whose outputs would then be written where no scope is left (CIB-LIM-0006). The
 * model decides that, so the same entries give the same, and others help only where the Process chooses its way by them.
 */
export const engineEndsWithOutputsCode = "instance-end-reruns-outputs";

/** A name that something reads has no value: an entry of the task, or in the second case what a later step reads. */
export const engineMissingValueCodes: readonly string[] = [engineEntriesExpectedCode, "unknown-variable"];

/** A submitted value lies outside what the engine stores, or all of them together are more than one command carries. */
export const engineValueTooLargeCodes: readonly string[] = ["value-outside-domain", capacityCode(CapacityBound.Stimulus)];

/** An output of the task itself or a later step computed a text, a number, a collection or the name of a user, a group or a business key that the engine does not store. */
export const engineComputedValueCodes: readonly string[] = [
  "juel.resultOutsideDomain", "juel.textCapacity", "juel.decimalRange", "mapping.valueOutsideDomain", "write.valueOutsideDomain",
  "decision-result-outside-domain", "decision-conversion-range", "identifier-bound",
];

/** The instance would hold more data, or hand a handler or the receivers of a Signal more at once, than the engine takes. */
export const engineTooMuchDataCodes: readonly string[] =
  [CapacityBound.State, CapacityBound.Continuation, CapacityBound.EffectRequest, CapacityBound.HandOff].map(capacityCode);

/** The completion leads to a Script that names more data than the engine hands to one, or may name any. */
export const engineTooMuchForScriptCode = capacityCode(CapacityBound.ScriptRequest);

/**
 * The completion would run more steps at once than the engine publishes or runs. A publication holds steps, occurrences and the
 * business key given to each called process, but no value of a variable: of all texts only a shorter key can help. The host does
 * not say whether the steps would ever have ended.
 */
export const engineTooManyStepsCodes: readonly string[] = [capacityCode(CapacityBound.PublicationBatch), "closure-bound"];

/** After the completion more Timers would be due in the instance than the engine keeps. */
export const engineTooManyTimersCode = capacityCode(CapacityBound.PendingTimers);

/**
 * The instance found for a Message or a Signal took nothing, since its Workflow had taken as many inputs, or done as much, as the
 * host allows one Run. It takes the next one once the services it waits for have answered, or, where it waits for none, once it went on by itself a moment later.
 */
export const engineInstanceFullCodes: readonly string[] = [CapacityBound.Updates, CapacityBound.History].map(capacityCode);

/**
 * After the step the instance would wait for a Message by a correlation key that has no value, an empty one or no text. As the
 * answer to a publication that names no instance, one of the selected version waits so already: the engine then judges no other
 * instance either, so the Message reaches nobody while that one waits so.
 */
export const [engineKeyMissingCode, engineKeyEmptyCode, engineKeyNotTextCode] = keyUnusableCodes;
export const engineKeyUnreadableCodes: readonly string[] = keyUnusableCodes;

/** The one instance found for a Message no longer waited for it when the Message came: it went on, changed its key or ended. */
export const engineNoLongerWaitingCodes: readonly string[] = ["unknown-message-subscription", "message-correlation-mismatch", chainGoneCode];

/**
 * A Message reached nobody for a reason that lies neither in it nor in an instance: the search for its receiver was more than one Run of the
 * engine holds, or a process that it may begin has lost its deployed version. The same content can succeed under a new identifier, in the
 * second case once that process is deployed again.
 */
export const engineOwnStateCodes: readonly string[] = [historyBudgetCode, deploymentLostCode];

/** As the refusal of a Signal: more instances wait for it and more processes begin with it than one command may reach, so it reached nobody (CIB-LIM-0144). */
export const engineTooManyReceiversCode = fanOutCapacityCode;

/**
 * The code of a receiver at which a command ended, having reached as many as one may or as one Run of the engine holds. Those it would have
 * reached after it, by the Signals of its receivers too, are neither reached nor named.
 */
export const engineFanOutCutCodes: readonly string[] = [cascadeStopCode(), fanOutCapacityCode, historyBudgetCode];
