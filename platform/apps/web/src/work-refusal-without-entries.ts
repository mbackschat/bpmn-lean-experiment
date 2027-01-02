import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { WorkCompletionResult } from "@bpmn-lean/platform-contracts";

import { keyBeforeWait, waitWithoutKey } from "./message-key-texts.ts";
import { anyVariableNamed, tooMuchForScript } from "./script-end-texts.ts";

type SemanticRefusal = Extract<Extract<WorkCompletionResult, { state: "rejected" }>["engineResult"], { kind: "semantic" }>;

const unchanged = "Nothing was changed, and the task stays open.";
const tell = "tell whoever maintains the process model.";

/** Why the engine refused a completion that carried no entries, so that no other entry of the person can help. */
export function refusalWithoutEntries({ outcome, reason, names }: SemanticRefusal): string {
  if (reason === undefined) return outcomeMessage(outcome);
  switch (reason) {
    case CompletionRefusalReason.TaskNotOpen:
      return "This task is no longer open: it was completed already, or the Process went on without it. Go back to the tasks to see what is open now.";
    case CompletionRefusalReason.ResultNotStorable:
      return `The task was not completed, because an output of the task itself or a later step computes something from the instance's data that the engine cannot compute or store. ${unchanged} Please ${tell}`;
    case CompletionRefusalReason.TooMuchData:
      return `After this task the Process instance would hold or pass on more data at once than the engine can take. ${unchanged} Please ${tell}`;
    case CompletionRefusalReason.TooMuchForScript:
      return `The task was not completed, because it ${tooMuchForScript}. ${unchanged} Please ${tell.slice(0, -1)} that the script has to name fewer variables. ${anyVariableNamed}`;
    case CompletionRefusalReason.TooManySteps:
      return `After this task the Process would run more steps at once than the engine can take, as in a loop that does not end. ${unchanged} Please ${tell}`;
    case CompletionRefusalReason.TooManyTimers:
      return `After this task the Process instance would wait for more Timers at once than the engine can keep. ${unchanged} Complete it again once other waiting steps of the instance are over; if that does not help, ${tell}`;
    case CompletionRefusalReason.KeyMissing:
    case CompletionRefusalReason.KeyEmpty:
    case CompletionRefusalReason.KeyNotText:
      return `After this task the Process instance would ${waitWithoutKey(reason)} ${unchanged} Please ${tell.slice(0, -1)} ${keyBeforeWait}.`;
    case CompletionRefusalReason.EntriesExpected:
      return entriesExpectedMessage(names);
    case CompletionRefusalReason.EndsWithOutputs:
      return endsWithOutputsMessage("Completing it here again gives the same. An operator can only cancel");
    case CompletionRefusalReason.ValueTooLarge:
      return outcomeMessage(outcome);
  }
}

/** The engine's code names no element, so the text claims none; in a called Process the model may even have a form that this page does not show. */
export const entriesExpectedMessage = (names: readonly string[] = []): string =>
  `The engine expects a value ${names.length === 0 ? "" : `for ${new Intl.ListFormat("en").format(names)} `}at this point that this page has no field for. ${unchanged} Completing it here again gives the same. An operator can cancel the Process instance under Operations, Process instances. Release the task, so that it does not wait under your name, and tell whoever maintains the process model.`;

/** `helps` is what can be tried, up to the cancellation that is left otherwise. An End Event does not help where the step throws an Error that nothing catches. */
export const endsWithOutputsMessage = (helps: string): string =>
  `The task was not completed, because the Process instance would end at a step that has output parameters, which the engine cannot do. ${unchanged} ${helps} the Process instance under Operations, Process instances, which ends its work for good. Release the task, so that it does not wait under your name, and tell whoever maintains the process model that the Process must not end at such a step: mostly an End Event behind it is enough.`;

function outcomeMessage(outcome: SemanticRefusal["outcome"]): string {
  switch (outcome) {
    case "rolledBack":
    case "semanticFailure":
      return `The task was not completed, because an output of the task itself or a later step failed. ${unchanged} Please ${tell}`;
    case "unsupported":
      return `The task was not completed, because the Process then reaches something that the engine cannot carry out. ${unchanged} Please ${tell}`;
    case "rejected":
      return "The engine refused the completion. Nothing was changed. Read the task again before you complete it; if it is refused again, tell whoever runs the platform.";
  }
}
