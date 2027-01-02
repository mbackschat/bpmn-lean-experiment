import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { WorkCompletionResult } from "@bpmn-lean/platform-contracts";

import { keyBeforeWait, waitWithoutKey } from "./message-key-texts.ts";
import { anyVariableNamed, tooMuchForScript } from "./script-end-texts.ts";
import { endsWithOutputsMessage, entriesExpectedMessage, refusalWithoutEntries } from "./work-refusal-without-entries.ts";

type RejectedCompletion = Extract<WorkCompletionResult, { state: "rejected" }>;
type SemanticRefusal = Extract<RejectedCompletion["engineResult"], { kind: "semantic" }>;

/** What a refused completion left behind and what the person who sent it, with entries or without, can do now. */
export function rejectedCompletionMessage({ actionId, engineResult }: RejectedCompletion, withoutEntries = false): string {
  switch (engineResult.kind) {
    case "processClosed":
      return `This task is over: its Process instance ended, was cancelled or was stopped. Your completion was not taken. ${withoutEntries ? "Ask" : "Copy what you entered if you want to keep it, and ask"} an operator if the work is still needed.`;
    case "notTaken":
      if (engineResult.waitsForService) return "This instance waits for a service and has done very much meanwhile. Nothing was changed. You can complete the task once all its services have answered. If that takes long, tell an operator.";
      return "The Process instance is busy and did not take the completion. Nothing was changed; you can complete the task again. If this goes on, tell an operator.";
    case "semantic": {
      const { outcome, reason, names } = engineResult;
      const message = withoutEntries ? refusalWithoutEntries(engineResult) : reason === undefined ? outcomeMessage(outcome) : reasonMessage(reason, names);
      // The platform's log names the refusal by this action, with the engine's own code.
      return /tell whoever/iu.test(message) ? `${message} Name action ${actionId} to them.` : message;
    }
  }
}

function reasonMessage(reason: CompletionRefusalReason, names: readonly string[] | undefined): string {
  switch (reason) {
    case CompletionRefusalReason.TaskNotOpen:
      return "This task is no longer open: it was completed already, or the Process went on without it. Nothing you entered was taken. Copy what you want to keep, then go back to the tasks to see what is open now.";
    case CompletionRefusalReason.ValueTooLarge:
      return "What you entered is too long for the engine to store. Nothing was changed. Shorten the longest texts, then complete the task again.";
    case CompletionRefusalReason.ResultNotStorable:
      return "The task was not completed, because an output of the task itself or a later step computes something from the instance's data that the engine cannot compute or store. Nothing was changed, and the task stays open. Shorter texts or smaller numbers can help; if they do not, tell whoever maintains the process model.";
    case CompletionRefusalReason.TooMuchData:
      return "With these entries the Process instance would hold or pass on more data at once than the engine can take. Nothing was changed, and the task stays open. Shorter texts can help; if they do not, tell whoever maintains the process model.";
    case CompletionRefusalReason.TooMuchForScript:
      return `The task was not completed, because it ${tooMuchForScript}. Nothing was changed, and the task stays open. Shorter texts can help; if they do not, tell whoever maintains the process model that the script has to name fewer variables. ${anyVariableNamed}`;
    case CompletionRefusalReason.TooManySteps:
      return "After this task the Process would run more steps at once than the engine can take, as in a loop that does not end, or would pass long business keys to many called Processes. Nothing was changed, and the task stays open. Check your entries, since another choice may lead past it, and shorten a business key among them; if that does not help, tell whoever maintains the process model.";
    case CompletionRefusalReason.TooManyTimers:
      return "After this task the Process instance would wait for more Timers at once than the engine can keep. Nothing was changed, and the task stays open. Complete it again once other waiting steps of the instance are over; if that does not help, tell whoever maintains the process model.";
    case CompletionRefusalReason.KeyMissing:
    case CompletionRefusalReason.KeyEmpty:
    case CompletionRefusalReason.KeyNotText:
      return `After this task the Process instance would ${waitWithoutKey(reason)} Nothing was changed, and the task stays open. If the task asks for the value, enter it; if it does not or that does not help, tell whoever maintains the process model ${keyBeforeWait}.`;
    case CompletionRefusalReason.EntriesExpected:
      return entriesExpectedMessage(names);
    case CompletionRefusalReason.EndsWithOutputs:
      return endsWithOutputsMessage("Check your entries first: where the Process chooses its way by them, others may lead past that step. If they are right as they are, completing the task again gives the same. An operator can then only cancel");
  }
}

function outcomeMessage(outcome: SemanticRefusal["outcome"]): string {
  switch (outcome) {
    case "rolledBack":
    case "semanticFailure":
      return "The task was not completed, because an output of the task itself or a later step failed. Nothing was changed, and the task stays open. Check your entries, since the failure may depend on them; if they are right, tell whoever maintains the process model.";
    case "unsupported":
      return "The task was not completed, because the Process then reaches something that the engine cannot carry out. Nothing was changed, and the task stays open. Other entries may lead past it; if they are right as they are, tell whoever maintains the process model.";
    case "rejected":
      return "The engine refused the completion. Nothing was changed. Read the task again before you complete it; if it is refused again, tell whoever runs the platform.";
  }
}
