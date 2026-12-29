import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { WorkCompletionResult } from "@bpmn-lean/platform-contracts";

type RejectedCompletion = Extract<WorkCompletionResult, { state: "rejected" }>;
type SemanticRefusal = Extract<RejectedCompletion["engineResult"], { kind: "semantic" }>;

/** What a refused completion left behind and what the person who sent it can do now. */
export function rejectedCompletionMessage({ engineResult }: RejectedCompletion): string {
  switch (engineResult.kind) {
    case "processClosed":
      return "Completion was rejected because the Process is closed.";
    case "notTaken":
      return "The Process instance is busy and did not take the completion. Nothing was changed; you can complete the task again.";
    case "semantic":
      return engineResult.reason === undefined ? outcomeMessage(engineResult.outcome) : reasonMessage(engineResult.reason);
  }
}

function reasonMessage(reason: CompletionRefusalReason): string {
  switch (reason) {
    case CompletionRefusalReason.TaskNotOpen:
      return "This task is no longer open: it was completed already, or the Process went on without it. Nothing you entered was taken. Go back to the tasks to see what is open now.";
    case CompletionRefusalReason.ValueTooLarge:
      return "What you entered is too long for the engine to store. Nothing was changed. Shorten the longest texts, then complete the task again.";
    case CompletionRefusalReason.InstanceTooLarge:
      return "With these entries the Process instance would hold or pass on more data at once than the engine can take. Nothing was changed, and the task stays open. Shorter texts can help; if they do not, tell whoever maintains the process model.";
    case CompletionRefusalReason.TooManyTimers:
      return "After this task the Process instance would wait for more Timers at once than the engine can keep. Nothing was changed, and the task stays open. Complete it again once other waiting steps of the instance are over; if that does not help, tell whoever maintains the process model.";
  }
}

function outcomeMessage(outcome: SemanticRefusal["outcome"]): string {
  switch (outcome) {
    case "rolledBack":
    case "semanticFailure":
      return "The task was not completed, because a later step cannot go on with these entries. Nothing was changed, and the task stays open. Check your entries; if they are right, tell whoever maintains the process model.";
    case "unsupported":
      return "The task was not completed, because with these entries the Process reaches something that the engine cannot carry out. Nothing was changed, and the task stays open. Tell whoever maintains the process model.";
    case "rejected":
      return "The engine refused the completion. Nothing was changed. Read the task again before you complete it; if it is refused again, tell whoever runs the platform.";
  }
}
