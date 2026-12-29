import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { WorkCompletionResult } from "@bpmn-lean/platform-contracts";

type SemanticRefusal = Extract<Extract<WorkCompletionResult, { state: "rejected" }>["engineResult"], { kind: "semantic" }>;

const unchanged = "Nothing was changed, and the task stays open.";
const tell = "tell whoever maintains the process model.";

/** Why the engine refused a completion that carried no entries, so that no other entry of the person can help. */
export function refusalWithoutEntries({ outcome, reason }: SemanticRefusal): string {
  if (reason === undefined) return outcomeMessage(outcome);
  switch (reason) {
    case CompletionRefusalReason.TaskNotOpen:
      return "This task is no longer open: it was completed already, or the Process went on without it. Go back to the tasks to see what is open now.";
    case CompletionRefusalReason.ResultNotStorable:
      return `The task was not completed, because a later step computes something from the instance's data that the engine cannot compute or store. ${unchanged} Please ${tell}`;
    case CompletionRefusalReason.TooMuchData:
      return `After this task the Process instance would hold or pass on more data at once than the engine can take. ${unchanged} Please ${tell}`;
    case CompletionRefusalReason.TooManySteps:
      return `After this task the Process would run more steps at once than the engine can take, as in a loop that does not end. ${unchanged} Please ${tell}`;
    case CompletionRefusalReason.TooManyTimers:
      return `After this task the Process instance would wait for more Timers at once than the engine can keep. ${unchanged} Complete it again once other waiting steps of the instance are over; if that does not help, ${tell}`;
    case CompletionRefusalReason.EntriesExpected:
      return entriesExpectedMessage;
    case CompletionRefusalReason.ValueTooLarge:
      return outcomeMessage(outcome);
  }
}

/** The engine's code names no element, so the text claims none. */
export const entriesExpectedMessage =
  `The process model expects a value at this point that this page has no field for. ${unchanged} Tell whoever maintains the process model.`;

function outcomeMessage(outcome: SemanticRefusal["outcome"]): string {
  switch (outcome) {
    case "rolledBack":
    case "semanticFailure":
      return `The task was not completed, because a later step failed. ${unchanged} Please ${tell}`;
    case "unsupported":
      return `The task was not completed, because the Process then reaches something that the engine cannot carry out. ${unchanged} Please ${tell}`;
    case "rejected":
      return "The engine refused the completion. Nothing was changed. Read the task again before you complete it; if it is refused again, tell whoever runs the platform.";
  }
}
