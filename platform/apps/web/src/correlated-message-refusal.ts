import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { EngineRefusal, EngineRefusalReason } from "@bpmn-lean/platform-contracts";

import { keyBeforeWait, waitWithoutKey } from "./message-key-texts.ts";
import { anyVariableNamed, tooMuchForScript } from "./script-end-texts.ts";

/** Not one of the model's: an instance was silent when the engine asked it. */
const receiverUnansweredCode = "host.population.receiverUnanswered";

const tell = "Tell whoever maintains the process model.";

/**
 * Why the engine refused a correlated Message and what can help. The value only chooses the instance and is written nowhere, so
 * another value never helps where an instance was found.
 */
export function messageRefusalText({ outcome, code, reason }: EngineRefusal): string {
  if (code === receiverUnansweredCode) {
    return "An instance of this version did not answer, so nobody can tell who waits for the Message. Tell whoever runs the platform: shortly after the refusal the Incidents page names the instance. If it no longer does, send the Message once more and look there again.";
  }
  return reason === undefined ? outcomeText(outcome) : reasonText(reason);
}

function reasonText(reason: EngineRefusalReason): string {
  switch (reason) {
    case CompletionRefusalReason.ValueTooLarge:
      return "The Message value is longer than the engine stores. Send a shorter one.";
    case CompletionRefusalReason.ResultNotStorable:
      return `A later step computes something from the instance's data that the engine cannot compute or store. ${tell}`;
    case CompletionRefusalReason.TooMuchData:
      return `After this Message the instance would hold or pass on more data at once than the engine can take. ${tell}`;
    case CompletionRefusalReason.TooMuchForScript:
      return `The Message ${tooMuchForScript}. ${tell.slice(0, -1)} that the script has to name fewer variables. ${anyVariableNamed}`;
    case CompletionRefusalReason.TooManySteps:
      return `After this Message the instance would run more steps at once than the engine can take, as in a loop that does not end. ${tell}`;
    case CompletionRefusalReason.TooManyTimers:
      return "After this Message the instance would wait for more Timers at once than the engine can keep. Send the Message again once other waiting steps of the instance are over; if that does not help, tell whoever maintains the process model.";
    case CompletionRefusalReason.KeyMissing:
    case CompletionRefusalReason.KeyEmpty:
    case CompletionRefusalReason.KeyNotText:
      return `After this Message the instance would ${waitWithoutKey(reason)} ${tell.slice(0, -1)} ${keyBeforeWait}.`;
  }
}

function outcomeText(outcome: EngineRefusal["outcome"]): string {
  switch (outcome) {
    case "rolledBack":
    case "semanticFailure":
      return `After this Message a later step fails. ${tell}`;
    case "unsupported":
      return `After this Message the Process reaches something that the engine cannot carry out. ${tell}`;
    case "rejected":
      return "The engine gives no further reason. Tell whoever runs the platform.";
  }
}
