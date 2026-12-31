import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { EngineRefusal, EngineRefusalReason } from "@bpmn-lean/platform-contracts";

import { anyVariableNamed, tooMuchForScript } from "./script-end-texts.ts";

/** What whoever sent a start gave the Process with it: a Message start brings a business key alone. */
export type StartInput = "values" | "businessKey";

type Told = Readonly<{ cause: string; help: string; model?: string }>;

/** Why the engine refused a start and what the person who sent it can do now. */
export function refusedStartMessage(refusal: EngineRefusal | null, input: StartInput): string {
  if (refusal === null) {
    return `Nothing was started, and nothing runs. Why the engine refused this start is no longer known. ${again(input)} If it is refused again, the reason stands here.`;
  }
  const { cause, help, model = "" } = refusal.reason === undefined ? outcomeText(refusal.outcome) : reasonText(refusal.reason);
  const advice = input === "values"
    ? help
    : "A Message start brings no values, so only another business key can help, where the Process uses it";
  return `Nothing was started, and nothing runs. ${cause} ${advice}; if that does not help, tell whoever maintains the process model${refusal.code === null ? "" : ", with the code above"}.${model} ${again(input)}`;
}

/** The page never sends a refused start's own identity again. */
const again = (input: StartInput): string => input === "values" ? "Starting again here makes a new start." : "Publishing again here makes a new start under a new publication ID.";

function reasonText(reason: EngineRefusalReason): Told {
  switch (reason) {
    case CompletionRefusalReason.ValueTooLarge:
      return { cause: "What the start brings is too long for the engine to store.", help: "Shorten the longest texts" };
    case CompletionRefusalReason.ResultNotStorable:
      return { cause: "One of the first steps computes something from the start's data that the engine cannot compute or store.", help: "Shorter texts or smaller numbers can help" };
    case CompletionRefusalReason.TooMuchData:
      return { cause: "The Process instance would hold or pass on more data at once than the engine can take.", help: "Shorter texts can help" };
    case CompletionRefusalReason.TooMuchForScript:
      return { cause: `The start ${tooMuchForScript}.`, help: "Shorter texts can help", model: ` The script has to name fewer variables then. ${anyVariableNamed}` };
    case CompletionRefusalReason.TooManySteps:
      return {
        cause: "The Process would run more steps at once than the engine can take, as in a loop that does not end, or would pass long business keys to many called Processes.",
        help: "Other values may lead past it, and so may a shorter business key",
      };
    case CompletionRefusalReason.TooManyTimers:
      return { cause: "The Process instance would wait for more Timers at once than the engine can keep.", help: "Other values may lead past it" };
  }
}

function outcomeText(outcome: EngineRefusal["outcome"]): Told {
  switch (outcome) {
    case "rolledBack":
    case "semanticFailure":
      return { cause: "The process model cannot take what the start brings: one of the first steps failed with it.", help: "Check the values, since that step may depend on them" };
    case "unsupported":
      return { cause: "The Process reaches something that the engine cannot carry out.", help: "Other values may lead past it" };
    case "rejected":
      return { cause: "The engine does not take this start.", help: "Check the values" };
  }
}
