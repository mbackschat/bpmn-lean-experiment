import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { EngineRefusal, EngineRefusalReason } from "@bpmn-lean/platform-contracts";

import { keyBeforeWait, waitWithoutKey } from "./message-key-texts.ts";
import { anyVariableNamed, tooMuchForScript } from "./script-end-texts.ts";

/** What whoever sent a start gave the Process with it: a Message start brings a business key alone. */
export type StartInput = "values" | "businessKey";

/** Whose date it is: one that somebody planned for a version, or one of the Timer in the process itself, which nobody plans. */
export type StartDate = "planned" | "timer";

const superseded = "A newer version of the process was deployed before this date, and only the newest one starts at its dates.";
const consumed = (by: string): string => `An instance was already started for this date, as ${by}, so this one started no second one.`;
const lost = "The engine no longer has this version of the process, so it starts nothing at its dates. Tell whoever runs the platform, with the code host.population.deploymentLost.";
const early = "The engine's clock was still before this date, so it did not start the process. Before you start the process by hand, look in the list of Process instances: if the timer of the process is active, it asks again and can still start an instance for this date.";

/** The engine's codes that say more of a date than of its start. */
const dateTexts: Readonly<Record<string, Readonly<Record<StartDate, string>>>> = {
  "timer-start-superseded": { planned: `${superseded} Plan a date of that version.`, timer: superseded },
  "timer-start-occurrence-consumed": { planned: consumed("by the timer of the process itself"), timer: consumed("at a planned date") },
  "timer-not-due": { planned: early, timer: early },
  "host.population.deploymentLost": { planned: lost, timer: lost },
};

/** Why the engine refused the start of an instance at a date. Nobody gives such a start values, so another date of the same version can end the same way. */
export function refusedDateMessage(code: string, date: StartDate, reason?: EngineRefusalReason): string {
  const known = dateTexts[code]?.[date];
  if (known !== undefined) return known;
  const { cause, model = "" } = reason === undefined ? { cause: "" } : reasonText(reason, "nothing");
  return `${cause === "" ? "" : `${cause}${model} A start at a date brings no values, so another date can end the same way. `}Tell whoever maintains the process model, with the code ${code}.`;
}

/** The engine's refusal of a Message without content at an Event that stores it. */
const contentRequiredCode = "message-payload-required";

type Told = Readonly<{ cause: string; help: string; model?: string }>;

/** Why the engine refused a start and what the person who sent it can do now. */
export function refusedStartMessage(refusal: EngineRefusal | null, input: StartInput): string {
  if (refusal === null) {
    return `Nothing was started, and nothing runs. Why the engine refused this start is no longer known. ${again(input)} If it is refused again, the reason stands here.`;
  }
  if (refusal.code === contentRequiredCode) {
    return "Nothing was started, and nothing runs. The Start Event stores what the Message brings, and the platform cannot send a Message with content yet. " +
      "No other business key helps: tell whoever maintains the process model, with the code above, to remove the data output from the Start Event, or add a Start Event without a trigger beside it, which takes values.";
  }
  const { cause, help, model = "" } = refusal.reason === undefined ? outcomeText(refusal.outcome) : reasonText(refusal.reason, input);
  const advice = input === "values"
    ? help
    : "A Message start brings no values, so only another business key can help, where the Process uses it";
  return `Nothing was started, and nothing runs. ${cause} ${advice}; if that does not help, tell whoever maintains the process model${refusal.code === null ? "" : ", with the code above"}.${model} ${again(input)}`;
}

/** The page never sends a refused start's own identity again. */
const again = (input: StartInput): string => input === "values" ? "Starting again here makes a new start." : "Publishing again here makes a new start under a new publication ID.";

function reasonText(reason: EngineRefusalReason, input: StartInput | "nothing"): Told {
  switch (reason) {
    case CompletionRefusalReason.ValueTooLarge:
      return { cause: `${input === "nothing" ? "A text of the process" : "What the start brings"} is too long for the engine to store.`, help: "Shorten the longest texts" };
    case CompletionRefusalReason.ResultNotStorable:
      return { cause: `One of the first steps computes something${input === "nothing" ? "" : " from the start's data"} that the engine cannot compute or store.`, help: "Shorter texts or smaller numbers can help" };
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
    case CompletionRefusalReason.KeyMissing:
    case CompletionRefusalReason.KeyEmpty:
    case CompletionRefusalReason.KeyNotText:
      return { cause: `The Process instance would ${waitWithoutKey(reason)}`, help: "If the start asks for the value, enter it", model: ` Tell them ${keyBeforeWait}.` };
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
