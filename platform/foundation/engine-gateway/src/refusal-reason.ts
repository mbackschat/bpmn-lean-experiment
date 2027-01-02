/** The engine's refusal codes in the platform's words, the same for whatever it refuses. */
import {
  engineComputedValueCodes, engineEndsWithOutputsCode, engineEntriesExpectedCode, engineKeyEmptyCode, engineKeyMissingCode, engineKeyNotTextCode, engineTaskNotOpenCode, engineTooManyStepsCodes, engineTooManyTimersCode,
  engineTooMuchDataCodes, engineTooMuchForScriptCode, engineValueTooLargeCodes,
} from "@bpmn-lean/engine-api";
import { CompletionRefusalReason, isEngineRefusalReason } from "@bpmn-lean/platform-contracts";
import type { EngineRefusal, EngineRefusalReason } from "@bpmn-lean/platform-contracts";

import { commandOutcome } from "./process-command-result.js";

/** The word a code begins with, since what follows it, as in `malformed-stimulus: …`, can quote a submitted value. */
export function codeWord(code: string): string {
  const word = /^[\w.-]{0,100}/u.exec(code)?.[0] ?? "";
  return word === code ? code : `${word}…`;
}

export function refusalReason(code: string | null): CompletionRefusalReason | null {
  if (code === null) return null;
  if (code === engineTaskNotOpenCode) return CompletionRefusalReason.TaskNotOpen;
  if (code === engineEntriesExpectedCode) return CompletionRefusalReason.EntriesExpected;
  if (code === engineEndsWithOutputsCode) return CompletionRefusalReason.EndsWithOutputs;
  if (engineValueTooLargeCodes.includes(code)) return CompletionRefusalReason.ValueTooLarge;
  if (engineComputedValueCodes.includes(code)) return CompletionRefusalReason.ResultNotStorable;
  if (engineTooMuchDataCodes.includes(code)) return CompletionRefusalReason.TooMuchData;
  if (code === engineTooMuchForScriptCode) return CompletionRefusalReason.TooMuchForScript;
  if (engineTooManyStepsCodes.includes(code)) return CompletionRefusalReason.TooManySteps;
  if (code === engineKeyMissingCode) return CompletionRefusalReason.KeyMissing;
  if (code === engineKeyEmptyCode) return CompletionRefusalReason.KeyEmpty;
  if (code === engineKeyNotTextCode) return CompletionRefusalReason.KeyNotText;
  return code === engineTooManyTimersCode ? CompletionRefusalReason.TooManyTimers : null;
}

/** The reason that `code` has whatever the engine refused, `null` where the platform has no words for it. */
export function engineRefusalReason(code: string | null): EngineRefusalReason | null {
  const reason = refusalReason(code);
  return isEngineRefusalReason(reason) ? reason : null;
}

/** The public refusal of what the engine answered with `outcome`, any but `committed`, and `code`. */
export function engineRefusal(outcome: string, code: string | null): EngineRefusal {
  const refused = commandOutcome(outcome);
  if (refused === "committed") throw new TypeError("what the engine committed is no refusal");
  const reason = engineRefusalReason(code);
  return { outcome: refused, code: code === null ? null : codeWord(code), ...(reason === null ? {} : { reason }) };
}
