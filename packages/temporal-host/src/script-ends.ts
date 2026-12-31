/**
 * The fixed codes of the ways a Script ends without a result, and what an operator is told of each. None holds a word of the
 * Script, of its error or of a value, so each may be logged, kept and published.
 */
import { HoldReason, HoldReceived, type HeldStep } from "./host-contract.js";
import { ScriptFailure } from "./port.js";

/** What a Script did or gave that the profile cannot represent (SCRIPT-SEMANTICS-SPEC item 6). */
export enum ScriptRefusal {
  HostObject = "script-host-object",
  Result = "script-result-unrepresentable",
  Unnamed = "script-variable-unnamed",
  Value = "script-value-unrepresentable",
}

const failureReasons = {
  [ScriptFailure.Ended]: HoldReason.ScriptEnded,
  [ScriptFailure.Lost]: HoldReason.ScriptLost,
  [ScriptFailure.Memory]: HoldReason.ScriptMemory,
  [ScriptFailure.Name]: HoldReason.ScriptName,
  [ScriptFailure.Threw]: HoldReason.ScriptThrew,
  [ScriptFailure.Time]: HoldReason.ScriptTime,
} as const satisfies Readonly<Record<ScriptFailure, HoldReason>>;

export type ScriptFailureReason = typeof failureReasons[ScriptFailure];

type HoldCause = Pick<HeldStep, "reason" | "received">;

const refusalCauses: Readonly<Record<ScriptRefusal, HoldCause>> = {
  [ScriptRefusal.HostObject]: { reason: HoldReason.ScriptHostObject, received: HoldReceived.None },
  [ScriptRefusal.Result]: { reason: HoldReason.ScriptResult, received: HoldReceived.Answer },
  [ScriptRefusal.Unnamed]: { reason: HoldReason.ScriptVariableUnnamed, received: HoldReceived.None },
  [ScriptRefusal.Value]: { reason: HoldReason.ScriptValue, received: HoldReceived.None },
};

const memberOf = <Member extends string>(members: Readonly<Record<string, Member>>, text: unknown): Member | null =>
  Object.values(members).find((member) => member === text) ?? null;

export function readScriptFailure(text: unknown): ScriptFailure | null {
  return memberOf(ScriptFailure, text);
}

/** What an operator is told of the Script whose incident has the cause `cause`, `null` for a text that is none of the host's codes. */
export function scriptFailureReason(cause: string): ScriptFailureReason | null {
  const failure = readScriptFailure(cause);
  return failure === null ? null : failureReasons[failure];
}

/** Why a Script's step is held whose evaluation ended with `code`, `null` for a code that is none of the host's. */
export function scriptHoldCause(code: string): HoldCause | null {
  const reason = scriptFailureReason(code);
  if (reason !== null) return { reason, received: HoldReceived.Failure };
  const refusal = memberOf(ScriptRefusal, code);
  return refusal === null ? null : refusalCauses[refusal];
}
