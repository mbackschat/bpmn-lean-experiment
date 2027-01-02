import { readOwn, requireExactKeys, requireNonemptyString, requireObject } from "./decoder-primitives.js";
import { CompletionRefusalReason } from "./work-tasks.js";

/** The reasons of a refused completion that anything else the engine refuses can have as well; the three others speak of the task that was completed. */
export type EngineRefusalReason = Exclude<CompletionRefusalReason, CompletionRefusalReason.TaskNotOpen | CompletionRefusalReason.EntriesExpected | CompletionRefusalReason.EndsWithOutputs>;

/**
 * Why the engine refused what it was sent, which then did nothing. Without a `reason` the model cannot take what was sent, or cannot
 * take it at that moment. `code` is the engine's own word, for whoever maintains the model.
 */
export type EngineRefusal = Readonly<{
  outcome: "rolledBack" | "rejected" | "semanticFailure" | "unsupported";
  code: string | null;
  reason?: EngineRefusalReason;
}>;

const reasons: Readonly<Record<EngineRefusalReason, true>> = {
  [CompletionRefusalReason.ValueTooLarge]: true,
  [CompletionRefusalReason.ResultNotStorable]: true,
  [CompletionRefusalReason.TooMuchData]: true,
  [CompletionRefusalReason.TooMuchForScript]: true,
  [CompletionRefusalReason.TooManySteps]: true,
  [CompletionRefusalReason.TooManyTimers]: true,
  [CompletionRefusalReason.KeyMissing]: true,
  [CompletionRefusalReason.KeyEmpty]: true,
  [CompletionRefusalReason.KeyNotText]: true,
};

export function isEngineRefusalReason(reason: unknown): reason is EngineRefusalReason {
  return typeof reason === "string" && Object.hasOwn(reasons, reason);
}

/** Reads the optional `refusalReason` that stands beside a refusal told by its code alone. */
export function decodeRefusalReason(value: object, label: string): Readonly<{ refusalReason?: EngineRefusalReason }> {
  if (!Object.hasOwn(value, "refusalReason")) return {};
  const refusalReason = readOwn(value, "refusalReason");
  if (!isEngineRefusalReason(refusalReason)) throw new TypeError(`${label}.refusalReason is not public`);
  return { refusalReason };
}

export function decodeEngineRefusal(value: unknown, label: string): EngineRefusal {
  requireObject(value, label);
  const isExplained = Object.hasOwn(value, "reason");
  requireExactKeys(value, label, ["code", "outcome", ...(isExplained ? ["reason"] : [])]);
  const [outcome, code, reason] = [readOwn(value, "outcome"), readOwn(value, "code"), isExplained ? readOwn(value, "reason") : undefined];
  if (outcome !== "rolledBack" && outcome !== "rejected" && outcome !== "semanticFailure" && outcome !== "unsupported") {
    throw new TypeError(`${label}.outcome is not public`);
  }
  if (isExplained && !isEngineRefusalReason(reason)) throw new TypeError(`${label}.reason is not public`);
  return { outcome, code: code === null ? null : requireNonemptyString(code, `${label}.code`), ...(isEngineRefusalReason(reason) ? { reason } : {}) };
}
