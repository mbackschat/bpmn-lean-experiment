import { UndecodableValueError } from "./undecodable-value-error.js";

/**
 * How a Script failed, by the engine's own fixed words: no text of the Script, of its error or of a value is among them. An incident
 * or a notice carries one exactly when its step is a Script and the engine told how it failed, and a held step names it as its reason.
 */
export const ScriptFailure = {
  Ended: "scriptEnded",
  Lost: "scriptLost",
  Memory: "scriptMemory",
  Name: "scriptName",
  Threw: "scriptThrew",
  Time: "scriptTime",
} as const;

export type ScriptFailure = typeof ScriptFailure[keyof typeof ScriptFailure];

export function decodeScriptFailure(value: unknown, label: string): ScriptFailure {
  const failure = Object.values(ScriptFailure).find((candidate) => candidate === value);
  if (failure === undefined) throw new UndecodableValueError(`${label} is not public`);
  return failure;
}
