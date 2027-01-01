/**
 * Who asks for a start, as the variable that the model names with `camunda:initiator` (CIB-EXT-0062). It is one more start value and not the
 * kernel's issuer, which would go on with a Signal that the same step throws and refuse a start that crosses an asynchronous boundary.
 */
import { compareStrings } from "@bpmn-lean/kernel";

import type { EngineBinding, EngineFailure, EngineIntent } from "./common.js";
import { decodedProgram, type RunnableProgram } from "./definition-deployment.js";
import { sameIntent, type PreparedStart } from "./start-dispatch.js";
import { starterVariable } from "./starter-variable.js";

/** The start gives a value of its own to the variable that holds who asked for it. */
export const engineStarterValueCode = "startStarterGiven";

/**
 * The values that a start by `starter` at the start Event `startEventId` begins with. They stay as they are, without `namesStarter`, where
 * nobody is named (`null`), and where the engine leaves the variable to the caller (`starterVariable`).
 */
export function startedBy({ program }: RunnableProgram, startEventId: string, values: readonly EngineBinding[], starter: string | null):
  Readonly<{ variables: readonly EngineBinding[]; namesStarter: boolean }> | EngineFailure {
  const name = starter === null ? null : starterVariable(decodedProgram(program), startEventId);
  if (starter === null || name === null) return { variables: values, namesStarter: false };
  if (values.some((value) => value.name === name)) {
    return { code: engineStarterValueCode, evidence: `This process records who started it in \`${name}\`. Leave this value out.` };
  }
  // The kernel takes the values in the order of their names alone (`codec.bindingOrder`).
  const later = values.findIndex((value) => compareStrings(value.name, name) > 0);
  const at = later === -1 ? values.length : later;
  return { variables: [...values.slice(0, at), { name, value: { kind: "string", value: starter } }, ...values.slice(at)], namesStarter: true };
}

/**
 * The start that `prepare` makes with `starter`, or without it where only that one has the intent `expected` of a stored start: who asked may
 * stand beside a start whose intent was made without the name, and such a start is sent as it was accepted.
 */
export function asStored<Refusal extends object>(prepare: (starter: string | null) => PreparedStart | Refusal, starter: string | null, expected: EngineIntent | null): PreparedStart | Refusal {
  const isExpected = (start: PreparedStart | Refusal): boolean => expected === null || ("intent" in start && sameIntent(start.intent, expected));
  const named = prepare(starter);
  return starter === null || isExpected(named) ? named : prepare(null);
}
