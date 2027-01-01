/**
 * Who asks for a start, as the variable that the model names with `camunda:initiator` (CIB-EXT-0062). It is one more start value and not the
 * kernel's issuer, which would go on with a Signal that the same step throws and refuse a start that crosses an asynchronous boundary.
 */
import { VariableEvent, compareStrings, elementScope, elementStart, hooks, programChildren, programElement, programInitiatorOf, rootStarts, triggerCondition, type Program } from "@bpmn-lean/kernel";

import type { EngineBinding, EngineFailure, EngineIntent } from "./common.js";
import { decodedProgram, type RunnableProgram } from "./definition-deployment.js";
import { sameIntent, type PreparedStart } from "./start-dispatch.js";

/** The start gives a value of its own to the variable that holds who asked for it. */
export const engineStarterValueCode = "startStarterGiven";

/**
 * The values that a start by `starter` at the start Event `startEventId` begins with. They stay as they are where nobody is named (`null`), and
 * where the engine leaves the variable to the caller (`beginsOnItsChange`).
 */
export function startedBy({ program }: RunnableProgram, startEventId: string, values: readonly EngineBinding[], starter: string | null): readonly EngineBinding[] | EngineFailure {
  if (starter === null) return values;
  const decoded = decodedProgram(program);
  const name = programInitiatorOf(decoded, null);
  if (name === null || (!waitsForItsJob(decoded, startEventId) && beginsOnItsChange(decoded, name))) return values;
  if (values.some((value) => value.name === name)) {
    return { code: engineStarterValueCode, evidence: `This process records who started it in \`${name}\`. Leave this value out.` };
  }
  // The kernel takes the values in the order of their names alone (`codec.bindingOrder`).
  const later = values.findIndex((value) => compareStrings(value.name, name) > 0);
  const at = later === -1 ? values.length : later;
  return [...values.slice(0, at), { name, value: { kind: "string", value: starter } }, ...values.slice(at)];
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

/**
 * Whether the start Event is marked `asyncBefore`: the instance then drops the events of its start values at the job's boundary, in CIB
 * (`PvmAtomicOperationProcessStart.isAsync`, of the Event that the instance starts at) and in the kernel (CIB-INT-0100).
 */
function waitsForItsJob(program: Program, startEventId: string): boolean {
  const id = rootStarts(program).find(([publicId]) => publicId === startEventId)?.[1];
  const element = id === undefined ? null : programElement(program, id);
  return element !== null && elementStart(element)?.[1].envelope.asyncBefore === true;
}

/**
 * Whether a change of `name` at the start could begin an Event Sub-Process of the process once more. The kernel sets the variable empty before
 * the start values, so the name given as one of them is an `update` where CIB has a single `create`, and a non-interrupting start on a condition
 * fires for every such event that its filters let through (CIB-INT-0100).
 */
function beginsOnItsChange(program: Program, name: string): boolean {
  return programChildren(program, null).some((element) => {
    const scope = elementScope(element);
    const [start, interrupts] = (scope === null ? null : hooks.eventStart(scope[1])) ?? [null, true];
    const condition = start === null || interrupts ? null : triggerCondition(start.trigger);
    return condition !== null && (condition.variableName === null || condition.variableName === name) &&
      (condition.variableEvents.length === 0 || condition.variableEvents.includes(VariableEvent.Update));
  });
}
