/**
 * The variable that a process names with `camunda:initiator`, and the starts at which the engine gives it no name (CIB-EXT-0062).
 */
import { VariableEvent, elementStart, programElement, programInitiatorOf, rootStarts, runProcessEventStarts, triggerCondition, type Program } from "@bpmn-lean/kernel";

import type { EngineDefinitionNotice } from "./definition.js";

/**
 * The variable that holds who asked for a start at `startEventId`; `null` where the process names none, and where the name could begin an
 * Event Sub-Process once more (`beginsOnItsChange`).
 */
export function starterVariable(program: Program, startEventId: string): string | null {
  const name = programInitiatorOf(program, null);
  return name === null || (!waitsForItsJob(program, startEventId) && beginsOnItsChange(program, name)) ? null : name;
}

/** Each start of the process that begins without the name though the model asks for it, for its author; the detail is the variable. */
export function starterNotices(program: Program): readonly EngineDefinitionNotice[] {
  const name = programInitiatorOf(program, null);
  if (name === null) return [];
  return rootStarts(program).flatMap(([element]) => starterVariable(program, element) === null ? [{ code: "engine.starterNotGiven", element, detail: name }] : []);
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
  return runProcessEventStarts(program).some(([start, interrupts]) => {
    const condition = interrupts ? null : triggerCondition(start.trigger);
    return condition !== null && (condition.variableName === null || condition.variableName === name) &&
      (condition.variableEvents.length === 0 || condition.variableEvents.includes(VariableEvent.Update));
  });
}
