/** Where a value that a User Task's completion sets ends, for whoever is told of it before. */
import {
  MultiInstanceCounters, elementEnvelope, elementHeader, multiInstanceCounterNames, programElement, programItemScope, type Element, type Program,
} from "@bpmn-lean/kernel";

import { outputOrigins, type OutputOrigin } from "./task-outputs.js";

type ElementId = Parameters<typeof programElement>[1];

/**
 * What holds a variable at an Activity: its input parameter, its loop as the element of each round, its loop as a counter, or a Property
 * or Data Object that it declares.
 */
type Holding = "input" | "loopElement" | "loopCounter" | "declared";

/** The Activity whose own variable `name` a value set under that name replaces, so that the value ends with it. */
export type EntryEnd = Readonly<{ holder: ElementId; holding: "input" | "loopElement"; name: string }>;

export const mayRead = ({ reads, readsAny }: OutputOrigin, name: string): boolean => readsAny || reads.includes(name);

/**
 * The first element from `at` outward that holds a variable `name` of its own, `null` where none does. A value is set in the nearest scope
 * that has the name and else in the process instance, as in CIB (`AbstractVariableScope#setVariable`); an input parameter and a loop set
 * theirs in the scope of the Activity itself (`InputParameter#execute`, `MultiInstanceActivityBehavior#setLoopVariable`).
 */
export function holderOf(program: Program, at: ElementId | null, name: string): Readonly<{ element: Element; holding: Holding }> | null {
  const element = at === null ? null : programElement(program, at);
  if (element === null) return null;
  const { id, parent } = elementHeader(element);
  const holding = holdingOf(program, element, id, name);
  return holding === null ? holderOf(program, parent, name) : { element, holding };
}

function holdingOf(program: Program, element: Element, id: ElementId, name: string): Holding | null {
  if (programItemScope(program, name) === id) return "declared";
  const envelope = elementEnvelope(element);
  if (envelope === null) return null;
  if (envelope.inputs.some(({ target }) => target === name)) return "input";
  if (envelope.multiInstance === null) return null;
  const { inputDataItemName, elementVariable } = envelope.multiInstance;
  if ((inputDataItemName ?? elementVariable) === name) return "loopElement";
  return program.options.multiInstanceCounters === MultiInstanceCounters.CibLocals && multiInstanceCounterNames.includes(name) ? "loopCounter" : null;
}

/**
 * The outermost Activity with which a value set under `name` from `at` outward ends, through every output that passes it on or computes
 * from it; `null` where it stays in the process instance, or in an item that a Sub-Process declares, which says itself that it ends there.
 */
export function endOf(program: Program, at: ElementId | null, name: string): EntryEnd | null {
  const held = holderOf(program, at, name);
  if (held === null || held.holding === "declared" || held.holding === "loopCounter") return null;
  const { id, parent } = elementHeader(held.element);
  const origins = outputOrigins(elementEnvelope(held.element)!, program.options);
  const further = [...origins].filter(([, origin]) => mayRead(origin, name)).map(([target]) => endOf(program, parent, target));
  return outermost(program, [...further, { holder: id, holding: held.holding, name }]);
}

/** Of `ends` around one place the outermost, `null` where one of them is. */
export function outermost(program: Program, ends: readonly (EntryEnd | null)[]): EntryEnd | null {
  const depth = (id: ElementId | null): number => {
    const element = id === null ? null : programElement(program, id);
    return element === null ? 0 : 1 + depth(elementHeader(element).parent);
  };
  return ends.reduce((found, end) => found === null || end === null ? null : depth(end.holder) < depth(found.holder) ? end : found);
}
