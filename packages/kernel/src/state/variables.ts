/**
 * Writing variables, transcribed from `Kernel/State/Variables.lean`: the frame a write lands in (`declaring`, `owner`),
 * the two write primitives, `setVariable` and `removeVariable`, which log each write for `Hooks.written`, and the variables
 * the transaction alone holds. Part of the State layer, above `state.ts`: `feature/data.ts`, the only writer of variables
 * (guard 17), imports it directly, as does `step/commit.ts` for the commit's drop.
 */
import { compareStrings, type ElementId, type Value, VariableEvent } from "../il/types.js";
import {
  calledRoot, compareScopeOccurrenceId, insertVariable, type ScopeOccurrenceId, scopeParent, type State, stands,
  orderedErase, orderedHas, orderedInsert, orderedModify, ownVariableSet,
  scopeOf,
} from "../state.js";

/**
 * The nearest occurrence of the Scope `element` from `scope` outward, up to the root of its process instance: the
 * occurrence whose frame holds the items `element` declares for a site in `scope`.
 */
export function declaring(state: State, scope: ScopeOccurrenceId, element: ElementId): ScopeOccurrenceId | null {
  for (let current: ScopeOccurrenceId | null = scope; current !== null; current = scopeParent(current)) {
    const frame = current;
    if (scopeOf(state, frame)?.element === element) return frame;
    if (calledRoot(state, frame) || !stands(state, frame)) return null;
  }
  return null;
}

/** Whether the own variables of `scope` bind `name`. */
export function bindsOwn(state: State, scope: ScopeOccurrenceId, name: string): boolean {
  return orderedHas(ownVariableSet(state, scope), name, compareStrings);
}

/** The innermost scope visible from `scope` that declares `name`, up to the root of its process instance. */
export function owner(state: State, scope: ScopeOccurrenceId, name: string): ScopeOccurrenceId | null {
  for (let current: ScopeOccurrenceId | null = scope; current !== null; current = scopeParent(current)) {
    if (bindsOwn(state, current, name)) return current;
    if (calledRoot(state, current) || !stands(state, current)) return null;
  }
  return null;
}

/** Set `name` in `target`'s own variables and log the write. */
export function setVariable(state: State, target: ScopeOccurrenceId, name: string, value: Value): State {
  const current = ownVariableSet(state, target);
  const kind = orderedHas(current, name, compareStrings) ? VariableEvent.Update : VariableEvent.Create;
  return {
    ...state,
    writes: [...state.writes, { scope: target, name, kind }],
    variables: orderedInsert(state.variables, target, insertVariable(current, name, value), compareScopeOccurrenceId),
  };
}

/** Set `name` in `target`'s own variables without logging the write, so that no Conditional item is offered it (`Writer.offered`). */
export function setUnoffered(state: State, target: ScopeOccurrenceId, name: string, value: Value): State {
  return { ...setVariable(state, target, name, value), writes: state.writes };
}

/** Set `name` in `target`'s own variables, logging the write when the writer's writes are `offered` (`Writer.offered`). */
export function setVariableAs(state: State, offered: boolean, target: ScopeOccurrenceId, name: string, value: Value): State {
  return offered ? setVariable(state, target, name, value) : setUnoffered(state, target, name, value);
}

/** Delete `name` from `target`'s own variables and log the deletion. */
export function removeVariable(state: State, target: ScopeOccurrenceId, name: string): State {
  return {
    ...state,
    writes: [...state.writes, { scope: target, name, kind: VariableEvent.Delete }],
    // Lean's `TreeMap.modify` of `TreeMap.erase`: a scope that holds no variables stays without an entry.
    variables: orderedModify(state.variables, target, compareScopeOccurrenceId, (entries) => orderedErase(entries, name, compareStrings)),
  };
}

/** Lean's `state.transients.contains (scope, name)`. */
export function holdsTransient(state: State, scope: ScopeOccurrenceId, name: string): boolean {
  return (state.transients ?? []).some(([held, variable]) => variable === name && compareScopeOccurrenceId(held, scope) === 0);
}

/** Hold `name` of `scope`'s own variables for the transaction alone. */
export function holdTransient(state: State, scope: ScopeOccurrenceId, name: string): State {
  return holdsTransient(state, scope, name) ? state : { ...state, transients: [[scope, name], ...(state.transients ?? [])] };
}

/**
 * The state without its transient variables, which `orderJournal` commits: no Conditional reads the drop as a write and no
 * journal fact records it, as CIB ends the transaction without one.
 */
export function dropTransients(state: State): State {
  const { transients, ...rest } = state;
  if (transients === undefined) return state;
  return {
    ...rest,
    variables: transients.reduce((kept, [scope, name]) =>
      orderedModify(kept, scope, compareScopeOccurrenceId, (entries) => orderedErase(entries, name, compareStrings)), state.variables),
  };
}
