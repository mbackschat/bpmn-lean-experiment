/**
 * Entering a called process instance, transcribed from `Kernel/State/Called.lean`: the scope occurrence a Call
 * Activity's called process instance roots in, and the name it takes (`calledBy`). Part of the State layer,
 * above `state.ts`; its one caller, `feature/work/call.ts`, imports it directly.
 */
import { type DefinitionRef, type Program, programPublicId } from "../il/types.js";
import {
  type Binding, calledBy, compareInstanceName, compareScopeOccurrenceId, enterScope, instanceFacts, instanceOf, keyOf, type Occurrence, orderedInsert, orderedModify,
  entryFacts, recordWrites, ScopeNameTag, type ScopeOccurrenceId, variableList, variablesOfBindings,
  type State, WriteSourceTag,
} from "../state.js";
import { countMark } from "./busy.js";

/**
 * Enter the called process instance of the Call occurrence `call`, with the given variables: a scope occurrence that
 * is the called instance's root, recording the definition the Call bound for this instance and the business key its
 * `camunda:in businessKey` gave it, if any. The instance is named by the
 * Call's authored identifier (`programPublicId`), so a Call in another deployment's process that a program carries as a
 * renamed copy names its instance as that process's own deployment does (PC-SCOPE-03).
 */
export function enterCalled(
  state: State,
  program: Program,
  call: Occurrence,
  variables: readonly Binding[],
  definition: DefinitionRef,
  businessKey: string | null = null,
): readonly [State, ScopeOccurrenceId] {
  const caller = instanceOf(state, call.scope);
  const [entered, id] = enterScope(state, call.element, call.scope, variables, call.id);
  const calledInstance = calledBy(caller, programPublicId(program, call.element), call.activation);
  const source = { tag: WriteSourceTag.Instance, name: calledInstance } as const;
  const called: State = {
      ...entered,
      scopes: orderedModify(entered.scopes, id, compareScopeOccurrenceId, (occurrence) => ({ ...occurrence, calledInstance })),
      calledIn: countMark(entered.calledIn, [calledInstance], compareInstanceName),
      slots: { ...entered.slots, instances: orderedInsert(entered.slots.instances, id, { businessKey, definition }, compareScopeOccurrenceId) },
      draft: {
        ...entered.draft,
        instances: [...instanceFacts(entered.draft), { processInstanceId: calledInstance, definition, businessKey, caller: keyOf(state, call) }],
      },
    };
  return [recordWrites(called, entryFacts({ tag: ScopeNameTag.Instance, name: calledInstance }, source, null,
    variableList(variablesOfBindings(variables)))), id];
}
