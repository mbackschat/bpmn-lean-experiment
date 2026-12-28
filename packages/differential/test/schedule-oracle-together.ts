/**
 * Whether what stands in a committed state stands together only where the order check takes it to. The check excuses two units of
 * work by `standingTogether`: an element that never stands twice, one that stands alone in its level, and the elements that may stand
 * beside another. A state that breaks one of the three shows a false excuse even where no two orders of the model differ.
 *
 * Only begun occurrences count, and of a loop its body: the instances stand in the body's own scope occurrence, and a reserved start
 * or a job's reservation has begun nothing. What holds an occurrence stands beside it by itself, so it makes no pair with it. An arrival
 * parked at a join is a token on its flow until the join fires, which is where the rules put it, so of the three claims it is held only
 * to that of an element alone in its level.
 *
 * The journal of the state's last closure is held to a fourth claim, what the entry of an element begins: what starts in a level
 * although no flow, link or throw leads to it and it waits for nothing the entry does not evaluate is begun by the entry. The journal
 * names no parent at a called process's level, so there the Call is the caller of the instance, by its fact in the journal or its scope
 * occurrence in the state. Not covered are the level of the root process, which no element's entry opens, and what starts at the level of
 * a called instance that began in an earlier closure and is gone at the end of this one.
 */
// guard-exception(16): lean-law Kernel.AdmissionRegistry.standingTogether: holds the states the schedule oracle reaches under every choice, which Lean's runner never runs beyond the default, to the rules both kernels state
import {
  ElementTag, EventRoleTag, ScopeKindTag, TriggerTag, elementHeader, elementScope, instanceText, occurrenceList, parkedList, programElement, scopeList, scopeParent,
  type Element, type Occurrence, type Program, type ScopeOccurrenceId, type State,
} from "@bpmn-lean/kernel";
// guard-exception(16): lean-law Kernel.AdmissionRegistry.standingTogether: holds the states the schedule oracle reaches under every choice, which Lean's runner never runs beyond the default, to the rules both kernels state
import { standingPlaces, standingTogether } from "@bpmn-lean/kernel/admission";

export type Together = Readonly<{ once: boolean; alone: boolean; begins: ReadonlySet<string>; beside: ReadonlySet<string> }>;

/** The claims for one element, `null` for a boundary Event, which is no element. */
export type Claims = (id: string) => Together | null;

/** The claims admission's excuses read, each element's asked for once. */
export function claimsOf(program: Program): Claims {
  const known = new Map<string, Together | null>();
  return (id) => {
    if (known.has(id)) return known.get(id)!;
    const told = standingTogether(program, id);
    const claims = told === null ? null : { once: told[0], alone: told[1], begins: new Set(told[2]), beside: new Set(told[3]) };
    known.set(id, claims);
    return claims;
  };
}

/** What of `state` stands together against `claims`, each pair once. */
export function apartIn(program: Program, claims: Claims, state: State): string[] {
  const scopes = new Map(scopeList(state.scopes).map((scope) => [scope.id, scope]));
  const standing = occurrenceList(state.occurrences).filter(({ element, scope, begun }) => begun && scopes.get(scope)?.element !== element && claims(element) !== null);
  /** Whether `inner` runs in a scope occurrence `outer` owns. */
  const holds = (outer: Occurrence, inner: Occurrence): boolean => {
    for (let at: ScopeOccurrenceId | null = inner.scope; at !== null; at = scopeParent(at)) if (scopes.get(at)?.occurrence === outer.id) return true;
    return false;
  };
  const parked = new Set(parkedList(state.slots.parked).map(({ occurrence }) => occurrence));
  const parentOf = (id: string): string | null => elementHeader(programElement(program, id)!).parent;

  const found: string[] = [];
  for (const [index, first] of standing.entries()) {
    for (const second of standing.slice(index + 1)) {
      const pair = `${first.element} (${first.id}) and ${second.element} (${second.id})`;
      const claimed = [claims(first.element)!, claims(second.element)!] as const;
      const waits = parked.has(first.id) || parked.has(second.id);
      if (!waits && first.element === second.element && claimed[0].once) found.push(`${pair} stand, the rule says once`);
      if (holds(first, second) || holds(second, first)) continue;
      if (parentOf(first.element) === parentOf(second.element) && claimed.some(({ alone }) => alone)) found.push(`${pair} stand, the rule says one of them stands alone in its level`);
      if (!waits && (!claimed[0].beside.has(second.element) || !claimed[1].beside.has(first.element))) found.push(`${pair} stand beside each other, the rule says never`);
    }
  }
  return found;
}

/** What the last closure of `state` began in a level by its entry though `claims` do not name it there. */
export function begunUnnamed(program: Program, claims: Claims, state: State): string[] {
  const handlers = new Set(standingPlaces(program).filter(([, handles]) => handles).map(([id]) => id));
  const led = new Set(program.flows.map(({ target }) => target));
  /** Whether something other than the entry of its level begins `element`. */
  const elsewhere = (element: Element): boolean => {
    const { id } = elementHeader(element);
    const kind = elementScope(element)?.[1].kind;
    return led.has(id) || handlers.has(id) || (element.tag === ElementTag.Event && element.payload.role.tag === EventRoleTag.LinkCatch) ||
      (kind?.tag === ScopeKindTag.EventSubProcess && kind.start.trigger.tag !== TriggerTag.Condition);
  };
  const callers = new Map<string, string | null>([
    ...scopeList(state.scopes).flatMap(({ calledInstance, element }) => calledInstance === null ? [] : [[instanceText(calledInstance), element] as const]),
    ...state.journal.flatMap(({ instances }) => instances ?? []).map(({ processInstanceId, caller }) => [instanceText(processInstanceId), caller?.element ?? null] as const),
  ]);
  return state.journal.flatMap(({ started }) => started).flatMap(({ occurrence, parent }) => {
    const element = programElement(program, occurrence.element);
    const opener = parent?.element ?? callers.get(instanceText(occurrence.processInstanceId)) ?? null;
    if (element === null || opener === null || opener === occurrence.element || elsewhere(element)) return [];
    return claims(opener)?.begins.has(occurrence.element) === true ? [] : [`${occurrence.element} began in ${opener}, whose entry the rule says does not begin it`];
  });
}
