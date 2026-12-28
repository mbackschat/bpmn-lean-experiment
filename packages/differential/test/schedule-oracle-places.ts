/**
 * Whether everything that stands in a committed state stands where the order check takes it to stand. Every excuse of
 * `flow.concurrentWrite` and `flow.concurrentInterference` rests on one rule, `standingPlaces`: a run of an element stands in the Scope that
 * declares it, at a called process's level in a Call of it, and a compensation handler beside a throw or Cancel End that may
 * begin it. A state that breaks the rule shows a false excuse even where no two orders of the model differ.
 *
 * Each occurrence and each scope occurrence is held to one step outward, so its whole way outward follows by the steps of what
 * holds it. The state nests an element in itself: a loop's instance in its body, an Activity in its own variables, and a handler in the
 * context the run of its throw entered for it. That run names the throw, and a group of records it runs together
 * (`RunEndTag.Group`) stands between them without work of its own. A Cancel End and a raise that compensates the Scopes it leaves
 * are gone when their handlers run, so of them the rule only has to lead outward to the Scope the run lies in.
 *
 * An Event Sub-Process that waits keeps its start reserved in the Scope around it: no run of the start, so it stands where the Event
 * Sub-Process does.
 *
 * Where the rule makes no claim, a handler of a program with a throw whose handlers are not settled, there is nothing to hold.
 * The rule never reads the order check's answer, so a state of a refused model is held to it like one of an admitted model.
 */
// guard-exception(16): lean-law Kernel.AdmissionRegistry.standingPlaces: holds the states the schedule oracle reaches under every choice, which Lean's runner never runs beyond the default, to the rule both kernels state
import {
  ActivationRole, ResumeTag, RunEndTag, elementEnvelope, elementHeader, occurrenceList, orderedEntries, orderedValues, scopeList, scopeParent,
  type CompensationRun, type Program, type ScopeOccurrenceId, type State,
} from "@bpmn-lean/kernel";
// guard-exception(16): lean-law Kernel.AdmissionRegistry.standingPlaces: holds the states the schedule oracle reaches under every choice, which Lean's runner never runs beyond the default, to the rule both kernels state
import { standingPlaces } from "@bpmn-lean/kernel/admission";

/** For each element whether it is a compensation handler and where its runs stand, `null` at the root process's level or, of a handler, where no claim is made. */
export type Places = ReadonlyMap<string, Readonly<{ handles: boolean; around: readonly string[] | null }>>;

/** The rule admission's excuses read. */
export const placesOf = (program: Program): Places =>
  new Map(standingPlaces(program).map(([id, handles, around]) => [id, { handles, around }]));

/** What of `state` stands where `places` does not put it, each with its occurrence. */
export function misplacedIn(program: Program, places: Places, state: State): string[] {
  const scopes = new Map(scopeList(state.scopes).map((scope) => [scope.id, scope]));
  const holders = new Map<ScopeOccurrenceId, CompensationRun>();
  for (const run of orderedValues(state.slots.compensation.runs)) for (const [context] of orderedEntries(run.running)) holders.set(context, run);
  const hosts = new Map(program.elements.flatMap((host) => (elementEnvelope(host)?.boundaries ?? []).map(({ id }) => [id, elementHeader(host).id] as const)));

  const nameOf = (scope: ScopeOccurrenceId): string => scopes.get(scope)?.element ?? "the root process";
  /** Whether work of `id`, which is no handler's beginning, may stand directly in `scope`: a boundary stands where its host does. */
  const standsAt = (id: string, scope: ScopeOccurrenceId): boolean => {
    const element = hosts.get(id) ?? id;
    const inside = scopes.get(scope)?.element ?? null;
    if (inside === element) return true;
    const place = places.get(element);
    if (place === undefined || place.handles) return false;
    return inside === null ? place.around === null : place.around?.includes(inside) ?? false;
  };
  /** Whether some way outward from the element `from` meets `to`. */
  const leadsTo = (from: string, to: string | null): boolean => {
    const found = new Set([from]);
    for (const id of found) {
      const place = places.get(id);
      if (id === to || (to === null && place?.around === null && !place.handles)) return true;
      for (const around of place?.around ?? []) found.add(around);
    }
    return false;
  };
  /** Whether the handler `id`, whose context `run` holds, stands beside a throw that may begin it. */
  const besideThrow = (id: string, run: CompensationRun): boolean => {
    const around = places.get(id)?.around ?? null;
    if (around === null) return true;
    let outer = run;
    while (outer.onEnd.tag === RunEndTag.Group) {
      const next = holders.get(outer.scope);
      if (next === undefined) return false;
      outer = next;
    }
    const thrower = outer.trigger.element;
    const inside = scopes.get(outer.scope)?.element ?? null;
    if (outer.trigger.role === ActivationRole.ErrorExit) return inside === thrower && around.some((raiser) => leadsTo(raiser, thrower));
    const waits = outer.onEnd.waiting?.tag === ResumeTag.Complete;
    return around.includes(thrower) && (waits ? standsAt(thrower, outer.scope) : leadsTo(thrower, inside));
  };

  const found: string[] = [];
  const breach = (what: string, id: string, scope: ScopeOccurrenceId): void => {
    const around = places.get(id)?.around;
    found.push(`${what} stands in ${nameOf(scope)}, the rule says ${around === undefined || around === null ? "at the root process" : around.join(" or ") || "nowhere"}`);
  };
  for (const { id, element } of scopes.values()) {
    const parent = scopeParent(id);
    if (element === null || parent === null) continue;
    const run = holders.get(id);
    if (run === undefined) { if (!standsAt(element, parent)) breach(`the scope occurrence ${id} of ${element}`, element, parent); continue; }
    if (places.get(element)?.handles === true && !besideThrow(element, run)) breach(`the handler ${element} that ${run.trigger.element} began (${id})`, element, run.scope);
  }
  for (const { id, element, scope, begun } of occurrenceList(state.occurrences)) {
    const reserving = begun ? [] : places.get(element)?.around ?? [];
    if (![element, ...reserving].some((standing) => standsAt(standing, scope))) breach(`the occurrence ${id} of ${element}`, element, scope);
  }
  return found;
}
