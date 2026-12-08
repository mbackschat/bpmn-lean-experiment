/**
 * The walk checker, transcribed from `Kernel/Admission/Flow/Check.lean`: a closure walk's answer is accepted only once
 * it is closed under the walk's rules. `closureWalk` is an untrusted search: its fuel, and the fuel of the searches it
 * calls (`ancestors`, `declaredIn`, `catchers`), answer what was found when it runs out. `walkChecked` accepts the
 * visits the search took only when they hold every visit the walk began with and every visit one of them leads to by
 * the rules of `Kernel.Laws.Flow.Reaches`, each looked up by its identifier, so a search cut short fails the check and
 * admission refuses (`Kernel.Laws.Admission.Flow` proves the check sound). Where a rule recurses, through the Scopes
 * enclosing an element, the elements declared under a level, or the Calls a raise passes outward from a called process,
 * the checker takes a candidate list from a search and checks it closed under the rule's one step.
 */
import {
  assertNever,
  elementEnvelope,
  elementEvent,
  elementHeader,
  elementScope,
  eventPayloadThrow,
  programBoundary,
  programChildren,
  programElement,
  programProcessOf,
  programSiblings,
  scopeKindStart,
  throwView,
  type Element,
  type Program,
} from "../../il/types.js";
import { flowTargets } from "../flow.js";
import {
  VisitTag,
  ancestors,
  callers,
  catching,
  closureWalk,
  conditionalCatches,
  contribution,
  declaredIn,
  entering,
  handler,
  onwardVisits,
  runsThrough,
  signalled,
  startingSubProcesses,
  toComplete,
  toEnter,
  toPass,
  visitKey,
  type Closure,
  type Reading,
  type Visit,
  type Walk,
} from "./closure.js";

/** The visit of the program's own element or boundary with `visit`'s identifier, `null` where the program has none. */
function canonicalVisit(program: Program, visit: Visit): Visit | null {
  switch (visit.tag) {
    case VisitTag.Enters:
    case VisitTag.Completes:
    case VisitTag.Passes: {
      const element = programElement(program, elementHeader(visit.element).id);
      return element === null ? null : { tag: visit.tag, element };
    }
    case VisitTag.Fires: {
      const found = programBoundary(program, visit.boundary.id);
      return found === null ? null : { tag: VisitTag.Fires, boundary: found[1] };
    }
  }
  return assertNever(visit);
}

/**
 * The Scopes enclosing `element`, innermost first, when that list is closed: the parent of `element` and of every member
 * is a member or no element of the program.
 */
function chainOf(program: Program, element: Element): Element[] | null {
  const chain = ancestors(program, elementHeader(element).parent);
  const closed = [element, ...chain].every((member) => {
    const parent = elementHeader(member).parent;
    return parent === null || chain.some((other) => elementHeader(other).id === parent) || programElement(program, parent) === null;
  });
  return closed ? chain : null;
}

/** Whether `found` holds an element with `element`'s identifier. */
const holdsId = (found: readonly Element[], element: Element): boolean =>
  found.some((member) => elementHeader(member).id === elementHeader(element).id);

/**
 * The elements declared in `level` and the Scopes it holds, when that list is closed: every element of `level` and every
 * child of a declared Scope is declared.
 */
function declaredChecked(program: Program, level: readonly Element[]): Element[] | null {
  const declared = declaredIn(program, program.elements.length, level);
  const ids = new Set(declared.map((member) => elementHeader(member).id));
  const has = (element: Element): boolean => ids.has(elementHeader(element).id);
  const closed = level.every(has) && declared.every((member) => {
    const scope = elementScope(member);
    return scope === null || programChildren(program, scope[0].id).every(has);
  });
  return closed ? declared : null;
}

const startsEventSubProcess = (element: Element): boolean => {
  const scope = elementScope(element);
  return scope !== null && scopeKindStart(scope[1].kind) !== null;
};

/**
 * The level whose handlers a Compensation throw or Cancel End of `thrower` may begin, from the Scopes enclosing it
 * innermost first: the children of the nearest that is no Event Sub-Process, or its process level.
 */
function handlerLevel(program: Program, thrower: Element, chain: readonly Element[]): readonly Element[] {
  const scope = chain.find((candidate) => !startsEventSubProcess(candidate)) ?? null;
  return scope === null
    ? programSiblings(program, elementHeader(chain.at(-1) ?? thrower))
    : programChildren(program, elementHeader(scope).id);
}

/** The handlers a Compensation throw or Cancel End of `thrower` may begin, read from a closed chain and a closed declared set. */
function handlersChecked(reading: Reading, program: Program, thrower: Element): Element[] | null {
  const chain = chainOf(program, thrower);
  if (chain === null) return null;
  return declaredChecked(program, handlerLevel(program, thrower, chain))?.filter((element) => handler(reading, element)) ?? null;
}

/** The Calls of the called process `element` belongs to, none at the root process's level. */
function callersOf(program: Program, element: Element): Element[] {
  const process = programProcessOf(program, elementHeader(element));
  return process === null ? [] : callers(program, process);
}

/** `found` and, round by round, the Calls of the called processes its members belong to, until a round adds none. */
function callerClosure(program: Program, fuel: number, found: readonly Element[]): Element[] {
  let closure = [...found];
  for (let left = fuel; left > 0; left -= 1) {
    const before = closure;
    const fresh = before.flatMap((member) => callersOf(program, member)).filter((call) => !holdsId(before, call));
    if (fresh.length === 0) break;
    closure = [...before, ...fresh];
  }
  return closure;
}

/**
 * `element` and every Call a raise from it passes outward, when that list is closed: every Call of the called process a
 * member belongs to is a member. A call cycle is closed and refuses nothing.
 */
function originsOf(program: Program, element: Element): Element[] | null {
  const origins = callerClosure(program, program.elements.length, [element]);
  return origins.every((member) => callersOf(program, member).every((call) => holdsId(origins, call))) ? origins : null;
}

/**
 * The catchers of `element`'s own process level (`catchers` without its callers), from a closed chain: a catching
 * boundary of it or of an enclosing Activity, which also passes its host, and a catching Event Sub-Process of an
 * enclosing Scope or of the process level.
 */
function localCatchers(reading: Reading, program: Program, element: Element): Visit[] | null {
  const chain = chainOf(program, element);
  if (chain === null) return null;
  const atHost = (host: Element): Visit[] => {
    const scope = elementScope(host);
    return [
      ...(elementEnvelope(host)?.boundaries ?? []).filter((attached) => reading.catchesRaise(attached.subscription))
        .flatMap((attached): Visit[] => [{ tag: VisitTag.Fires, boundary: attached }, toPass(host)]),
      ...(scope === null ? [] : startingSubProcesses(programChildren(program, scope[0].id), reading.catchesRaise).map(toEnter)),
    ];
  };
  const top = chain.at(-1) ?? element;
  return [
    ...[...(elementEnvelope(element) === null ? [] : [element]), ...chain].flatMap(atHost),
    ...startingSubProcesses(programSiblings(program, elementHeader(top)), reading.catchesRaise).map(toEnter),
  ];
}

/** Where a raise from `element` may be caught: the catchers of every origin's own level and every Call a raise passes. */
function catchersChecked(reading: Reading, program: Program, element: Element): Visit[] | null {
  const origins = originsOf(program, element);
  if (origins === null) return null;
  const found: Visit[] = [];
  for (const origin of origins) {
    const local = localCatchers(reading, program, origin);
    if (local === null) return null;
    found.push(...local, ...callersOf(program, origin).map(toPass));
  }
  return found;
}

/** The visits `element`'s completion makes beside its own way (`beyond`), from checked catchers and handlers. */
function beyondChecked(reading: Reading, program: Program, element: Element): Visit[] | null {
  const raised = reading.raises(element) ? catchersChecked(reading, program, element) : [];
  if (raised === null) return null;
  const handlers = reading.compensates(element) ? handlersChecked(reading, program, element) : [];
  if (handlers === null) return null;
  const continued: Visit[] = [];
  if (handler(reading, element)) {
    for (const thrower of program.elements.filter((other) => reading.compensates(other))) {
      const begun = handlersChecked(reading, program, thrower);
      if (begun === null) return null;
      if (holdsId(begun, element)) continued.push(...begun.map(toEnter), toComplete(thrower));
    }
  }
  const event = elementEvent(element);
  const thrown = event === null ? null : eventPayloadThrow(event[1]);
  const signals = thrown !== null && throwView(thrown).signal !== null ? program.elements.flatMap((other) => catching(signalled, other)) : [];
  return [...raised, ...handlers.map(toEnter), ...continued, ...signals];
}

/** Whether the walk stops at `element` and only begins it. */
const stopsAt = (reading: Reading, walk: Walk, element: Element): boolean => walk.stop(element) && !runsThrough(reading, element);

/**
 * The visits one visit leads to by the walk's rules, `null` where a recursive part fails its closure check: a fired
 * boundary enters its targets, a completion goes on (`onwardVisits`), makes what it makes beside (`beyondChecked`) and,
 * ascending, may begin its loop's next instance; an entered element makes its entry visits (`entering`) and, unless the
 * walk stops there, completes.
 */
function walkNext(reading: Reading, program: Program, walk: Walk, visit: Visit): Visit[] | null {
  switch (visit.tag) {
    case VisitTag.Fires:
      return flowTargets(program, visit.boundary.outgoing).map(toEnter);
    case VisitTag.Passes:
      return [];
    case VisitTag.Completes: {
      const beside = beyondChecked(reading, program, visit.element);
      if (beside === null) return null;
      return [...onwardVisits(reading, program, walk, visit.element), ...beside,
        ...(walk.ascends && reading.nextInstance(visit.element) ? [toEnter(visit.element)] : [])];
    }
    case VisitTag.Enters: {
      if (stopsAt(reading, walk, visit.element)) return entering(reading, program, visit.element);
      const beside = beyondChecked(reading, program, visit.element);
      if (beside === null) return null;
      return [...entering(reading, program, visit.element), ...onwardVisits(reading, program, walk, visit.element), ...beside];
    }
  }
  return assertNever(visit);
}

/** Whether an element's run writes a name (`contribution`). */
function runWrites(reading: Reading, program: Program, element: Element): boolean {
  const written = contribution(reading, program, element).footprint.writes;
  return written.names.length > 0 || written.all;
}

/**
 * Whether a visit writes a name, which arms every Conditional of the program in its closure: a boundary's catch writes,
 * an element's run, and an entered element only when the walk does not stop there.
 */
function writesIn(reading: Reading, program: Program, walk: Walk, visit: Visit): boolean {
  switch (visit.tag) {
    case VisitTag.Fires:
      return reading.fires(visit.boundary).length > 0;
    case VisitTag.Passes:
    case VisitTag.Completes:
      return runWrites(reading, program, visit.element);
    case VisitTag.Enters:
      return !stopsAt(reading, walk, visit.element) && runWrites(reading, program, visit.element);
  }
  return assertNever(visit);
}

/**
 * Whether `visits`, a search's answer for the walk from `begun`, is closed under the walk's rules: it holds `begun` and
 * everything a member leads to (`walkNext`), each by its identifier (`visitKey`), every member is the program's own
 * (`canonicalVisit`), and once a member writes, every Conditional catch, boundary and Event Sub-Process start of the program.
 */
export function walkChecked(reading: Reading, program: Program, walk: Walk, begun: readonly Visit[], visits: readonly Visit[]): boolean {
  const keys = new Set(visits.map(visitKey));
  const member = (visit: Visit): boolean => keys.has(visitKey(visit));
  if (!begun.every(member)) return false;
  const own = visits.map((visit) => canonicalVisit(program, visit));
  for (const visit of own) {
    if (visit === null) return false;
    const next = walkNext(reading, program, walk, visit);
    if (next === null || !next.every(member)) return false;
  }
  const writes = own.some((visit) => visit !== null && writesIn(reading, program, walk, visit));
  return !writes || conditionalCatches(program).every(member);
}

/**
 * The closure walk from `begun`, its answer checked (`walkChecked`): a closure whose `checked` is false is one the search
 * may have cut short, which admission's order checks refuse.
 */
export function checkedWalk(reading: Reading, program: Program, walk: Walk, begun: readonly Visit[]): Closure {
  const found = closureWalk(reading, program, walk, begun);
  return { ...found, checked: walkChecked(reading, program, walk, begun, found.visits) };
}
