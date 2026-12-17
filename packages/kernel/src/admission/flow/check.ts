/**
 * The walk checker, transcribed from `Kernel/Admission/Flow/Check.lean`: a closure walk's answer is accepted only once
 * it is closed under the walk's rules. `closureWalk` is an untrusted search: its fuel, and the fuel of the searches it
 * calls (`ancestors`, `declaredIn`, `catchers`), answer what was found when it runs out. `walkChecked` accepts the
 * visits the search took only when they hold every visit the walk began with and every visit one of them leads to by
 * the rules of `Kernel.Laws.Flow.Walked`, each looked up by its identifier and the called instances it lies in
 * (`Taken`), so a search cut short fails the check and admission refuses (`Kernel.Laws.Admission.Flow` proves the check
 * sound). Where a rule recurses, through the Scopes enclosing an element, the elements declared under a level, or the
 * Calls a raise passes outward from a called process, the checker takes a candidate list from a search and checks it
 * closed under the rule's one step.
 */
import {
  assertNever,
  elementEnvelope,
  elementHeader,
  elementScope,
  programBoundary,
  programChildren,
  programElement,
  programProcessOf,
  programSiblings,
  scopeKindStart,
  type Element,
  type ElementId,
  type Program,
} from "../../il/types.js";
import { noNames, type NameSet } from "../../il/reads.js";
import {
  VisitTag,
  calledChain,
  calledEntry,
  callersOf,
  chainOf,
  closureWalk,
  conditionalCatches,
  contribution,
  declaredIn,
  entering,
  handedTo,
  handler,
  holdsId,
  onwardAlong,
  originsOf,
  releasedBy,
  runsThrough,
  signalsCaught,
  startingSubProcesses,
  toComplete,
  toEnter,
  toPass,
  usesOf,
  visitKey,
  type Closure,
  type Reading,
  type Taken,
  type Visit,
  type Walk,
  firedAlong,
} from "./closure.js";

/** The visit of the program's own element or boundary with `visit`'s identifier, `null` where the program has none. */
function canonicalVisit(program: Program, visit: Visit): Visit | null {
  switch (visit.tag) {
    case VisitTag.Enters:
    case VisitTag.Completes:
    case VisitTag.Passes:
    case VisitTag.Released: {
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
  const scope = chain.find((candidate) => !startsEventSubProcess(candidate)) ?? null;
  const top = scope === null ? null : elementHeader(scope).id;
  return declaredChecked(program, handlerLevel(program, thrower, chain))?.filter((element) => handler(reading, element) && handedTo(program, top, element)) ?? null;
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
export function catchersChecked(reading: Reading, program: Program, element: Element): Visit[] | null {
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

/** What `element`'s completion makes besides the catchers of a raise (`besides`), from checked handlers. */
function besidesChecked(reading: Reading, program: Program, element: Element): Visit[] | null {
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
  return [...handlers.map(toEnter), ...continued, ...signalsCaught(program, element)];
}

/**
 * Where a raise from `element`, lying in the called instances `chain` names, may be caught (`catchersAlong`), from
 * checked catchers: its own level's, then the innermost instance's Call, passed, and that Call's along the rest.
 */
function catchersAlongChecked(reading: Reading, program: Program, element: Element, chain: readonly ElementId[]): Taken[] | null {
  const [id, ...rest] = chain;
  if (id === undefined) return catchersChecked(reading, program, element)?.map((visit) => [visit, []] as const) ?? null;
  const own = localCatchers(reading, program, element);
  if (own === null) return null;
  const inner = own.map((visit) => [visit, chain] as const);
  const call = programElement(program, id);
  if (call === null) return inner;
  const outer = catchersAlongChecked(reading, program, call, rest);
  return outer === null ? null : [...inner, [toPass(call), rest] as const, ...outer];
}

/**
 * The visits `element`'s completion makes beside its own way from a visit lying in the called instances `chain` names
 * (`beyondAlong`), from checked catchers and handlers.
 */
function beyondAlongChecked(reading: Reading, program: Program, element: Element, chain: readonly ElementId[]): Taken[] | null {
  const raised = reading.raises(element) ? catchersAlongChecked(reading, program, element, chain) : [];
  if (raised === null) return null;
  const others = besidesChecked(reading, program, element);
  return others === null ? null : [...raised, ...others.map((visit) => [visit, []] as const)];
}

/** Whether the walk stops at `element` and only begins it. */
const stopsAt = (reading: Reading, walk: Walk, element: Element): boolean => walk.stop(element) && !runsThrough(reading, element);

/**
 * The visits one visit, lying in the called instances `chain` names, leads to by the walk's rules, `null` where a
 * recursive part fails its closure check: a fired boundary enters its targets, a completion goes on (`onwardAlong`),
 * makes what it makes beside (`beyondAlongChecked`) and, ascending, may begin its loop's next instance; an entered
 * element makes its entry visits (`entering`), a Call's into the called instance it starts (`calledEntry`), and, unless
 * the walk stops there, completes.
 */
function walkNext(reading: Reading, program: Program, walk: Walk, chain: readonly ElementId[], visit: Visit): Taken[] | null {
  switch (visit.tag) {
    case VisitTag.Fires:
      return firedAlong(program, visit.boundary, chain);
    case VisitTag.Passes:
      return [];
    case VisitTag.Released:
      return [[toEnter(visit.element), chain] as const];
    case VisitTag.Completes: {
      const beside = beyondAlongChecked(reading, program, visit.element, chain);
      if (beside === null) return null;
      return [...onwardAlong(reading, program, walk, visit.element, chain), ...beside,
        ...(walk.ascends && reading.nextInstance(visit.element) ? [[toEnter(visit.element), chain] as const] : [])];
    }
    case VisitTag.Enters: {
      const entry: Taken[] = [
        ...entering(reading, program, visit.element).map((next) => [next, chain] as const),
        ...calledEntry(program, visit.element).map((next) => [next, calledChain(elementHeader(visit.element).id, chain)] as const),
      ];
      if (stopsAt(reading, walk, visit.element)) return entry;
      const beside = beyondAlongChecked(reading, program, visit.element, chain);
      if (beside === null) return null;
      return [...entry, ...onwardAlong(reading, program, walk, visit.element, chain), ...beside];
    }
  }
  return assertNever(visit);
}

/**
 * The names a visit writes, which arm every Conditional of the program in its closure and release what waits on them
 * (`releasedBy`): a boundary's catch writes, an element's run (`contribution`), and an entered element only when the walk
 * does not stop there.
 */
function writesIn(reading: Reading, program: Program, walk: Walk, visit: Visit): NameSet {
  switch (visit.tag) {
    case VisitTag.Fires:
      return { names: reading.fires(visit.boundary), all: false };
    case VisitTag.Passes:
    case VisitTag.Completes:
      return contribution(reading, program, visit.element).footprint.writes;
    case VisitTag.Enters:
      return stopsAt(reading, walk, visit.element) ? noNames : contribution(reading, program, visit.element).footprint.writes;
    case VisitTag.Released:
      return noNames;
  }
  return assertNever(visit);
}

/** A taken visit's identity: its visit's (`visitKey`) and its chain. */
const takenKey = ([visit, chain]: Taken): string => JSON.stringify([visitKey(visit), chain]);

/**
 * Whether `taken`, a search's answer for the walk from `begun`, is closed under the walk's rules: it holds `begun`
 * outside every called instance and everything a member leads to (`walkNext`), each by its identifier (`visitKey`) and
 * its chain, every member is the program's own (`canonicalVisit`), every release a member's writes may make
 * (`releasedBy`) of what may be held beside the unit or another member enters, and once a member writes, every Conditional catch, boundary and Event Sub-Process start of the program,
 * the last two outside every called instance.
 */
export function walkChecked(reading: Reading, program: Program, walk: Walk, begun: readonly Visit[], taken: readonly Taken[]): boolean {
  const keys = new Set(taken.map(takenKey));
  const member = (visit: Taken): boolean => keys.has(takenKey(visit));
  if (!begun.every((visit) => member([visit, []]))) return false;
  const begins = new Set(taken.map(([visit]) => entered(visit)));
  const mayWait = (element: Element): boolean => (walk.mayWait?.(element) ?? true) || begins.has(elementHeader(element).id);
  let writes = false;
  for (const [visit, chain] of taken) {
    const canonical = canonicalVisit(program, visit);
    if (canonical === null) return false;
    const next = walkNext(reading, program, walk, chain, canonical);
    if (next === null || !next.every(member)) return false;
    const written = writesIn(reading, program, walk, canonical);
    if (!releasedBy(program, written, mayWait).every((release) => member([release, []]))) return false;
    writes ||= written.names.length > 0 || written.all;
  }
  return !writes || conditionalCatches(program).every((visit) => member([visit, []]));
}

/** The element an entry visit begins, `null` for any other visit. */
function entered(visit: Visit): ElementId | null {
  return visit.tag === VisitTag.Enters ? elementHeader(visit.element).id : null;
}

/**
 * The closure walk from `begun`, its answer checked (`walkChecked`): a closure whose `checked` is false is one the search
 * may have cut short, which admission's order checks refuse. Its `exposed` are the elements its checked answer begins
 * outside every called instance a Call of the walk started (`Kernel.Laws.Flow.Shared`), its `uses` what the elements it
 * ran and the names it wrote act on (`usesOf`).
 */
export function checkedWalk(reading: Reading, program: Program, walk: Walk, begun: readonly Visit[]): Closure {
  const found = closureWalk(reading, program, walk, begun);
  return {
    ...found,
    checked: walkChecked(reading, program, walk, begun, found.taken),
    uses: usesOf(reading, program, found.completed, found.footprint.writes),
    exposed: found.taken.flatMap(([visit, chain]) => {
      const id = chain.length === 0 ? entered(visit) : null;
      return id === null ? [] : [id];
    }),
  };
}
