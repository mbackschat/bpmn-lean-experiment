/**
 * The walk checker, transcribed from `Kernel/Admission/Flow/Check.lean`: a closure walk's answer is accepted only once
 * it is closed under the walk's rules. `closureWalk` is an untrusted search: its fuel, and the fuel of the searches it
 * calls (`ancestors`, `declaredIn`, `catchers`), answer what was found when it runs out. `walkChecked` accepts the
 * visits the search took only when they hold every visit the walk began with and every visit one of them leads to by
 * the rules of `Kernel.Laws.Flow.Walked`, each looked up by its identifier and the called instance it lies in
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
import { noNames, union, type NameSet } from "../../il/reads.js";
import {
  VisitTag,
  calledEntry,
  callersOf,
  chainOf,
  closureWalk,
  conditionalCatches,
  declaredIn,
  entering,
  fellows,
  handedTo,
  handler,
  handlersOf,
  holders,
  holdsId,
  onwardAlong,
  originsOf,
  releasedBy,
  signalsCaught,
  startingSubProcesses,
  stopsAt,
  tabled,
  toEnter,
  toPass,
  usesOf,
  visitKey,
  type Closure,
  type Reading,
  type Taken,
  type Visit,
  type Walk,
  endedBy,
  escaped,
  firedVisits,
  passed,
  passing,
  ranElement,
  recurs,
  TaskTag,
  visiting,
  type Task,
  running,
  type Entry,
  type Raise,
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

/**
 * Lean's `exitHandlers`: the handlers a raise leaving the Scopes of `chain` may begin by compensating them (R-22): every
 * handler declared under one of them whose records may reach it (`handedTo`), read from closed declared sets.
 */
function exitHandlers(reading: Reading, program: Program, chain: readonly Element[]): Element[] | null {
  let found: Element[] | null = [];
  for (const scope of [...chain].reverse()) {
    if (found === null) return null;
    const id = elementHeader(scope).id;
    const declared = declaredChecked(program, programChildren(program, id));
    found = declared === null ? null : [...declared.filter((element) => handler(reading, element) && handedTo(program, id, element)), ...found];
  }
  return found;
}

/**
 * The handlers a Compensation throw or Cancel End of `thrower` may begin: every handler declared under the nearest Scope
 * enclosing it that is no Event Sub-Process, or under its process level, whose records may reach it or an Event
 * Sub-Process passed on the way out to it (`handedTo`; the run also takes what one still running would keep), and,
 * where its raise may compensate the Scopes it leaves (`Reading.exitCompensates`), those of every enclosing Scope
 * (`exitHandlers`), read from a closed chain and closed declared sets.
 */
function handlersChecked(reading: Reading, program: Program, thrower: Element): Element[] | null {
  const chain = chainOf(program, thrower);
  if (chain === null) return null;
  const scope = chain.find((candidate) => !startsEventSubProcess(candidate)) ?? null;
  const top = scope === null ? null : elementHeader(scope).id;
  const declared = declaredChecked(program, handlerLevel(program, thrower, chain));
  if (declared === null) return null;
  const passed = scope === null ? chain : chain.slice(0, chain.indexOf(scope));
  const own = declared.filter((element) => handler(reading, element) &&
    (handedTo(program, top, element) || passed.some((around) => handedTo(program, elementHeader(around).id, element))));
  if (!reading.exitCompensates(thrower)) return own;
  const exit = exitHandlers(reading, program, chain);
  return exit === null ? null : [...own, ...exit];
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

/**
 * Each Compensation throw and Cancel End of the program with the handlers it may begin, `Reading.begins`. One whose handlers
 * `handlersChecked` does not settle has no entry, and the checker refuses a walk that asks for it.
 */
export const handlersBegun = (reading: Reading, program: Program): Reading["begins"] =>
  program.elements.filter(reading.compensates).flatMap((thrower) => {
    const handlers = handlersChecked(reading, program, thrower);
    return handlers === null ? [] : [[elementHeader(thrower).id, handlers.map((found) => elementHeader(found).id)] as const];
  });

/**
 * What `element`'s completion makes besides the catchers of a raise (`besides`), from the settled handlers `Reading.begins`
 * lists.
 */
function besidesChecked(reading: Reading, program: Program, element: Element): Visit[] | null {
  const continues = handler(reading, element);
  if (reading.compensates(element) && tabled(reading, element) === null) return null;
  if (continues && program.elements.some((thrower) => reading.compensates(thrower) && tabled(reading, thrower) === null)) return null;
  return [...(reading.compensates(element) ? handlersOf(reading, program, element).map(toEnter) : []),
    ...(continues ? fellows(reading, program, element) : []), ...signalsCaught(program, element)];
}

/**
 * What one visit, lying in the called instance `top` started, leads to by the walk's rules, `null` where a recursive part
 * fails its closure check: a fired boundary enters its targets; a completion goes on (`onwardAlong`), raises, makes what it
 * makes beside (`besidesChecked`) and, ascending, may begin its loop's next instance; an entered element makes its entry
 * visits (`entering`), a Call enters the called instance it starts and, unless the walk stops there, completes.
 */
function visitSteps(reading: Reading, program: Program, walk: Walk, entries: readonly Entry[], [visit, top]: Taken): Task[] | null {
  const completes = (element: Element): Task[] | null => {
    const others = besidesChecked(reading, program, element);
    return others === null ? null : [...onwardAlong(reading, program, walk, entries, element, top),
      ...(reading.raises(element) ? [{ tag: TaskTag.Raise, raise: [element, top] } as const] : []), ...visiting(others, null)];
  };
  switch (visit.tag) {
    case VisitTag.Fires:
      return visiting(firedVisits(program, visit.boundary), top);
    case VisitTag.Passes:
      return [];
    case VisitTag.Released:
      return visiting([toEnter(visit.element)], top);
    case VisitTag.Completes: {
      const after = completes(visit.element);
      return after === null ? null : [...after, ...visiting(walk.ascends && reading.nextInstance(visit.element) ? [toEnter(visit.element)] : [], top)];
    }
    case VisitTag.Enters: {
      const entry: Task[] = [...visiting(entering(reading, program, visit.element), top),
        ...(calledEntry(program, visit.element).length === 0 ? [] : [{ tag: TaskTag.Entry, entry: [elementHeader(visit.element).id, top] } as const])];
      if (stopsAt(reading, walk, visit.element)) return entry;
      const after = completes(visit.element);
      return after === null ? null : [...entry, ...after];
    }
  }
  return assertNever(visit);
}

/**
 * What a Call's entry leads to: what its called instance begins, inside it, and outside every instance too where a chain
 * of Calls around it may already hold the Call (`recurs`).
 */
function entrySteps(program: Program, entries: readonly Entry[], entry: Entry): Task[] | null {
  const call = programElement(program, entry[0]);
  if (call === null) return null;
  const begun = calledEntry(program, call);
  return [...visiting(begun, entry[0]), ...visiting(recurs(entries, entry) ? begun : [], null)];
}

/** What a raise leads to: the catchers of its element's own process level, and each Call it passes, from which it goes on. */
function raiseSteps(reading: Reading, program: Program, entries: readonly Entry[], raise: Raise): Task[] | null {
  const element = programElement(program, elementHeader(raise[0]).id);
  const local = element === null ? null : localCatchers(reading, program, element);
  return element === null || local === null ? null : [...visiting(local, raise[1]), ...passed(passing(program, entries, [element, raise[1]]))];
}

/**
 * The names a visit writes, which arm every Conditional of the program in its closure and release what waits on them
 * (`releasedBy`): a boundary's catch writes, an element's run (`running`), and an entered element only when the walk
 * does not stop there.
 */
function writesIn(reading: Reading, program: Program, walk: Walk, visit: Visit): NameSet {
  switch (visit.tag) {
    case VisitTag.Fires:
      return { names: reading.fires(visit.boundary), all: false };
    case VisitTag.Passes:
    case VisitTag.Completes:
      return running(reading, program, visit.element).footprint.writes;
    case VisitTag.Enters:
      return stopsAt(reading, walk, visit.element) ? noNames : running(reading, program, visit.element).footprint.writes;
    case VisitTag.Released:
      return noNames;
  }
  return assertNever(visit);
}

/** A task's identity: a visit's, a Call's or an element's identifier, with its called instance. */
function taskKey(task: Task): string {
  switch (task.tag) {
    case TaskTag.Visit:
      return JSON.stringify([task.tag, visitKey(task.taken[0]), task.taken[1]]);
    case TaskTag.Entry:
      return JSON.stringify([task.tag, ...task.entry]);
    case TaskTag.Raise:
      return JSON.stringify([task.tag, elementHeader(task.raise[0]).id, task.raise[1]]);
  }
  return assertNever(task);
}

/**
 * Whether `found`, a search's answer for the walk from `begun`, is closed under the walk's rules: it holds `begun` outside
 * every called instance and everything a visit, an entry or a raise of it leads to (`visitSteps`, `entrySteps`,
 * `raiseSteps`), each by its identifier and its called instance, every visit is the program's own (`canonicalVisit`),
 * every release a visit's writes may make (`releasedBy`) of what may be held beside the unit or another visit enters, and
 * once a visit writes, every Conditional catch, boundary and Event Sub-Process start of the program, the last two outside
 * every called instance.
 */
export function walkChecked(reading: Reading, program: Program, walk: Walk, begun: readonly Visit[], found: Closure): boolean {
  const { taken, entries, raises } = found;
  const held = holders(program);
  const keys = new Set([...taken.map((visit): Task => ({ tag: TaskTag.Visit, taken: visit })),
    ...entries.map((entry): Task => ({ tag: TaskTag.Entry, entry })), ...raises.map((raise): Task => ({ tag: TaskTag.Raise, raise }))].map(taskKey));
  const holds = (tasks: readonly Task[] | null): boolean => tasks !== null && tasks.every((task) => keys.has(taskKey(task)));
  if (!holds(visiting(begun, null))) return false;
  const begins = new Set(taken.map(([visit]) => entered(visit)));
  const mayWait = (element: Element): boolean => (walk.mayWait?.(element) ?? true) || begins.has(elementHeader(element).id);
  let writes = false;
  for (const [visit, top] of taken) {
    const canonical = canonicalVisit(program, visit);
    if (canonical === null || !holds(visitSteps(reading, program, walk, entries, [canonical, top]))) return false;
    const written = writesIn(reading, program, walk, canonical);
    if (!holds(visiting(releasedBy(program, held, written, mayWait), null))) return false;
    writes ||= written.names.length > 0 || written.all;
  }
  return entries.every((entry) => holds(entrySteps(program, entries, entry))) &&
    raises.every((raise) => holds(raiseSteps(reading, program, entries, raise))) &&
    (!writes || holds(visiting(conditionalCatches(program), null)));
}

/** How many tasks the visits of `found` lead to (`visitSteps`): the search queues each of them, and `walkChecked` looks it up. */
export const tasksLed = (reading: Reading, program: Program, walk: Walk, found: Closure): number =>
  found.taken.reduce((count, taken) => count + (visitSteps(reading, program, walk, found.entries, taken)?.length ?? 0), 0);

/** The element an entry visit begins, `null` for any other visit. */
function entered(visit: Visit): ElementId | null {
  return visit.tag === VisitTag.Enters ? elementHeader(visit.element).id : null;
}

/**
 * The element a removal takes from a visit: one it begins, or the Activity or Scope it completes, which stood until then
 * and which a Scope's idle check may complete with nothing begun in it since; `null` for any other visit.
 */
function exposes(visit: Visit): ElementId | null {
  switch (visit.tag) {
    case VisitTag.Enters:
      return elementHeader(visit.element).id;
    case VisitTag.Completes:
      return elementEnvelope(visit.element) === null ? null : elementHeader(visit.element).id;
    case VisitTag.Fires:
    case VisitTag.Passes:
    case VisitTag.Released:
      return null;
  }
  return assertNever(visit);
}

/**
 * The closure walk from `begun`, its answer checked (`walkChecked`): a closure whose `checked` is false is one the search
 * may have cut short, which admission's order checks refuse. Its `withdraws` add the instances an Error ends that no chain
 * of the finished entries surely catches (`escaped`); its `exposed` are the elements its checked answer begins or
 * completes outside every called instance a Call of the walk started (`Kernel.Laws.Flow.Exposes`), its `uses` what the elements it ran and
 * the names it wrote act on (`usesOf`).
 */
export function checkedWalk(reading: Reading, program: Program, walk: Walk, begun: readonly Visit[]): Closure {
  const found = closureWalk(reading, program, walk, begun);
  const ended = escaped(reading, program, found.entries, found.taken.flatMap(([visit, top]): Raise[] => {
    const element = ranElement(reading, walk, visit);
    return element === null ? [] : [[element, top]];
  }));
  return {
    ...found,
    footprint: { ...found.footprint, reads: union(found.footprint.reads, endedBy(reading, program, ended)) },
    withdraws: [...ended, ...found.withdraws],
    checked: walkChecked(reading, program, walk, begun, found),
    uses: usesOf(reading, program, found.completed, found.footprint.writes),
    exposed: found.taken.flatMap(([visit, top]) => {
      const id = top === null ? exposes(visit) : null;
      return id === null ? [] : [id];
    }),
  };
}
