/**
 * How many occurrences of an element may be open, and which two resumptions meet in one, transcribed from
 * `Kernel/Admission/Flow/Occurrences.lean`. The concurrency checks (`concurrency.ts`) compare units of work by the elements
 * they start at, while a closure runs occurrences. This module answers, over the elements alone, what those checks may
 * assume of the occurrences: whether an element, its level or a holder may be open twice at once (`runsTwice`,
 * `levelOnce`, `openTwice`), which Scopes and Calls enclose two units (`sharedBy`), whether a subscription can be open while
 * another element runs (`closedAt`, `pendingApart`), and which of two resumptions ends the other (`prevents`, `preempts`,
 * `contested`).
 */
import {
  assertNever,
  elementActivity,
  elementBeginsImplicitly,
  elementEnvelope,
  elementGateway,
  elementHeader,
  elementIsCompensationActivity,
  elementOutgoing,
  elementScope,
  elementStart,
  programBoundary,
  programCalledProcessFor,
  programCaller,
  programChildren,
  programElement,
  programInCalledProcess,
  programProcessOf,
  programSiblings,
  programTarget,
  scopeKindStart,
  type Element,
  type ElementId,
  type FlowId,
  type Program,
  workCall,
} from "../../il/types.js";
import {
  VisitTag,
  anchors,
  ancestors,
  callers,
  callersOf,
  chainOf,
  handler,
  holdsId,
  holdsInput,
  interruption,
  originsOf,
  outwardFrom,
  removal,
  subjectsOf,
  sameProcess,
  standsIn,
  surelyRemoves,
  type Reading,
  type Visit,
  type Withdrawal,
} from "./closure.js";
import { reaches, routing } from "../flow.js";
import { besideIn, entryBlock, kept, sourceBlock } from "./level.js";

/** The element a resumption's subscription hangs on: a catch, a boundary's host, an Event Sub-Process. */
export function anchorOf(program: Program, visit: Visit): Element | null {
  switch (visit.tag) {
    case VisitTag.Completes:
    case VisitTag.Enters:
    case VisitTag.Released:
      return visit.element;
    case VisitTag.Fires:
      return programBoundary(program, visit.boundary.id)?.[0] ?? null;
    case VisitTag.Passes:
      return null;
  }
  return assertNever(visit);
}

/**
 * The elements enclosing `element` across Call boundaries: its Scopes and, from its process level, every Call of that
 * process with what encloses it, read from closed sets: `element` and the Calls around it outward (`originsOf`), and each
 * one's Scopes (`chainOf`); `null` where a set is not closed.
 */
export function enclosingAcross(program: Program, element: Element): ElementId[] | null {
  const origins = originsOf(program, element);
  if (origins === null) return null;
  const chains = origins.map((origin) => chainOf(program, origin));
  if (chains.some((chain) => chain === null)) return null;
  return origins.flatMap((origin, index) => [...(chains[index] ?? []).map((scope) => elementHeader(scope).id),
    ...callersOf(program, origin).map((call) => elementHeader(call).id)]);
}

/**
 * Whether every run of `element` stands inside the Scope or Call `id`, whichever Call or throw it came by: no way outward
 * (`standsIn`) misses `id`. A process that one Call inside a Scope and one beside it call may run without that Scope, and a
 * handler that a throw outside its Sub-Process begins runs without that Sub-Process.
 */
function alwaysAround(reading: Reading, program: Program, id: ElementId, element: Element): boolean {
  const next = (member: Element): readonly Element[] | null => elementHeader(member).id === id ? [] : standsIn(reading, program, member);
  const found = outwardFrom(program, (member) => next(member) ?? [], program.elements.length, [element]);
  return elementHeader(element).id !== id && found.every((member) => next(member)?.every((around) => holdsId(found, around)) ?? false);
}

/**
 * The Scopes and Calls that complete only after a unit that starts at `element`, in the occurrence the unit runs in: those
 * reached outward by some Call of each process, up to the first compensation handler, itself among them, and beyond it those
 * always around `element` (`alwaysAround`).
 */
function holdsUnit(reading: Reading, program: Program, element: Element): ElementId[] {
  const next = (member: Element): readonly Element[] => handler(reading, member) ? [] : standsIn(reading, program, member) ?? [];
  const below = new Set(outwardFrom(program, next, program.elements.length, [element]).flatMap(next).map((around) => elementHeader(around).id));
  return (enclosingAcross(program, element) ?? []).filter((id) => below.has(id) || alwaysAround(reading, program, id, element));
}

/**
 * The Scopes and Calls that hold both `left` and `right` (`holdsUnit`), which complete only after both. None where an
 * element is unknown or a set is not closed, so that a walk ascends further rather than miss a completion.
 */
export function sharedBy(reading: Reading, program: Program, left: Element | null, right: Element | null): ElementId[] {
  const holding = (element: Element | null): ElementId[] => element === null ? [] : holdsUnit(reading, program, element);
  const other = holding(right);
  return holding(left).filter((id) => other.includes(id));
}

/**
 * Whether a level, the children of a Scope or the elements of a process level, may hold two tokens at once: two starts
 * or implicitly begun children, a split (a concurrent Gateway or any other element or boundary with several outgoing
 * flows), a boundary that does not interrupt, an Event Sub-Process that does not interrupt, or a compensation handler,
 * which a throw may begin beside others. With `alongFlows` only tokens that move along the level's Sequence Flows count,
 * so a handler, which has none (`compensation.handlerFlow`), and a boundary without an outgoing flow, such as a
 * Compensation boundary, add none.
 */
function concurrentLevel(reading: Reading, { alongFlows }: Readonly<{ alongFlows: boolean }>, level: readonly Element[]): boolean {
  const starts = level.filter((element) => elementStart(element) !== null).length;
  return starts >= 2 || (starts === 0 && level.filter(elementBeginsImplicitly).length >= 2) || level.some((element) => {
    const gateway = elementGateway(element);
    const scope = elementScope(element);
    return (!alongFlows && elementIsCompensationActivity(element)) ||
      (gateway !== null && routing(gateway[1]).concurrent && gateway[1].outgoing.length >= 2) ||
      (gateway === null && elementOutgoing(element).length >= 2) ||
      (elementEnvelope(element)?.boundaries ?? []).some((attached) =>
        (!attached.interrupting && !(alongFlows && attached.outgoing.length === 0)) || attached.outgoing.length >= 2) ||
      (scope !== null && scopeKindStart(scope[1].kind) !== null && !reading.interrupts(element) && !(alongFlows && handler(reading, element)));
  });
}

/**
 * Whether at most one token moves through `element`'s level at a time and the level is entered at most once at a time:
 * that level and every level around it hold no concurrency (`concurrentLevel`), no Scope around it loops, and its process
 * is the root process, which no Call calls.
 */
export function solitary(reading: Reading, program: Program, element: Element): boolean {
  const enclosing = ancestors(program, elementHeader(element).parent);
  const top = enclosing.at(-1) ?? element;
  return !programInCalledProcess(program, elementHeader(top).id) && !concurrentLevel(reading, { alongFlows: false }, programSiblings(program, elementHeader(top))) &&
    enclosing.every((scope) => (elementEnvelope(scope)?.multiInstance ?? null) === null &&
      !concurrentLevel(reading, { alongFlows: false }, programChildren(program, elementHeader(scope).id)));
}

/** Whether `element`'s level is open at most once at a time: its Scope, or the Call of its called process, never runs twice (`runsTwice`). */
function levelOnce(reading: Reading, program: Program, element: Element): boolean {
  const fuel = program.elements.length + 1;
  const header = elementHeader(element);
  if (header.parent !== null) {
    const parent = programElement(program, header.parent);
    return parent !== null && !runsTwice(reading, program, fuel, parent);
  }
  const process = programProcessOf(program, header);
  if (process === null) return true;
  const calls = callers(program, process);
  return calls.length < 2 && calls.every((call) => !runsTwice(reading, program, fuel, call));
}

/**
 * Of which elements an occurrence may be held when a split from `source` fires. In the innermost level enclosing both,
 * what is or holds the element and what is or holds the split's origin are then open together: not when one occurrence
 * of that level is open at a time (`levelOnce`) and no two of its tokens rest on the two at once (`besideIn`). What the
 * origin itself encloses may be, an instance of a loop beside the one the split runs in, and an element of another
 * process. So may anything where a compensation handler is or holds either side: it runs beside its throw, not in the level
 * that declares it (`standsIn`), and a level inside it may be open twice.
 */
export function heldBeside(reading: Reading, program: Program, source: ElementId): (element: Element) => boolean {
  const origin = programElement(program, source) ?? programBoundary(program, source)?.[0] ?? null;
  if (origin === null) return () => true;
  const around = (element: Element): Element[] => [element, ...ancestors(program, elementHeader(element).parent)].reverse();
  const id = (element: Element | undefined): ElementId | null => element === undefined ? null : elementHeader(element).id;
  const outer = around(origin);
  if (outer.some((scope) => handler(reading, scope))) return () => true;
  const levels = new Map<ElementId, (other: Element) => boolean>();
  return (element) => {
    const inner = around(element);
    if (inner.some((scope) => handler(reading, scope))) return true;
    let depth = 0;
    while (depth + 1 < inner.length && depth + 1 < outer.length && id(inner[depth]) === id(outer[depth])) depth += 1;
    const [held, fired] = [inner[depth]!, outer[depth]!];
    const level = programSiblings(program, elementHeader(fired));
    if (!level.some((other) => id(other) === id(held)) ||
      (id(held) === id(fired) && (depth + 1 < inner.length || ((elementEnvelope(held)?.multiInstance ?? null) !== null && holdsInput(held)))) ||
      !levelOnce(reading, program, fired)) return true;
    const key = elementHeader(fired).id;
    const beside = levels.get(key) ?? besideIn(program, level, fired);
    levels.set(key, beside);
    return beside(held);
  };
}

/** Whether a token leaving `source`, or one of its boundary Events, may reach `target`. */
export const leadsTo = (program: Program, source: Element, target: ElementId): boolean =>
  reaches(program, [elementHeader(source).id, ...(elementEnvelope(source)?.boundaries ?? []).map((attached) => attached.id)], target);

/**
 * Whether `element`'s level is entered once per process instance and moves one token at a time along its flows, so its
 * occurrences complete one after another along that token's path: that level and every level around it move no two
 * tokens at once along their flows (`concurrentLevel`), no Scope around it loops, is a compensation handler, begun once
 * per record, or may be entered again (`reaches` from it or its boundary Events back to it), and its process is the root
 * process, which no Call calls.
 */
export function runsOnce(reading: Reading, program: Program, element: Element): boolean {
  const enclosing = ancestors(program, elementHeader(element).parent);
  const top = enclosing.at(-1) ?? element;
  return !programInCalledProcess(program, elementHeader(top).id) && !concurrentLevel(reading, { alongFlows: true }, programSiblings(program, elementHeader(top))) &&
    enclosing.every((scope) => (elementEnvelope(scope)?.multiInstance ?? null) === null && !handler(reading, scope) &&
      !leadsTo(program, scope, elementHeader(scope).id) &&
      !concurrentLevel(reading, { alongFlows: true }, programChildren(program, elementHeader(scope).id)));
}

/**
 * Whether no occurrence of `earlier` completes after one of `later`: their level moves one token, once (`runsOnce`), and
 * no way out of `later` returns to `earlier` (`reaches`). The walk after `later` visits every subscription a throw or a
 * write may resume, so it would find `earlier` resumed there, though the token has left it.
 */
export function passedBy(reading: Reading, program: Program, earlier: Element, later: Element): boolean {
  return elementHeader(earlier).parent === elementHeader(later).parent && runsOnce(reading, program, earlier) &&
    !reaches(program, [elementHeader(later).id], elementHeader(earlier).id);
}

/**
 * The elements whose occurrences tell apart two open occurrences of the subscription a resumption fires, which one throw
 * or write may resume together: the Scope its anchor lies in, or at a called process's level its Calls; none for a
 * solitary anchor (`solitary`), whose level is entered once at a time, and none at the root process's level, whose
 * subscriptions are open once.
 */
export function holders(reading: Reading, program: Program, visit: Visit): ElementId[] {
  const anchor = anchorOf(program, visit);
  if (anchor === null || solitary(reading, program, anchor)) return [];
  const header = elementHeader(anchor);
  if (header.parent !== null) return [header.parent];
  const process = programProcessOf(program, header);
  return process === null ? [] : callers(program, process).map((call) => elementHeader(call).id);
}

/**
 * Whether the subscription `visit` resumes cannot be open while `thrower` runs: its catch, or its boundary's host, lies
 * in a solitary level (`solitary`) whose one token is at the thrower or at another element holding it. An Event
 * Sub-Process start stays open while its scope occurrence lives, so it is never excluded.
 */
export function closedAt(reading: Reading, program: Program, thrower: Element, visit: Visit): boolean {
  const held = visit.tag === VisitTag.Enters ? null : anchorOf(program, visit);
  if (held === null || !solitary(reading, program, held)) return false;
  const heldHeader = elementHeader(held);
  const sameLevel = (holder: Element): boolean =>
    elementHeader(holder).parent === heldHeader.parent && sameProcess(program, holder, held);
  return [thrower, ...ancestors(program, elementHeader(thrower).parent)].some((holder) =>
    sameLevel(holder) && elementHeader(holder).id !== heldHeader.id);
}

/**
 * What a resumption's first visit removes, as a queued signal that runs before any token moves: an interrupting
 * boundary's host or an interrupting Event Sub-Process's Scope. What its path removes later is not this.
 */
export function firstWithdrawals(reading: Reading, program: Program, visit: Visit): Withdrawal[] {
  switch (visit.tag) {
    case VisitTag.Fires:
      return interruption(program, visit.boundary);
    case VisitTag.Enters:
      return removal(reading, visit.element);
    case VisitTag.Completes:
    case VisitTag.Passes:
    case VisitTag.Released:
      return [];
  }
  return assertNever(visit);
}

/**
 * Whether what `withdrawal` removes stands once: the host of an interrupting boundary but for its loop's instances, which
 * go with it (`beginsTwice`), the Scope it empties (`runsTwice`), or the process level of its source (`levelOnce`).
 */
function regionOnce(reading: Reading, program: Program, withdrawal: Withdrawal, holder: Element): boolean {
  if (withdrawal.root === null) return levelOnce(reading, program, holder);
  return withdrawal.inclusive ? !beginsTwice(reading, program, holder) : !runsTwice(reading, program, program.elements.length + 1, holder);
}

/**
 * Whether `withdrawal` removes every open occurrence of `element`, so that its removal excuses a conflict with whichever
 * occurrence the other unit runs in: it surely removes the element (`surelyRemoves`), which always runs in the region's root
 * (`alwaysAround`) and itself stands once (`runsTwice`), or lies in the process of a region that does (`regionOnce`). A
 * removal in one of two open copies of a Scope leaves the other copy's work, the other instance of a process that two Calls
 * call, and a compensation handler of the Scope that a throw outside it began.
 */
function removesEvery(reading: Reading, program: Program, withdrawal: Withdrawal, element: Element): boolean {
  const { id } = elementHeader(element);
  const { root } = withdrawal;
  if (!surelyRemoves(program, withdrawal, id) || !(root === null || root === id || alwaysAround(reading, program, root, element))) return false;
  if (!runsTwice(reading, program, program.elements.length + 1, element)) return true;
  const holder = programElement(program, withdrawal.root ?? withdrawal.source);
  return holder !== null && sameProcess(program, holder, element) && regionOnce(reading, program, withdrawal, holder);
}

/**
 * Whether a resumption's first visit removes `element` together with the level its token goes on in, so the
 * continuation never moves beside the resumption: the removal reaches `element` and is not an interruption of `element`
 * itself, whose outflow lies outside it. What the completion queues by signal runs beside that removal, a signal too, so
 * it is never excluded (`queuedBeside`).
 */
export function preempts(reading: Reading, program: Program, visit: Visit, element: Element): boolean {
  return firstWithdrawals(reading, program, visit).some((withdrawal) =>
    withdrawal.root !== elementHeader(element).id && removesEvery(reading, program, withdrawal, element));
}

/** The answers of `arrivesTwice`, those with `joined` apart. */
const twiceArrived = new WeakMap<Program, Map<Element, boolean>>();
const twiceArrivedJoined = new WeakMap<Program, Map<Element, boolean>>();

/**
 * Whether two tokens may arrive at `element` within one occurrence of its level, each beginning an occurrence while the
 * other may still be open: two flows of one split lead to it, a boundary that does not interrupt, and so may fire beside
 * its host and again, leads to it, a boundary leads to it along two flows, or two of the level's starts or implicitly
 * begun children do (`reaches`, through Activities and boundary flows). One token reaches an element again only after
 * the occurrence it left completed, so a loop without a split adds none. With `joined`, neither does a split or an entry
 * whose block a Parallel join closes (`sourceBlock`, `entryBlock`): each region holds one token and the join emits one.
 */
export function arrivesTwice(program: Program, element: Element, joined = false): boolean {
  return kept(joined ? twiceArrivedJoined : twiceArrived, program, element, () => searchedArrivals(program, element, joined));
}

function searchedArrivals(program: Program, element: Element, joined: boolean): boolean {
  const id = elementHeader(element).id;
  const arrives = (source: Element): boolean => elementHeader(source).id === id ||
    leadsTo(program, source, id);
  const leads = (flow: FlowId): boolean => {
    const target = programTarget(program, flow);
    const reached = target === null ? null : programElement(program, target);
    return reached !== null && arrives(reached);
  };
  const level = programSiblings(program, elementHeader(element));
  const begun = level.some((other) => elementStart(other) !== null)
    ? level.filter((other) => elementStart(other) !== null)
    : level.filter(elementBeginsImplicitly);
  const { parent } = elementHeader(element);
  const scope = parent === null ? null : programElement(program, parent);
  const parts = (source: ElementId, flows: readonly FlowId[]): boolean =>
    flows.filter(leads).length >= 2 && !(joined && sourceBlock(program, source) !== null);
  return (begun.filter(arrives).length >= 2 && !(joined && scope !== null && entryBlock(program, scope) !== null)) || level.some((other) => {
    const gateway = elementGateway(other);
    return ((gateway === null || routing(gateway[1]).concurrent) && parts(elementHeader(other).id, elementOutgoing(other))) ||
      (elementEnvelope(other)?.boundaries ?? []).some((attached) =>
        (!attached.interrupting && attached.outgoing.some(leads)) || parts(attached.id, attached.outgoing));
  });
}

/**
 * Whether two occurrences of `element` may be open at once: a parallel loop's instances, a compensation handler, begun
 * once per record, an Event Sub-Process that does not interrupt, which may start again, two tokens arriving in one
 * occurrence of its level (`arrivesTwice`), or that level open twice: its Scope's, or a called process's that two Calls,
 * or one Call that runs twice, call. Running out of fuel, which only a Call cycle does, answers yes.
 */
export function runsTwice(reading: Reading, program: Program, fuel: number, element: Element): boolean {
  if (fuel === 0) return true;
  const scope = elementScope(element);
  if (((elementEnvelope(element)?.multiInstance ?? null) !== null && !reading.nextInstance(element)) || handler(reading, element) ||
    (scope !== null && scopeKindStart(scope[1].kind) !== null && !reading.interrupts(element)) || arrivesTwice(program, element)) {
    return true;
  }
  const header = elementHeader(element);
  if (header.parent !== null) {
    const parent = programElement(program, header.parent);
    return parent !== null && runsTwice(reading, program, fuel - 1, parent);
  }
  const process = programProcessOf(program, header);
  if (process === null) return false;
  const calls = callers(program, process);
  return calls.length >= 2 || calls.some((call) => runsTwice(reading, program, fuel - 1, call));
}

/**
 * Whether two open occurrences of a subscription inside `holder`, a Scope or a Call, may lie in distinct occurrences of
 * it, each completing beside the other: the holder may run twice (`runsTwice`), or a process it calls has two Calls.
 */
function heldTwice(reading: Reading, program: Program, holder: Element): boolean {
  if (runsTwice(reading, program, program.elements.length + 1, holder)) return true;
  const activity = elementActivity(holder);
  const work = activity === null ? null : workCall(activity[1].work);
  return work !== null && programCalledProcessFor(program, program.options.calledElementResolution,
    programCaller(program, elementHeader(holder)), work).some((process) => callers(program, process).length >= 2);
}

/**
 * The Scopes and Calls that surely hold the units at `left` and `right` in one occurrence, and so complete only after
 * both: those holding both (`sharedBy`) whichever Call or throw they came by (`alwaysAround`) that are not open twice at
 * once (`openTwice`).
 */
export function jointly(reading: Reading, program: Program, left: Element | null, right: Element | null): ElementId[] {
  const apart = openTwice(reading, program);
  const always = (id: ElementId, unit: Element | null): boolean => unit !== null && alwaysAround(reading, program, id, unit);
  return sharedBy(reading, program, left, right).filter((id) => always(id, left) && always(id, right) && !apart(id));
}

/**
 * Of the holders `shared` of what `element` begins, `element` itself among them, those that hold it in one occurrence whatever
 * else is open: around it whichever Call or throw it came by (`alwaysAround`) and not open twice at once (`openTwice`).
 */
export function lasting(reading: Reading, program: Program, element: Element | null, shared: readonly ElementId[]): ElementId[] {
  const apart = openTwice(reading, program);
  return shared.filter((id) => !apart(id) && element !== null &&
    (elementHeader(element).id === id || alwaysAround(reading, program, id, element)));
}

/** Whether the Scope or Call `id` may be open twice at once (`heldTwice`). */
export const openTwice = (reading: Reading, program: Program) => (id: ElementId): boolean => {
  const holder = programElement(program, id);
  return holder !== null && heldTwice(reading, program, holder);
};

/**
 * Whether `first`, an interrupting Event Sub-Process's entry, withdraws the boundary `second` fires, so the boundary
 * never fires after it (`state/removal.ts` `withdrawHost`, CIB-INT-0044): the boundary's host is the Sub-Process the
 * Event Sub-Process lies directly in, and no Multi-Instance body, whose boundaries hang on the body rather than on the
 * instance interrupted. A called process's Event Sub-Process lies at a process level, so its Call's boundaries never
 * match.
 */
export function withdrawsHostBoundary(reading: Reading, program: Program, first: Visit, second: Visit): boolean {
  if (first.tag !== VisitTag.Enters || second.tag !== VisitTag.Fires || !reading.interrupts(first.element)) return false;
  const host = programBoundary(program, second.boundary.id)?.[0] ?? null;
  return host !== null && elementHeader(first.element).parent === elementHeader(host).id &&
    (elementEnvelope(host)?.multiInstance ?? null) === null;
}

/**
 * Whether `second` fires nothing after `first`, in whichever occurrence each runs: the first visit of `first` removes its
 * every anchor (`removesEvery`), or withdraws its boundary (`withdrawsHostBoundary`) from a host that stands once.
 */
function prevents(reading: Reading, program: Program, first: Visit, second: Visit): boolean {
  const anchor = anchorOf(program, second);
  if (anchor === null) return false;
  return firstWithdrawals(reading, program, first).some((withdrawal) => removesEvery(reading, program, withdrawal, anchor)) ||
    (withdrawsHostBoundary(reading, program, first, second) && !runsTwice(reading, program, program.elements.length + 1, anchor));
}

/**
 * Whether the paths of two Conditional resumptions never both go on, whichever the input ranks first
 * (`feature/subscriptions/conditions.ts` `resolveContests`, CIB-LIM-0053): `first` prevents `second`, and where `second`
 * came before it, either `second` prevented `first` or `first` removes the level `second`'s path goes on in
 * (`preempts`). A firing that leaves its host standing starts a path outside it, which goes on beside the one that then
 * removes the host, so those two are a pair like any other.
 */
function excludes(reading: Reading, program: Program, first: Visit, second: Visit): boolean {
  if (!prevents(reading, program, first, second)) return false;
  const anchor = anchorOf(program, second);
  return prevents(reading, program, second, first) || (anchor !== null && preempts(reading, program, first, anchor));
}

/**
 * Whether two Conditional resumptions are one contest, of which one path alone goes on: one excludes the other
 * (`excludes`), or both are arms of one Event-Based Gateway that stands once (`runsTwice`), since each of two waiting
 * occurrences takes an arm of its own.
 */
export function contested(reading: Reading, program: Program, left: Visit, right: Visit): boolean {
  const rightAnchors = anchors(program, right);
  return excludes(reading, program, left, right) || excludes(reading, program, right, left) ||
    anchors(program, left).some((id) => {
    const gateway = rightAnchors.includes(id) ? programElement(program, id) : null;
    const payload = gateway === null ? null : elementGateway(gateway);
    return gateway !== null && payload !== null && routing(payload[1]).waits &&
      !runsTwice(reading, program, program.elements.length + 1, gateway);
  });
}

/**
 * Whether two occurrences of `element` may be open at once apart from one loop's instances: it `runsTwice` by more than
 * its own parallel loop.
 */
function beginsTwice(reading: Reading, program: Program, element: Element): boolean {
  const scope = elementScope(element);
  return handler(reading, element) || (scope !== null && scopeKindStart(scope[1].kind) !== null && !reading.interrupts(element)) ||
    arrivesTwice(program, element) || !levelOnce(reading, program, element);
}

/**
 * Whether at most one occurrence of `element` may be held at a time and, while it is, nothing in it or on it is open: it
 * does not begin twice (`beginsTwice`), and it holds no looping instance apart from its body, whose own boundaries are
 * armed while an instance is held. Without such an instance a loop holds as its body alone, before any instance begins. A
 * held occurrence has entered no interior and armed no boundary, which its release does.
 */
function holdsAlone(reading: Reading, program: Program, element: Element): boolean {
  return !beginsTwice(reading, program, element) &&
    !(elementEnvelope(element)?.multiInstance != null && holdsInput(element));
}

/** Whether `element` is `anchor` or a Scope around it that it always runs in (`alwaysAround`). */
function atOrAround(reading: Reading, program: Program, element: Element, anchor: Element): boolean {
  const { id } = elementHeader(element);
  return elementHeader(anchor).id === id || (alwaysAround(reading, program, id, anchor) &&
    ancestors(program, elementHeader(anchor).parent).some((scope) => elementHeader(scope).id === id));
}

/**
 * Whether no release of `element` can happen while `writer` runs inside it: its level is entered once at a time
 * (`solitary`) and it holds no looping instance apart from its body, so its one occurrence that could hold runs the
 * writer instead.
 */
export function holdsWriter(reading: Reading, program: Program, writer: Element, element: Element): boolean {
  const id = elementHeader(element).id;
  return solitary(reading, program, element) && !(elementEnvelope(element)?.multiInstance != null && holdsInput(element)) &&
    ancestors(program, elementHeader(writer).parent).some((scope) => elementHeader(scope).id === id);
}

/**
 * Whether the wakes `left` and `right` can never be pending together, so that no write wakes both, whatever names it
 * writes: either's anchor, the element holding its level's token while it is pending, closes the other (`closedAt`), an
 * Event Sub-Process start holding no token; or one is the release of a held element that `holdsAlone` and the other
 * hangs at or inside that element (`atOrAround`), whose boundaries and interior open only at the release (BPMN 2.0.2
 * §10.4.2, §13.2.2). Symmetric by construction.
 */
export function pendingApart(reading: Reading, program: Program, left: Visit, right: Visit): boolean {
  const closes = (visit: Visit, other: Visit): boolean => {
    const anchor = visit.tag === VisitTag.Enters ? null : anchorOf(program, visit);
    return anchor !== null && closedAt(reading, program, anchor, other);
  };
  const around = (visit: Visit, other: Visit): boolean => {
    if (visit.tag !== VisitTag.Released || !holdsAlone(reading, program, visit.element)) return false;
    const anchor = anchorOf(program, other);
    return anchor !== null && atOrAround(reading, program, visit.element, anchor);
  };
  return closes(left, right) || closes(right, left) || around(left, right) || around(right, left);
}

/**
 * The anchor of the subscription `visit` resumes and the Scopes around it that it always runs in (`alwaysAround`), innermost
 * first: where a block's region may hold it (`crossJoin`).
 */
export function placeOf(reading: Reading, program: Program, visit: Visit): ElementId[] {
  const anchor = anchorOf(program, visit);
  if (anchor === null) return [];
  return [elementHeader(anchor).id, ...ancestors(program, elementHeader(anchor).parent).map((scope) => elementHeader(scope).id)
    .filter((id) => alwaysAround(reading, program, id, anchor))];
}

/** The elements whose records the compensation handler `element` runs for (`subjectsOf`). */
export const handledSubjects = (program: Program, element: Element): Element[] =>
  [...new Set(subjectsOf(program, element))].flatMap((id) => programElement(program, id) ?? []);

/**
 * Whether `subject` leaves at most one compensation record: no two of its occurrences are open at once (`runsTwice`),
 * neither it nor a Scope around it loops or is reached again, and its process is the root process.
 */
const recordsOnce = (reading: Reading, program: Program, subject: Element): boolean => {
  const around = [subject, ...ancestors(program, elementHeader(subject).parent)];
  return !runsTwice(reading, program, program.elements.length + 1, subject) &&
    !programInCalledProcess(program, elementHeader(around.at(-1)!).id) &&
    around.every((scope) => elementEnvelope(scope)?.multiInstance == null && !leadsTo(program, scope, elementHeader(scope).id));
};

/** Whether `element` is a compensation handler whose one subject leaves at most one record (`recordsOnce`), so it begins once. */
export const handlesOnce = (reading: Reading, program: Program, element: Element): boolean => {
  const subjects = handler(reading, element) ? handledSubjects(program, element) : [];
  return subjects.length === 1 && recordsOnce(reading, program, subjects[0]!);
};

/**
 * Whether two held occurrences of `element` may stand in one occurrence of its level though no two tokens reach it: a
 * compensation handler, begun once per record, unless it `handlesOnce`, or an Event Sub-Process that does not interrupt,
 * begun at each firing of its start. A Timer that fires once leaves one, which this does not tell apart: a conservative
 * restriction, since no invariant says how often a start fired.
 */
export function heldAgain(reading: Reading, program: Program, element: Element): boolean {
  if (handler(reading, element)) return !handlesOnce(reading, program, element);
  const scope = elementScope(element);
  return scope !== null && scopeKindStart(scope[1].kind) !== null && !reading.interrupts(element);
}
