/**
 * Order invariance of concurrent branches and instances, transcribed from `Kernel/Admission/Flow/Concurrency.lean`.
 * Under `BranchSchedule.orderInvariant` a closure takes its queued tokens first in, first out, and BPMN 2.0.2 lets the
 * branches of a split and the instances of a parallel Multi-Instance Activity interleave in any order (Table 13.1,
 * §13.3.1, §13.3.7). These checks compare the closures `admission/flow/closure.ts` `closureWalk` finds for them and refuse a
 * model whose committed result would depend on that order: `flow.concurrentWrite` and `flow.concurrentInterference`
 * for a split's branches and for the units one element's run fans out to (`fanOutConflict`), and the `races`
 * `admission/multi-instance.ts` `concurrentInstances` reads for instances. A unit's write against another's opening or
 * ending of a Conditional subscription is a race too, since nothing orders the two (CIB-OP-0016).
 */
import {
  BranchSchedule,
  assertNever,
  definitionRefEquals,
  elementActivity,
  elementBeginsImplicitly,
  elementEnvelope,
  elementEvent,
  elementGateway,
  elementHeader,
  elementIsCompensationActivity,
  elementOutgoing,
  elementScope,
  elementStart,
  eventPayloadThrow,
  firstOf,
  programBoundary,
  programCalledProcessFor,
  programCallerDeployment,
  programChildren,
  programElement,
  programInCalledProcess,
  programProcessChildren,
  programProcessOf,
  programSiblings,
  programTarget,
  scopeKindStart,
  throwView,
  type CalledProcess,
  type Element,
  type ElementId,
  type Flow,
  type FlowId,
  type Header,
  type Program,
  workCall,
} from "../../il/types.js";
import { QueuingMechanism, QueuingSite, joined, queuedAt, queuingMechanisms, races, type NameSet } from "../../il/footprint.js";
import { flowReaches, onward, programEnteredChildren } from "../../il/paths.js";
import {
  VisitTag,
  anchors,
  ancestors,
  beyond,
  calledEntry,
  calledLevel,
  calledStarts,
  callers,
  callersOf,
  catching,
  chainOf,
  conditional,
  conditionalCatches,
  contribution,
  handler,
  handlersOf,
  holdsInput,
  interruption,
  mayHold,
  mayRemove,
  onwardVisits,
  originsOf,
  queuedBeside,
  reaches,
  releasable,
  removal,
  runsThrough,
  signalled,
  startingSubProcesses,
  subjectsOf,
  surelyRemoves,
  toEnter,
  toRelease,
  visitKey,
  writeWakes,
  type Closure,
  type Reading,
  type Visit,
  type Walk,
  type Withdrawal,
} from "./closure.js";
import { awaitsStimulus, flowTargets, leaving, routing } from "../flow.js";
import { catchersChecked, checkedWalk } from "./check.js";

// Blocks a Parallel join closes (#163). A unit's walk passes every join (#162), except where a Parallel join closes the
// block its origin begins: there the origin's branches, and two resumptions anchored in two of its regions, stop at the
// join (KD4, cold interpretation review of 2026-12-08). `sourceBlock` and `entryBlock` recognize such a block: each
// region is an untrusted search (`spread`), and the answer stands only once checks of the review's clauses accept it,
// which `Kernel.Laws.Admission.Flow.Concurrency` proves sound. A search cut short by its fuel, a failed check, an
// Inclusive join and a branch flowing straight into the join all answer no block, so the walk passes the join as before:
// a forward-compatible restriction, never the meaning of the join.

/** A block's join and its regions, one per element its origin begins. */
type Block = readonly [ElementId, readonly (readonly ElementId[])[]];

const targetsOf = (program: Program, flows: readonly FlowId[]): ElementId[] => flows.flatMap((flow) => {
  const target = programTarget(program, flow);
  return target === null ? [] : [target];
});

/**
 * The flows a token at `id`, an element or a boundary Event, may leave on next: an element's onward flows and its
 * boundary Events' flows, a boundary Event's own (`Kernel.Laws.Flow.StepsAround`).
 */
function around(program: Program, id: ElementId): readonly FlowId[] {
  const element = programElement(program, id);
  if (element === null) return programBoundary(program, id)?.[1].outgoing ?? [];
  return [...onward(program, element), ...(elementEnvelope(element)?.boundaries ?? []).flatMap((entry) => entry.outgoing)];
}

/**
 * The elements a token at one of `starts` may reach one step around at a time without entering `stops`, `starts`
 * outside `stops` included: a search whose fuel bounds its rounds, answered only as far as `closedIn` accepts it.
 */
function spread(program: Program, stops: readonly ElementId[], starts: readonly ElementId[]): ElementId[] {
  let found: ElementId[] = [];
  let next: readonly ElementId[] = starts;
  for (let fuel = program.elements.length + 1; fuel > 0; fuel -= 1) {
    const fresh = [...new Set(next.filter((id) => !stops.includes(id) && !found.includes(id)))];
    if (fresh.length === 0) return found;
    found = [...found, ...fresh];
    next = targetsOf(program, fresh.flatMap((id) => around(program, id)));
  }
  return found;
}

/** Whether every step around from a member of `set` targets a member or one of `stops`. */
function closedIn(program: Program, stops: readonly ElementId[], set: readonly ElementId[]): boolean {
  return set.every((id) => around(program, id).every((flow) => {
    const target = programTarget(program, flow);
    return target === null || stops.includes(target) || set.includes(target);
  }));
}

/** The flows a token leaving `id`, an element or a boundary Event, goes on along (`Kernel.Laws.Flow.StepsOn`). */
function leavingOn(program: Program, id: ElementId): readonly FlowId[] {
  const element = programElement(program, id);
  return element === null ? programBoundary(program, id)?.[1].outgoing ?? [] : onward(program, element);
}

/** Whether a token at one of `starts` may reach `target`: `false` only where a closed set holding every start lacks it. */
function mayReach(program: Program, starts: readonly ElementId[], target: ElementId): boolean {
  const found = spread(program, [], starts);
  return !(closedIn(program, [], found) && starts.every((id) => found.includes(id))) || found.includes(target);
}

/**
 * Whether a token leaving `source`, or one of its boundary Events, may reach the element `target`, or `source` is it
 * (`Kernel.Laws.Flow.Arrives`).
 */
function mayArrive(program: Program, source: Element, target: ElementId): boolean {
  const id = elementHeader(source).id;
  const leaving = [id, ...(elementEnvelope(source)?.boundaries ?? []).map((boundary) => boundary.id)];
  return id === target || mayReach(program, targetsOf(program, leaving.flatMap((from) => leavingOn(program, from))), target);
}

/**
 * Whether two tokens may arrive at `element` within one occurrence of its level (`Kernel.Laws.Flow.ArrivesTwice`), read
 * from closed sets (`mayArrive`), so a search cut short answers yes.
 */
function arrivesTwiceChecked(program: Program, element: Element): boolean {
  const id = elementHeader(element).id;
  const level = programSiblings(program, elementHeader(element));
  const started = level.some((child) => elementStart(child) !== null);
  const begun = (child: Element): boolean => elementStart(child) !== null || (!started && elementBeginsImplicitly(child));
  const leads = (flow: FlowId): boolean => {
    const next = programTarget(program, flow);
    if (next === null) return false;
    const found = programElement(program, next);
    return found === null || mayArrive(program, found, id);
  };
  return level.filter((child) => begun(child) && mayArrive(program, child, id)).length >= 2 || level.some((other) => {
    const gateway = elementGateway(other);
    return ((gateway === null || routing(gateway[1]).concurrent) && elementOutgoing(other).filter(leads).length >= 2) ||
      (elementEnvelope(other)?.boundaries ?? []).some((boundary) =>
        (!boundary.interrupting && boundary.outgoing.some(leads)) || boundary.outgoing.filter(leads).length >= 2);
  });
}

/**
 * Whether `element` may send two tokens on at once: a Parallel or Inclusive Gateway, another element with two or more
 * onward flows, a boundary with two or more flows, or one that does not interrupt and has an outflow.
 */
function emitsTwo(program: Program, element: Element): boolean {
  const gateway = elementGateway(element);
  return (gateway !== null && routing(gateway[1]).concurrent && gateway[1].outgoing.length >= 2) ||
    (gateway === null && onward(program, element).length >= 2) ||
    (elementEnvelope(element)?.boundaries ?? []).some((boundary) =>
      (!boundary.interrupting && boundary.outgoing.length > 0) || boundary.outgoing.length >= 2);
}

/**
 * Whether `element` begins with its level rather than by a token: a start Event, or without one an element that begins
 * implicitly (`Kernel.Laws.Flow.EnteredChildren`).
 */
function begunOnEntry(program: Program, element: Element): boolean {
  return elementStart(element) !== null ||
    (!programSiblings(program, elementHeader(element)).some((other) => elementStart(other) !== null) && elementBeginsImplicitly(element));
}

/** Whether `element` is a Parallel join of `count` incoming flows. */
function parallelJoin(count: number, element: Element): boolean {
  const gateway = elementGateway(element);
  if (gateway === null) return false;
  const routed = routing(gateway[1]);
  return routed.concurrent && routed.conditional === null && gateway[1].incoming.length === count;
}

/** Whether the lists are pairwise disjoint. */
function disjoint(regions: readonly (readonly ElementId[])[]): boolean {
  return regions.every((first, index) => regions.slice(index + 1).every((other) => first.every((id) => !other.includes(id))));
}

/**
 * The join closing the block `anchor` begins and its regions, one per element of `firsts`, by the review's clauses
 * (`closingJoin`): each region is closed one step around except into the join and never steps onto `anchor` (single
 * exit), the regions are disjoint and each holds the source of exactly one incoming flow of the join, and the source of
 * each lies in exactly one (bijective exclusive feeding), no element outside them and `anchor` steps into them or the
 * join except `anchor` along `outs` (single entry), none begins with its level except, for a Scope's entry, the entered
 * children `firsts` the entry itself begins, every element of a region that may send two tokens either is the origin of
 * a block closed inside the region with no other flow reaching the join, or has at most one flow reaching the join (one
 * token per region), and unless `entry`, a Scope's entry, `anchor` does not arrive twice (one activation). `anchor` is
 * the origin, or for a boundary its host; `outs` are the flows it sends into the block.
 */
function closingJoin(program: Program, fuel: number, anchor: Element, outs: readonly FlowId[], entry: boolean,
  firsts: readonly ElementId[]): Block | null {
  if (fuel === 0 || firsts.length < 2) return null;
  const origin = elementHeader(anchor).id;
  const closes = (join: Element): Block | null => {
    const id = elementHeader(join).id;
    const regions = firsts.map((first) => spread(program, [origin, id], [first]));
    const inside = (target: ElementId): boolean => regions.some((region) => region.includes(target));
    const sources = (elementGateway(join)?.[1].incoming ?? []).map((flow) => program.flows.find((entry) => entry.id === flow)?.source ?? null);
    const reachesJoin = (flow: FlowId): boolean => {
      const next = programTarget(program, flow);
      return next !== null && (next === id || mayReach(program, [next], id));
    };
    const oneToken = (region: readonly ElementId[], element: Element): boolean => {
      const flows = around(program, elementHeader(element).id);
      if (!emitsTwo(program, element) || flows.filter(reachesJoin).length <= 1) return true;
      const gateway = elementGateway(element);
      if (gateway !== null && !routing(gateway[1]).concurrent) return false;
      const outgoing = elementOutgoing(element);
      const nested = closingJoin(program, fuel - 1, element, outgoing, false, targetsOf(program, outgoing));
      return nested !== null && region.includes(nested[0]) && nested[1].every((inner) => inner.every((member) => region.includes(member))) &&
        flows.filter((flow) => !outgoing.includes(flow)).every((flow) => !reachesJoin(flow));
    };
    const feeding = sources.every((source) => source !== null && regions.filter((region) => region.includes(source)).length === 1) &&
      regions.every((region) => sources.filter((source) => source !== null && region.includes(source)).length === 1);
    const entering = program.elements.every((element) => {
      const elementId = elementHeader(element).id;
      return inside(elementId) || around(program, elementId).every((flow) => {
        const target = programTarget(program, flow);
        return target === null || !(inside(target) || target === id) || (elementId === origin && outs.includes(flow));
      });
    });
    const accepted = firsts.every((first, index) => first !== origin && first !== id && regions[index]!.includes(first)) &&
      regions.every((region) => closedIn(program, [id], region)) && disjoint(regions) && feeding && entering &&
      regions.every((region) => region.every((member) => {
        const element = programElement(program, member);
        return element === null || (((entry && firsts.includes(member)) || !begunOnEntry(program, element)) && oneToken(region, element));
      })) &&
      (entry || !arrivesTwiceChecked(program, anchor));
    return accepted ? [id, regions] : null;
  };
  for (const join of program.elements) {
    if (!parallelJoin(firsts.length, join)) continue;
    const found = closes(join);
    if (found !== null) return found;
  }
  return null;
}

/**
 * The block a split from `source` begins: a Parallel or Inclusive Gateway, another element with two or more outgoing
 * flows, or an interrupting boundary with two or more flows (`Kernel.Laws.Flow.Forks`).
 */
function sourceBlock(program: Program, source: ElementId): Block | null {
  const fuel = program.elements.length + 1;
  const element = programElement(program, source);
  if (element !== null) {
    const gateway = elementGateway(element);
    if (gateway !== null && !routing(gateway[1]).concurrent) return null;
    const outgoing = elementOutgoing(element);
    return closingJoin(program, fuel, element, outgoing, false, targetsOf(program, outgoing));
  }
  const attached = programBoundary(program, source);
  if (attached === null || !attached[1].interrupting) return null;
  return closingJoin(program, fuel, attached[0], attached[1].outgoing, false, targetsOf(program, attached[1].outgoing));
}

/** The block the entry of the Scope `scope` begins with its entered children. */
function entryBlock(program: Program, scope: Element): Block | null {
  return closingJoin(program, program.elements.length + 1, scope, [], true,
    programEnteredChildren(program, elementHeader(scope).id).map((child) => elementHeader(child).id));
}

/** Every block of the program: what each element's and boundary's split and each Scope's entry begins. */
function blocks(program: Program): Block[] {
  return program.elements.flatMap((element) => {
    const found: Block[] = [];
    const split = sourceBlock(program, elementHeader(element).id);
    if (split !== null) found.push(split);
    if (elementScope(element) !== null) {
      const entered = entryBlock(program, element);
      if (entered !== null) found.push(entered);
    }
    for (const boundary of elementEnvelope(element)?.boundaries ?? []) {
      const fired = sourceBlock(program, boundary.id);
      if (fired !== null) found.push(fired);
    }
    return found;
  });
}

/**
 * The join of a block holding `left` and `right` in two distinct regions, each found from the list of the elements
 * enclosing it, itself first.
 */
function crossJoin(program: Program, left: readonly ElementId[], right: readonly ElementId[]): ElementId | null {
  for (const [join, regions] of blocks(program)) {
    const index = (place: readonly ElementId[]): number => regions.findIndex((region) => place.some((id) => region.includes(id)));
    const first = index(left);
    const second = index(right);
    if (first >= 0 && second >= 0 && first !== second) return join;
  }
  return null;
}

/**
 * A unit's walk to its next wait, passing every join (#162) except `join`, the Parallel join closing the block the unit
 * is a branch of or holds its resumption in two regions of (#163, `closingJoin`).
 */
const stoppingAt = (join: ElementId | null, ascends = false, ascendsInto: (id: ElementId) => boolean = () => true): Walk =>
  ({ stop: (element) => awaitsStimulus(element) || (join !== null && elementHeader(element).id === join), ascends, ascendsInto });

/** The closure a token on `start` runs in: the work it reaches, stopping where it waits and at `join`. */
const branchClosure = (reading: Reading, program: Program, join: ElementId | null, start: FlowId): Closure =>
  checkedWalk(reading, program, stoppingAt(join), flowTargets(program, [start]).map(toEnter));

/** The closure the resumptions in `wakes` run in, which one Signal broadcast may start together, stopping at `join`. */
const wakeClosure = (reading: Reading, program: Program, join: ElementId | null, wakes: readonly Visit[]): Closure =>
  checkedWalk(reading, program, stoppingAt(join), wakes);

/**
 * Whether `own` acts on work `other` begins or completes, so their order decides what is left: it removes a region
 * holding an element `other` begins outside the called instances its own Calls start (`exposed`), resumes a Signal
 * subscription `other` opens, or compensates an Activity `other` completes. A removal that ends a Conditional
 * subscription against `other`'s write is a race, not this (`closureWalk`).
 */
function interferes(program: Program, own: Closure, other: Closure): boolean {
  return own.withdraws.some((withdrawal) => other.exposed.some((id) => mayRemove(program, withdrawal, id))) ||
    own.resumes.some((id) => other.begun.includes(id)) || own.compensates.some((id) => other.completed.includes(id));
}

/**
 * What two closures that may run in either order would answer differently: a name one writes and the other reads or
 * writes, opening or ending a Conditional subscription counting as reading its condition's names (`closureWalk`;
 * `flow.concurrentWrite`), or work one acts on that the other begins or completes (`flow.concurrentInterference`). A
 * closure the checker did not accept (`checkedWalk`) may hold work its walk missed, so it counts as interfering.
 */
function conflict(program: Program, own: Closure, other: Closure): string | null {
  if (!own.checked || !other.checked) return "flow.concurrentInterference";
  if (races(own.footprint, other.footprint)) return "flow.concurrentWrite";
  return interferes(program, own, other) || interferes(program, other, own) ? "flow.concurrentInterference" : null;
}

/**
 * The first conflict (`conflict`) of `own` with one of `others`, branches one closure begins together, in that closure
 * or in the one a later Signal broadcast starts by resuming a subscription each left open, which it resumes in the order
 * this closure opened them; both stop at `join`, the join closing the block they are the branches of.
 */
function branchesAgainst(reading: Reading, program: Program, join: ElementId | null, own: Closure, others: readonly Closure[]): string | null {
  const found = firstOf(others, (other) => conflict(program, own, other));
  if (found !== null || own.wakes.length === 0) return found;
  const ownWake = wakeClosure(reading, program, join, own.wakes);
  return firstOf(others.filter((other) => other.wakes.length > 0),
    (other) => conflict(program, ownWake, wakeClosure(reading, program, join, other.wakes)));
}

/**
 * Under `BranchSchedule.orderInvariant`, the branches of a split may not conflict (`conflict`) in the closure that
 * begins them, nor in the one a later Signal broadcast starts by resuming a subscription each branch left open, which it
 * resumes in the order this closure opened them: BPMN 2.0.2 lets concurrent branches interleave in any order (Table
 * 13.1, §13.3.1), so a value, a removal, a resumption or a record would depend on the closure's order, which no input
 * states (issue #81). CIB runs the first-declared branch first (CIB-OP-0016), the profile option
 * `declarationDepthFirst` (PC-BASIC-03). A split is a Parallel or Inclusive Gateway, or any element or Boundary Event
 * with several outgoing flows. A forward-compatible restriction, and a conservative one: a branch counts what its
 * elements write (`Reading.writes`), what the catchers, handlers and Signal and Conditional catches it may resume in
 * the closure do, and a loop that may run no instance as completing (issue #99); a Call's output mappings count as
 * written even when the called instance waits, and a JUEL text as reading every name; any raise may meet any catcher
 * around it, any Signal throw any Signal subscription and any Compensation throw any record in its Scope; a later
 * profile may take the interleaving as a choice input instead. A branch runs to its next wait through every join (#162),
 * except the Parallel join closing the block its split begins (`sourceBlock`, #163), which orders the work after it
 * after every branch; past any other join the work two branches reach counts in both and is held against itself. A
 * branch that opens or ends a Conditional subscription, by beginning, completing or removing what holds it, reads its
 * condition's names (`closureWalk`), so a write of another branch on either side of that lifetime is refused,
 * value-blind. Not counted: what an element it stops at evaluates besides its input mappings, its Multi-Instance
 * definition and the conditions of the subscriptions it opens.
 */
export function concurrentBranches(reading: Reading, program: Program, flow: Flow): string | null {
  switch (program.options.branchSchedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return null;
    case BranchSchedule.OrderInvariant: {
      const source = programElement(program, flow.source);
      const gateway = source === null ? null : elementGateway(source);
      if (gateway !== null && !routing(gateway[1]).concurrent) return null;
      const join = sourceBlock(program, flow.source)?.[0] ?? null;
      const own = branchClosure(reading, program, join, flow.id);
      const others = leaving(program, flow.source).filter((other) => other !== flow.id).map((other) => branchClosure(reading, program, join, other));
      return branchesAgainst(reading, program, join, own, others);
    }
  }
  return assertNever(program.options.branchSchedule);
}

// Fan-outs of one element's run.
//
// Besides a split's branches and a loop's instances, one element's run may queue several units of work that the
// closure then runs in an order no input states: the resumptions a Signal throw fires beside its thrower's continuation,
// the catcher of an intermediate or end Escalation beside its thrower, the Conditional items a write makes true beside
// its writer, and the compensation handlers one trigger begins together. One check per mechanism compares the units with
// `conflict`; a unit is the closure walk from where it starts, and a continuation ascends, since a token that ends its
// Scope lets the Scope complete beside the other units (`step.ts` `settle` completes idle scopes only after every signal
// and token).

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
 * The anchor of the subscription `visit` resumes and the Scopes enclosing it, innermost first: where a block's region may
 * hold it (`crossJoin`).
 */
function placeOf(program: Program, visit: Visit): ElementId[] {
  const anchor = anchorOf(program, visit);
  if (anchor === null) return [];
  return [elementHeader(anchor).id, ...ancestors(program, elementHeader(anchor).parent).map((scope) => elementHeader(scope).id)];
}

/** The join closing a block whose distinct regions hold the anchors of `left` and `right` (`crossJoin`, #163). */
const joinBetween = (program: Program, left: Visit, right: Visit): ElementId | null =>
  crossJoin(program, placeOf(program, left), placeOf(program, right));

/**
 * The elements enclosing `element` across Call boundaries: its Scopes and, from its process level, every Call of that
 * process with what encloses it, read from closed sets: `element` and the Calls around it outward (`originsOf`), and each
 * one's Scopes (`chainOf`); `null` where a set is not closed.
 */
function enclosingAcross(program: Program, element: Element): ElementId[] | null {
  const origins = originsOf(program, element);
  if (origins === null) return null;
  const chains = origins.map((origin) => chainOf(program, origin));
  if (chains.some((chain) => chain === null)) return null;
  return origins.flatMap((origin, index) => [...(chains[index] ?? []).map((scope) => elementHeader(scope).id),
    ...callersOf(program, origin).map((call) => elementHeader(call).id)]);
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
function solitary(reading: Reading, program: Program, element: Element): boolean {
  const enclosing = ancestors(program, elementHeader(element).parent);
  const top = enclosing.at(-1) ?? element;
  return !programInCalledProcess(program, elementHeader(top).id) && !concurrentLevel(reading, { alongFlows: false }, programSiblings(program, elementHeader(top))) &&
    enclosing.every((scope) => (elementEnvelope(scope)?.multiInstance ?? null) === null &&
      !concurrentLevel(reading, { alongFlows: false }, programChildren(program, elementHeader(scope).id)));
}

/** Whether a token leaving `source`, or one of its boundary Events, may reach `target`. */
const leadsTo = (program: Program, source: Element, target: ElementId): boolean =>
  reaches(program, [elementHeader(source).id, ...(elementEnvelope(source)?.boundaries ?? []).map((attached) => attached.id)], target);

/**
 * Whether `element`'s level is entered once per process instance and moves one token at a time along its flows, so its
 * occurrences complete one after another along that token's path: that level and every level around it move no two
 * tokens at once along their flows (`concurrentLevel`), no Scope around it loops, is a compensation handler, begun once
 * per record, or may be entered again (`reaches` from it or its boundary Events back to it), and its process is the root
 * process, which no Call calls.
 */
function runsOnce(reading: Reading, program: Program, element: Element): boolean {
  const enclosing = ancestors(program, elementHeader(element).parent);
  const top = enclosing.at(-1) ?? element;
  return !programInCalledProcess(program, elementHeader(top).id) && !concurrentLevel(reading, { alongFlows: true }, programSiblings(program, elementHeader(top))) &&
    enclosing.every((scope) => (elementEnvelope(scope)?.multiInstance ?? null) === null && !handler(reading, scope) &&
      !leadsTo(program, scope, elementHeader(scope).id) &&
      !concurrentLevel(reading, { alongFlows: true }, programChildren(program, elementHeader(scope).id)));
}

/**
 * The elements whose occurrences tell apart two open occurrences of the subscription a resumption fires, which one throw
 * or write may resume together: the Scope its anchor lies in, or at a called process's level its Calls; none for a
 * solitary anchor (`solitary`), whose level is entered once at a time, and none at the root process's level, whose
 * subscriptions are open once.
 */
function holders(reading: Reading, program: Program, visit: Visit): ElementId[] {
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
function closedAt(reading: Reading, program: Program, thrower: Element, visit: Visit): boolean {
  const held = visit.tag === VisitTag.Enters ? null : anchorOf(program, visit);
  if (held === null || !solitary(reading, program, held)) return false;
  const heldHeader = elementHeader(held);
  const heldProcess = programProcessOf(program, heldHeader);
  const sameLevel = (holder: Element): boolean => {
    const header = elementHeader(holder);
    const process = programProcessOf(program, header);
    return header.parent === heldHeader.parent &&
      (process === null || heldProcess === null ? process === heldProcess : definitionRefEquals(process.definition, heldProcess.definition));
  };
  return [thrower, ...ancestors(program, elementHeader(thrower).parent)].some((holder) =>
    sameLevel(holder) && elementHeader(holder).id !== heldHeader.id);
}

/**
 * What a resumption's first visit removes, as a queued signal that runs before any token moves: an interrupting
 * boundary's host or an interrupting Event Sub-Process's Scope. What its path removes later is not this.
 */
function firstWithdrawals(reading: Reading, program: Program, visit: Visit): Withdrawal[] {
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
 * Whether a resumption's first visit removes `element` together with the level its token goes on in, so the
 * continuation never moves beside the resumption: the removal reaches `element` and is not an interruption of `element`
 * itself, whose outflow lies outside it. What the completion queues by signal runs beside that removal, a signal too, so
 * it is never excluded (`queuedBeside`).
 */
function preempts(reading: Reading, program: Program, visit: Visit, element: Element): boolean {
  const id = elementHeader(element).id;
  return firstWithdrawals(reading, program, visit).some((withdrawal) =>
    withdrawal.root !== id && surelyRemoves(program, withdrawal, id));
}

/**
 * A path against a second occurrence of itself that the elements `held` tell apart: one occurrence's path may not write
 * a name, nor remove an element holding the other occurrence.
 */
function againstHolders(program: Program, held: readonly ElementId[], wake: Closure): string | null {
  if (held.length === 0) return null;
  if (!wake.checked) return "flow.concurrentInterference";
  if (races(wake.footprint, wake.footprint)) return "flow.concurrentWrite";
  return wake.withdraws.some((withdrawal) => held.some((id) => mayRemove(program, withdrawal, id)))
    ? "flow.concurrentInterference"
    : null;
}

/**
 * Whether two tokens may arrive at `element` within one occurrence of its level, each beginning an occurrence while the
 * other may still be open: two flows of one split lead to it, a boundary that does not interrupt, and so may fire beside
 * its host and again, leads to it, a boundary leads to it along two flows, or two of the level's starts or implicitly
 * begun children do (`reaches`, through Activities and boundary flows). One token reaches an element again only after
 * the occurrence it left completed, so a loop without a split adds none.
 */
function arrivesTwice(program: Program, element: Element): boolean {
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
  return begun.filter(arrives).length >= 2 || level.some((other) => {
    const gateway = elementGateway(other);
    return ((gateway === null || routing(gateway[1]).concurrent) && elementOutgoing(other).filter(leads).length >= 2) ||
      (elementEnvelope(other)?.boundaries ?? []).some((attached) =>
        (!attached.interrupting && attached.outgoing.some(leads)) || attached.outgoing.filter(leads).length >= 2);
  });
}

/**
 * Whether two occurrences of `element` may be open at once: a parallel loop's instances, a compensation handler, begun
 * once per record, an Event Sub-Process that does not interrupt, which may start again, two tokens arriving in one
 * occurrence of its level (`arrivesTwice`), or that level open twice: its Scope's, or a called process's that two Calls,
 * or one Call that runs twice, call. Running out of fuel, which only a Call cycle does, answers yes.
 */
function runsTwice(reading: Reading, program: Program, fuel: number, element: Element): boolean {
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
    programCallerDeployment(program, elementHeader(holder)), work).some((process) => callers(program, process).length >= 2);
}

/**
 * A resumption against itself, when its subscription may be open twice at once (`holders`, `againstHolders`), along a
 * path that ascends into the completions of the Scopes and Calls that may hold the two occurrences apart (`heldTwice`,
 * #194): each such holder may complete in this closure beside the other occurrence's, while one holding both completes
 * only after both, as a pair's ascent stops below what the pair shares (`signalFanOut`).
 */
function againstItself(reading: Reading, program: Program, visit: Visit): string | null {
  const apart = (id: ElementId): boolean => {
    const holder = programElement(program, id);
    return holder !== null && heldTwice(reading, program, holder);
  };
  return againstHolders(program, holders(reading, program, visit),
    checkedWalk(reading, program, { stop: awaitsStimulus, ascends: true, ascendsInto: apart }, [visit]));
}

/** The walk of a resumption's or catcher's path: a branch's, stopping where it waits and passing every join. */
const pathOf = (reading: Reading, program: Program, begun: readonly Visit[]): Closure =>
  checkedWalk(reading, program, { stop: awaitsStimulus, ascends: false }, begun);

/**
 * What a token leaving `element` runs next in its closure, through every join: its flows and, ascending, the completion
 * of the Scope or called process its token may end (review change 4: `step.ts` `settle` completes an idle scope only
 * after every signal and token, so that completion goes on beside the other units).
 */
function continuation(reading: Reading, program: Program, element: Element): Closure {
  const walk: Walk = { stop: awaitsStimulus, ascends: true };
  return checkedWalk(reading, program, walk, onwardVisits(reading, program, walk, element));
}

/**
 * Under `BranchSchedule.OrderInvariant`, the work one Signal throw starts in its closure may not conflict (`conflict`):
 * its thrower's continuation and the resumption of every Signal subscription it may resume, any of the program as
 * `admission/flow/closure.ts` `beyond` counts, which the closure runs in arming order, an order no input states (BPMN 2.0.2
 * §10.5.1 lets one Signal reach every catcher; issue #81). A resumption whose first visit removes the thrower
 * (`preempts`) is not held against the continuation: that removal is a queued signal, which runs before any token the
 * thrower's completion emits, whatever the schedule. A resumption that cannot be open while the thrower runs
 * (`closedAt`) is dropped, and one whose subscription may be open twice at once is held against itself (`againstItself`),
 * ascending into the holders that may keep its two occurrences apart.
 * A resumption is compared with the continuation, and two resumptions pairwise, along paths that ascend into the
 * completions of the Scopes and Calls not enclosing both (`enclosingAcross`, `Walk.ascendsInto`): one that holds only one
 * of them may complete in this closure, its completion running beside the other, while one enclosing both completes
 * only after both, so an ascent stops below the least Scope or Call the pair shares, and their shared completion is not
 * held against itself. Two resumptions anchored in distinct regions of a block stop at the join closing it
 * (`joinBetween`, #163). Two resumptions of which one withdraws the other's boundary (`withdrawsHostBoundary`) run in
 * arming order, which decides whether that boundary fires, so the throw refuses with `flow.concurrentInterference`; so it
 * does where the elements around the thrower or a resumption are not settled (`enclosingAcross`).
 */
function signalFanOut(reading: Reading, program: Program, element: Element): string | null {
  const event = elementEvent(element);
  const thrown = event === null ? null : eventPayloadThrow(event[1]);
  if (thrown === null || throwView(thrown).signal === null) return null;
  const wakes = program.elements.flatMap((other) => catching(signalled, other))
    .filter((visit) => !closedAt(reading, program, element, visit));
  const enclosing = (visit: Visit): ElementId[] | null => {
    const anchor = anchorOf(program, visit);
    return anchor === null ? [] : enclosingAcross(program, anchor);
  };
  const thrower = enclosingAcross(program, element);
  if (thrower === null || wakes.some((visit) => enclosing(visit) === null)) return "flow.concurrentInterference";
  const own = continuation(reading, program, element);
  const around = (visit: Visit): ElementId[] => enclosing(visit) ?? [];
  const ascending = (visit: Visit, other: readonly ElementId[], join: ElementId | null): Closure => checkedWalk(reading, program,
    stoppingAt(join, true, (id) => !(around(visit).includes(id) && other.includes(id))), [visit]);
  const pairs = (visits: readonly Visit[]): string | null => {
    for (const [index, visit] of visits.entries()) {
      for (const other of visits.slice(index + 1)) {
        if (withdrawsHostBoundary(reading, program, visit, other) || withdrawsHostBoundary(reading, program, other, visit)) {
          return "flow.concurrentInterference";
        }
        const join = joinBetween(program, visit, other);
        const found = conflict(program, ascending(visit, around(other), join), ascending(other, around(visit), join));
        if (found !== null) return found;
      }
    }
    return null;
  };
  return firstOf(wakes.filter((visit) => !preempts(reading, program, visit, element)), (visit) => conflict(program, own, ascending(visit, thrower, null))) ??
    pairs(wakes) ?? firstOf(wakes, (visit) => againstItself(reading, program, visit));
}

/**
 * Under `BranchSchedule.OrderInvariant`, an Escalation thrower's continuation may not conflict with what a catcher that
 * does not interrupt it runs: BPMN 2.0.2 §10.5.1 continues the thrower, an End Event's Scope included, while the
 * catcher's path runs, in an order no input states (issue #81). The catchers are read from closed sets (`catchersChecked`);
 * where one is not closed the throw refuses with `flow.concurrentInterference`.
 */
function escalationFanOut(reading: Reading, program: Program, element: Element): string | null {
  if (!reading.escalates(element)) return null;
  const caught = catchersChecked(reading, program, element);
  if (caught === null) return "flow.concurrentInterference";
  const beside = caught.filter((visit) => {
    switch (visit.tag) {
      case VisitTag.Fires:
        return !visit.boundary.interrupting;
      case VisitTag.Enters:
        return !reading.interrupts(visit.element);
      case VisitTag.Completes:
      case VisitTag.Passes:
      case VisitTag.Released:
        return false;
    }
    return assertNever(visit);
  });
  return beside.length === 0 ? null : conflict(program, continuation(reading, program, element), pathOf(reading, program, beside));
}

/**
 * Whether `first`, an interrupting Event Sub-Process's entry, withdraws the boundary `second` fires, so the boundary
 * never fires after it (`state/removal.ts` `withdrawHost`, CIB-INT-0044): the boundary's host is the Sub-Process the
 * Event Sub-Process lies directly in, and no Multi-Instance body, whose boundaries hang on the body rather than on the
 * instance interrupted. A called process's Event Sub-Process lies at a process level, so its Call's boundaries never
 * match.
 */
function withdrawsHostBoundary(reading: Reading, program: Program, first: Visit, second: Visit): boolean {
  if (first.tag !== VisitTag.Enters || second.tag !== VisitTag.Fires || !reading.interrupts(first.element)) return false;
  const host = programBoundary(program, second.boundary.id)?.[0] ?? null;
  return host !== null && elementHeader(first.element).parent === elementHeader(host).id &&
    (elementEnvelope(host)?.multiInstance ?? null) === null;
}

/**
 * Whether two Conditional resumptions are one contest, whose order the input's ranking decides
 * (`feature/subscriptions/conditions.ts` `resolveContests`, CIB-LIM-0053): one's first visit removes the other's anchor
 * or withdraws its boundary (`withdrawsHostBoundary`), or both are arms of one Event-Based Gateway.
 */
function contested(reading: Reading, program: Program, left: Visit, right: Visit): boolean {
  const removes = (first: Visit, second: Visit): boolean => {
    const anchor = anchorOf(program, second);
    return anchor !== null && firstWithdrawals(reading, program, first).some((withdrawal) =>
      surelyRemoves(program, withdrawal, elementHeader(anchor).id));
  };
  const rightAnchors = anchors(program, right);
  return removes(left, right) || removes(right, left) || withdrawsHostBoundary(reading, program, left, right) ||
    withdrawsHostBoundary(reading, program, right, left) || anchors(program, left).some((id) => {
    const gateway = rightAnchors.includes(id) ? programElement(program, id) : null;
    const payload = gateway === null ? null : elementGateway(gateway);
    return payload !== null && routing(payload[1]).waits;
  });
}

/**
 * What the arming on entering `element` evaluates, and what that entry begins beside it. The arming's Conditional
 * resumptions: the element's Conditional boundaries and the Conditional Event Sub-Process starts of the level its entry
 * opens, a Scope's children or a Call's called processes' (`feature/subscriptions.ts` `armBegun`, which evaluates both as
 * one), or for a start Event of the root process the root's own starts (`step/begin.ts` `beginStart`). What the entry
 * begins: a Scope's entered children, a Call's called none starts, the start Event itself.
 */
function armedOn(program: Program, element: Element): readonly [Visit[], readonly Element[]] {
  const boundaries = (elementEnvelope(element)?.boundaries ?? []).filter((attached) => conditional(attached.subscription))
    .map((attached): Visit => ({ tag: VisitTag.Fires, boundary: attached }));
  const starts = (level: readonly Element[]): Visit[] => startingSubProcesses(level, conditional).map(toEnter);
  const scope = elementScope(element);
  if (scope !== null) return [[...boundaries, ...starts(programChildren(program, scope[0].id))], programEnteredChildren(program, scope[0].id)];
  const header = elementHeader(element);
  if (elementStart(element) !== null && header.parent === null && !programInCalledProcess(program, header.id)) {
    return [starts(programSiblings(program, header)), [element]];
  }
  return [[...boundaries, ...starts(calledLevel(program, element))], calledStarts(program, element)];
}

/**
 * Under `BranchSchedule.OrderInvariant`, the Conditional items one arming finds true may not conflict with the work the
 * entry that armed them begins (`armedOn`), nor with each other: `feature/subscriptions.ts` `subscribeFired` queues their
 * firings after the entry's `begin` signals, each contest at its first member's place in evaluation order, so the
 * firings' tokens and the entry's join one queue in an order no input states (BPMN 2.0.2 §13.4.4 gives simultaneous
 * triggers no order; issue #81; P1 census, G2). A boundary lies outside the element, so its firing is held against the
 * element's whole run, its completion and what follows it in its Scope included, which ends only after both; a start in
 * the level the entry opens against what begins there. A firing whose first visit removes every element the entry begins
 * (`firstWithdrawals`), an interrupting boundary of the Scope or an interrupting Event Sub-Process start in it, is not
 * held against the entry: that removal is a queued signal, which runs before any token the entry emits, as is an
 * interrupting boundary of an element whose entry begins nothing. Two firings that
 * are one contest (`contested`) are ordered by the input's ranking. Two firings anchored in distinct regions of a block
 * stop at the join closing it (`joinBetween`, #163).
 */
function armingFanOut(reading: Reading, program: Program, element: Element): string | null {
  const [fired, begun] = armedOn(program, element);
  const paths = fired.map((visit) => [visit, pathOf(reading, program, [visit])] as const);
  const { id } = elementHeader(element);
  const clears = (visit: Visit): boolean => firstWithdrawals(reading, program, visit).some((withdrawal) =>
    (begun.length > 0 ? begun.map((child) => elementHeader(child).id) : [id]).every((child) => surelyRemoves(program, withdrawal, child)));
  const finishes = runsThrough(reading, element) || (begun.length === 0 && !awaitsStimulus(element));
  const run = checkedWalk(reading, program, { stop: awaitsStimulus, ascends: true, ascendsInto: (into) => into === id },
    [...begun.map(toEnter), ...(finishes ? [{ tag: VisitTag.Completes, element } as const] : [])]);
  const found = firstOf(paths.filter(([visit]) => !clears(visit)),
    ([visit, path]) => conflict(program, path, visit.tag === VisitTag.Fires ? run : pathOf(reading, program, begun.map(toEnter))));
  if (found !== null) return found;
  for (const [index, [visit, path]] of paths.entries()) {
    const found = firstOf(paths.slice(index + 1).filter(([other]) => !contested(reading, program, visit, other)),
      ([other, otherPath]) => {
        const join = joinBetween(program, visit, other);
        return join === null ? conflict(program, path, otherPath)
          : conflict(program, checkedWalk(reading, program, stoppingAt(join), [visit]), checkedWalk(reading, program, stoppingAt(join), [other]));
      });
    if (found !== null) return found;
  }
  return null;
}

/**
 * Whether at most one occurrence of `element` stands at a time and, while it is held, nothing in it or on it is open: no
 * two of its occurrences may be open at once (`runsTwice`), and it holds no looping instance apart from its body, whose
 * own boundaries are armed while an instance is held. A held occurrence has entered no interior and armed no boundary,
 * which its release does.
 */
function holdsAlone(reading: Reading, program: Program, element: Element): boolean {
  return !runsTwice(reading, program, program.elements.length + 1, element) &&
    !(elementEnvelope(element)?.multiInstance != null && holdsInput(program, element));
}

/** Whether `element` is `anchor` or encloses it. */
function atOrAround(program: Program, element: Element, anchor: Element): boolean {
  const id = elementHeader(element).id;
  return elementHeader(anchor).id === id || ancestors(program, elementHeader(anchor).parent).some((scope) => elementHeader(scope).id === id);
}

/**
 * Whether no release of `element` can happen while `writer` runs inside it: its level is entered once at a time
 * (`solitary`) and it holds no looping instance apart from its body, so its one occurrence that could hold runs the
 * writer instead.
 */
function holdsWriter(reading: Reading, program: Program, writer: Element, element: Element): boolean {
  const id = elementHeader(element).id;
  return solitary(reading, program, element) && !(elementEnvelope(element)?.multiInstance != null && holdsInput(program, element)) &&
    ancestors(program, elementHeader(writer).parent).some((scope) => elementHeader(scope).id === id);
}

/**
 * Whether the wakes `left` and `right` can never be pending together, so that no write wakes both, whatever names it
 * writes: either's anchor, the element holding its level's token while it is pending, closes the other (`closedAt`), an
 * Event Sub-Process start holding no token; or one is the release of a held element that `holdsAlone` and the other
 * hangs at or inside that element (`atOrAround`), whose boundaries and interior open only at the release (BPMN 2.0.2
 * §10.4.2, §13.2.2). Symmetric by construction.
 */
function pendingApart(reading: Reading, program: Program, left: Visit, right: Visit): boolean {
  const closes = (visit: Visit, other: Visit): boolean => {
    const anchor = visit.tag === VisitTag.Enters ? null : anchorOf(program, visit);
    return anchor !== null && closedAt(reading, program, anchor, other);
  };
  const around = (visit: Visit, other: Visit): boolean => {
    if (visit.tag !== VisitTag.Released || !holdsAlone(reading, program, visit.element)) return false;
    const anchor = anchorOf(program, other);
    return anchor !== null && atOrAround(program, visit.element, anchor);
  };
  return closes(left, right) || closes(right, left) || around(left, right) || around(right, left);
}

/** The elements whose records the compensation handler `element` runs for (`subjectsOf`). */
const handledSubjects = (program: Program, element: Element): Element[] =>
  [...new Set(subjectsOf(program, element))].flatMap((id) => programElement(program, id) ?? []);

/**
 * Whether the compensation handler `element` may run for two records in one closure: two distinct subjects name it
 * (#155), or one may complete twice in one closure (`completesTwice`).
 */
const handlesTwice = (reading: Reading, program: Program, element: Element): boolean => {
  const subjects = handledSubjects(program, element);
  return subjects.length >= 2 || subjects.some((subject) => completesTwice(reading, program, subject));
};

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

/**
 * What runs after `element` completes in its closure: what the completion queues by signal (`queuedBeside`) and the tokens
 * of its own way on, or with `signals` the former alone; a loop's tokens leave it only once its finish, a signal, has run,
 * so they follow either way. A compensation handler has no flow, so what follows it is its trigger's continuation and
 * fellow handlers. Its trigger begins it once per record, so the walk neither runs it again nor completes it when its one
 * subject leaves at most one record (`recordsOnce`).
 */
function resumption(reading: Reading, program: Program, element: Element, signals: boolean): Closure {
  const { id } = elementHeader(element);
  const subjects = handler(reading, element) ? handledSubjects(program, element) : [];
  const once = subjects.length === 1 && recordsOnce(reading, program, subjects[0]!);
  const walk: Walk = once
    ? { stop: (other) => elementHeader(other).id === id || awaitsStimulus(other), ascends: true, ascendsInto: (into) => into !== id }
    : { stop: awaitsStimulus, ascends: true };
  const tokens = signals && elementEnvelope(element)?.multiInstance == null ? [] : onwardVisits(reading, program, walk, element);
  return checkedWalk(reading, program, walk, [...tokens, ...queuedBeside(reading, program, element)]);
}

/**
 * Under `BranchSchedule.OrderInvariant`, a write's Conditional firings may not conflict with the writer's continuation
 * nor with each other: `feature/subscriptions/conditions.ts` `offerWrites` queues the firings of the items one write
 * makes true after the writer's completion, each contest at its first member's place in evaluation order, an order no
 * input states (issue #81, review change 2). A writer is an element whose run writes, or a boundary whose firing
 * writes; what runs after it (`resumption`) is held against each resumption its write may make true (`mayMakeTrue`),
 * one whose first visit removes it (`preempts`) against what it queues by signal alone; an Event Sub-Process writes
 * its start's outputs as it begins, so its entered children are held against them too. The Conditional resumptions
 * `element` holds are held against every other one, whatever their reads: one write signal may write several names, a
 * variable command's or a completion's outputs, and fire every Conditional reading any of them in one batch (#211);
 * unless they are one contest (`contested`), whose order the input's ranking states, two anchored in distinct regions
 * of a block stopping at the join closing it (`joinBetween`, #163), and against themselves when open twice at once
 * (`againstItself`); never two that cannot be pending together (`pendingApart`), which no write wakes both. Every walk
 * arms every Conditional once its unit writes (`closureWalk`), so two writing units beside a writing Conditional path
 * conflict: a conservative bound. The releases one write queues after its firings run the same way (A5): each wake a
 * write may cause (`writeWakes`) is held against the writer's continuation, unless it is the release of an element
 * that cannot hold while the writer runs (`closedAt`, `holdsWriter`), and the release of a held occurrence of
 * `element` against a second occurrence of itself and every other wake `pendingApart` does not exclude. A released
 * occurrence begins as its arrival would, so its path follows what follows that arrival: a Multi-Instance body's
 * completion, a handler's run's advance and its thrower's resumption (`beyond`).
 */
function writeFanOut(reading: Reading, program: Program, element: Element): string | null {
  const resumed = (written: NameSet): Array<readonly [Visit, Closure]> =>
    writeWakes(program, written).filter((visit) => visit.tag !== VisitTag.Released ||
      !(closedAt(reading, program, element, visit) || holdsWriter(reading, program, element, visit.element)))
      .map((visit) => [visit, pathOf(reading, program, [visit])] as const);
  const written = contribution(reading, program, element).footprint.writes;
  const scope = elementScope(element);
  const inside = scope !== null && scopeKindStart(scope[1].kind) !== null ? programEnteredChildren(program, scope[0].id).map(toEnter) : [];
  const own = (): string | null => {
    if (written.names.length === 0 && !written.all) return null;
    const next = resumption(reading, program, element, false);
    const signals = resumption(reading, program, element, true);
    const begun = pathOf(reading, program, inside);
    return firstOf(resumed(written), ([visit, wake]) => preempts(reading, program, visit, element)
      ? conflict(program, signals, wake)
      : conflict(program, next, wake) ?? conflict(program, begun, wake));
  };
  const fired = (): string | null => firstOf(elementEnvelope(element)?.boundaries ?? [], (attached) => {
    const names = reading.fires(attached);
    if (names.length === 0) return null;
    const next = checkedWalk(reading, program, { stop: awaitsStimulus, ascends: true }, flowTargets(program, attached.outgoing).map(toEnter));
    return firstOf(resumed({ names, all: false }), ([, wake]) => conflict(program, next, wake));
  });
  const together = (left: Visit) => (right: Visit): boolean =>
    visitKey(left) !== visitKey(right) && !contested(reading, program, left, right);
  const owned = [...catching(conditional, element), ...(mayHold(program, element) ? [toRelease(element)] : [])];
  const wakes = [...conditionalCatches(program), ...releasable(program)];
  const rivals = (): string | null => firstOf(owned, (visit) => {
    const wake = pathOf(reading, program, [visit]);
    return againstItself(reading, program, visit) ??
      firstOf(wakes.filter((other) => together(visit)(other) && !pendingApart(reading, program, visit, other)), (other) => {
        const join = joinBetween(program, visit, other);
        return join === null ? conflict(program, wake, pathOf(reading, program, [other]))
          : conflict(program, checkedWalk(reading, program, stoppingAt(join), [visit]), checkedWalk(reading, program, stoppingAt(join), [other]));
      });
  });
  return own() ?? fired() ?? rivals();
}

/**
 * Under `BranchSchedule.OrderInvariant`, the compensation handlers one Compensation throw or Cancel End may begin
 * together may not conflict: a handler's own run, without the resumption of the trigger once it completes, which comes
 * after every handler it races. `feature/compensation.ts` `precedes` orders two records by Sequence Flow from one
 * subject or its boundary Events to the other's, by data or by one subject; handlers it leaves unordered begin together,
 * in declaration order, an order no input states (BPMN 2.0.2 §13.5.5; issue #81). A pair of handlers counts as ordered
 * only when `precedes` orders every pair of their records in every run (P1 track review, change 1), which holds for two
 * subjects that are one, ordered by completion; or a path leads from one's boundary Events to the other, ordered
 * whatever the completion; or a path leads from `a` to `b`, which orders every record of `a` before a later one of `b`,
 * and a record of `a` after one of `b` is ordered too or cannot exist: a path leads back from `b` to `a`, so their
 * completion orders that pair the same way, or `a` runs once along one token's path (`runsOnce`) and no way a token can
 * go from `b` (`reaches`, which passes Activities and follows boundary flows, unlike `flowReaches`) returns to `a`.
 * Without `runsOnce` a second token completes `a` after `b` (a conditioned path from `a` to `b` beside a fork, the
 * review's witness; a fork sending a second token to `a`, though every path to `b` passes `a`); without `reaches` one
 * token returns to `a` through an Activity or a boundary flow; and a Scope around `a` entered again hands its parent
 * the records of two occurrences, which meet in one run. A data dependency is not counted, a conservative reading. Two
 * records of one closure are ordered by the program's structure (`structurallyBefore`). A handler runs once per record,
 * so one that two distinct subjects name is held against itself too, unless their records are ordered (#155), and so is
 * one whose subject may complete twice in one closure (`completesTwice`), whose records there have no order (I1 (d));
 * an Event Sub-Process handler, whose one subject `subjectsOf` lists twice, is not.
 */
function compensationFanOut(reading: Reading, program: Program, element: Element): string | null {
  if (!reading.compensates(element)) return null;
  const unit = (handlerElement: Element): Closure => {
    const id = elementHeader(handlerElement).id;
    const begun = checkedWalk(reading, program, { stop: (other) => elementHeader(other).id === id || awaitsStimulus(other), ascends: false },
      [toEnter(handlerElement)]);
    if (awaitsStimulus(handlerElement)) return begun;
    const run = contribution(reading, program, handlerElement);
    return { ...begun, footprint: joined(begun.footprint, run.footprint), withdraws: [...run.withdraws, ...begun.withdraws],
      completed: [id, ...begun.completed] };
  };
  const boundariesOf = (id: ElementId): ElementId[] => {
    const found = programElement(program, id);
    return (found === null ? [] : elementEnvelope(found)?.boundaries ?? []).map((attached) => attached.id);
  };
  const follows = (first: ElementId, second: ElementId): boolean => {
    const subject = programElement(program, first);
    return flowReaches(program, [first], second) && (flowReaches(program, [second], first) ||
      (!reaches(program, [second], first) && subject !== null && runsOnce(reading, program, subject)));
  };
  const joinedBy = (first: ElementId, second: ElementId): boolean =>
    flowReaches(program, boundariesOf(first), second) || follows(first, second);
  const twice = (subject: ElementId): boolean => {
    const found = programElement(program, subject);
    return found !== null && completesTwice(reading, program, found);
  };
  const ordered = (left: Element, right: Element): boolean =>
    subjectsOf(program, left).every((first) => subjectsOf(program, right).every((second) =>
      (first === second && !twice(first)) || joinedBy(first, second) || joinedBy(second, first)));
  const handlers = handlersOf(reading, program, element);
  for (const [index, handlerElement] of handlers.entries()) {
    const against = [...(handlesTwice(reading, program, handlerElement) ? [handlerElement] : []), ...handlers.slice(index + 1)];
    const found = firstOf(against.filter((other) => !ordered(handlerElement, other)),
      (other) => conflict(program, unit(handlerElement), unit(other)));
    if (found !== null) return found;
  }
  return null;
}

/**
 * Under `BranchSchedule.OrderInvariant`, the children the entry of a Scope begins together may not conflict, compared as
 * a split's branches (`branchesAgainst`): without a start Event every child that begins implicitly begins, one `begin`
 * signal each (`feature/scopes.ts` `implicitStart`), and BPMN 2.0.2 §13.3.4 gives them no order, while each child's
 * tokens join the closure's queue in an order no input states (issue #81; P1 census, G1). Children that are the regions
 * of a block stop at the Parallel join closing it (`entryBlock`, #163).
 */
function implicitFanOut(reading: Reading, program: Program, element: Element): string | null {
  const scope = elementScope(element);
  if (scope === null) return null;
  const join = entryBlock(program, element)?.[0] ?? null;
  const paths = programEnteredChildren(program, scope[0].id).map((child) => checkedWalk(reading, program, stoppingAt(join), [toEnter(child)]));
  for (const [index, own] of paths.entries()) {
    const found = branchesAgainst(reading, program, join, own, paths.slice(index + 1));
    if (found !== null) return found;
  }
  return null;
}

/**
 * Whether `element` is an Inclusive join, which parks a token while a position may still reach an empty incoming flow
 * (`feature/flow.ts` `join`).
 */
function inclusiveJoin(element: Element): boolean {
  const gateway = elementGateway(element);
  if (gateway === null) return false;
  const routed = routing(gateway[1]);
  return routed.concurrent && routed.conditional !== null && gateway[1].incoming.length >= 2;
}

/**
 * The elements telling apart two parked occurrences of the join `element` that one closure may offer again: the Scope it
 * lies in, or at a called process's level a Call of it, when that holder may run twice at once, since it loops or is not
 * `solitary`. Two occurrences parked in one scope occurrence run one continuation twice, which no order changes.
 */
function joinHolders(reading: Reading, program: Program, element: Element): ElementId[] {
  const header = elementHeader(element);
  let around: readonly Element[];
  if (header.parent !== null) {
    const parent = programElement(program, header.parent);
    around = parent === null ? [] : [parent];
  } else {
    const process = programProcessOf(program, header);
    around = process === null ? [] : callers(program, process);
  }
  return around.filter((holder) => (elementEnvelope(holder)?.multiInstance ?? null) !== null || !solitary(reading, program, holder))
    .map((holder) => elementHeader(holder).id);
}

/**
 * Whether a quiescent closure may offer `element` beside an Inclusive join: another Inclusive join, or a Parallel join,
 * which under `orderInvariant` fires only when offered (`parksOnly` in `feature/flow.ts`).
 */
function offeredBeside(element: Element): boolean {
  if (inclusiveJoin(element)) return true;
  const gateway = elementGateway(element);
  if (gateway === null) return false;
  const routed = routing(gateway[1]);
  return routed.concurrent && routed.conditional === null && gateway[1].incoming.length >= 2;
}

/**
 * Under `BranchSchedule.OrderInvariant`, the continuation of an Inclusive join one quiescent closure may offer again may
 * not conflict with that of another join it may offer beside it (`offeredBeside`), nor two occurrences of one join that
 * two occurrences of its Scope or called process may park at once (`joinHolders`, `againstHolders`): `reoffer` in
 * `step/offer.ts` fires the first ready one in join-slot order (DC16), which no input states, and runs its continuation to
 * quiescence before it offers the next, so two joins Table 13.3 activates by one state run in an order no input states
 * (issue #81; P1 census, G4). A Parallel join counts because the Inclusive join may become ready with no arrival of its
 * own in the closure, when the unit that fills the Parallel join takes away the last position reaching its empty flows,
 * and then no split holds the two apart. Two Parallel joins are not held here: each fires in the closure of
 * its last arrival, whose fan-out pairs them. Any such pair counts, a conservative bound: whether both can be parked and
 * ready at once is the run's.
 */
function rejoinFanOut(reading: Reading, program: Program, element: Element): string | null {
  if (!inclusiveJoin(element)) return null;
  const id = elementHeader(element).id;
  const own = continuation(reading, program, element);
  const visit: Visit = { tag: VisitTag.Completes, element };
  return firstOf(program.elements.filter((other) => offeredBeside(other) && elementHeader(other).id !== id),
    (other) => conflict(program, own, continuation(reading, program, other))) ??
    againstHolders(program, joinHolders(reading, program, element), pathOf(reading, program, [visit]));
}

/**
 * The check of `mechanism` at `element`, one per mechanism that queues at an element. A split's branches are checked at
 * their flow (`concurrentBranches`) and a loop's instances at the loop (`admission-registry.ts` `loopInstances`), so at
 * an element they find nothing.
 */
function mechanismConflict(mechanism: QueuingMechanism, reading: Reading, program: Program, element: Element): string | null {
  switch (mechanism) {
    case QueuingMechanism.Split:
      return null;
    case QueuingMechanism.Instances:
      return null;
    case QueuingMechanism.Signalled:
      return signalFanOut(reading, program, element);
    case QueuingMechanism.Escalated:
      return escalationFanOut(reading, program, element);
    case QueuingMechanism.Writes:
      return writeFanOut(reading, program, element);
    case QueuingMechanism.Compensating:
      return compensationFanOut(reading, program, element);
    case QueuingMechanism.Entered:
      return implicitFanOut(reading, program, element);
    case QueuingMechanism.Armed:
      return armingFanOut(reading, program, element);
    case QueuingMechanism.Rejoined:
      return rejoinFanOut(reading, program, element);
  }
  return assertNever(mechanism);
}

/**
 * The fan-outs of one element's run or entry, the mechanisms queued at an element in `queuingMechanisms`' order, under
 * `BranchSchedule.OrderInvariant`.
 */
export function fanOutConflict(reading: Reading, program: Program, element: Element): string | null {
  switch (program.options.branchSchedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return null;
    case BranchSchedule.OrderInvariant:
      return firstOf(queuingMechanisms.filter((mechanism) => queuedAt(mechanism) === QueuingSite.Element),
        (mechanism) => mechanismConflict(mechanism, reading, program, element));
  }
  return assertNever(program.options.branchSchedule);
}

/**
 * What the instances of a looping element do in the closure that begins them, which
 * `concurrentInstances` (`admission/multi-instance.ts`) reads: `races` when one instance writes a name before it waits,
 * removes the body, or resumes what a sibling instance opens, there or after one broadcast resumes them all, since every
 * instance has the same closure and so meets its own, and `completes` when an instance may complete in either.
 */
export type InstanceClosure = Readonly<{ races: boolean; completes: boolean }>;

/**
 * A Sub-Process instance runs from its `enteredChildren` through every join, as every unit's walk does; a task instance
 * is its work, a Call's with what its entry begins in its called instance (`calledEntry`), which completes at once unless
 * it awaits a stimulus. `completes` over-approximates: a token reaching an
 * element that neither waits nor continues, ignoring that a sibling branch of a Parallel split may wait, which flows a
 * condition selects and whether a nested Call waits.
 */
export function instanceClosure(reading: Reading, program: Program, element: Element): InstanceClosure {
  const walk = (begun: readonly Visit[]): Closure => checkedWalk(reading, program, { stop: awaitsStimulus, ascends: false }, begun);
  const id = elementHeader(element).id;
  // An instance meets a sibling when it may remove the body, which holds them all, or act on what the sibling opens or
  // completes.
  const meetsSibling = (closure: Closure): boolean =>
    closure.withdraws.some((withdrawal) => mayRemove(program, withdrawal, id)) ||
    closure.resumes.some((resumedId) => closure.begun.includes(resumedId)) ||
    closure.compensates.some((subject) => closure.completed.includes(subject));
  const conflicts = (closure: Closure): boolean =>
    !closure.checked || races(closure.footprint, closure.footprint) || meetsSibling(closure);
  const scope = elementScope(element);
  if (scope !== null) {
    const closure = walk(programEnteredChildren(program, scope[0].id).map(toEnter));
    // A broadcast resumes every instance's subscription in one closure, which completes the idle instances in scope
    // order (`step.ts` `settle`), so an instance completing there meets the completion condition in an order no input
    // states.
    const woken = closure.wakes.length === 0 ? null : walk(closure.wakes);
    // A walk the checker did not accept may miss where an instance ends, so it counts as completing.
    const ends = (walked: Closure): boolean => !walked.checked || walked.ends;
    return { races: conflicts(closure) || (woken !== null && conflicts(woken)), completes: ends(closure) || (woken !== null && ends(woken)) };
  }
  if (awaitsStimulus(element)) return { races: false, completes: false };
  // The instance's run counts as every path counts a run (`contribution`), its unhandled Error's withdrawal included; a
  // Call instance's entry begins its called instance beside it (`calledEntry`).
  const run = contribution(reading, program, element);
  const beside = walk([...calledEntry(program, element), ...beyond(reading, program, element, true)]);
  return {
    races: !beside.checked || races(run.footprint, run.footprint) ||
      meetsSibling({ ...beside, withdraws: [...run.withdraws, ...beside.withdraws] }),
    completes: true,
  };
}

/**
 * Whether `subject` may complete twice in one closure, so that its records there have no order and their handlers run
 * together (COMPENSATION-SEMANTICS-SPEC I1 (d), DC15 (c)): it completes without waiting for an input and does not run
 * once along one token's path (`runsOnce`), or it is a Multi-Instance Sub-Process whose instances may complete in one
 * closure (`instanceClosure`).
 */
export function completesTwice(reading: Reading, program: Program, subject: Element): boolean {
  return (!awaitsStimulus(subject) && !runsOnce(reading, program, subject)) ||
    (elementScope(subject) !== null && (elementEnvelope(subject)?.multiInstance ?? null) !== null &&
      instanceClosure(reading, program, subject).completes);
}
