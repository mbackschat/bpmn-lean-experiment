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
  SignalNames,
  assertNever,
  definitionRefEquals,
  elementActivity,
  elementBeginsImplicitly,
  elementEnvelope,
  elementGateway,
  elementHeader,
  elementIsCompensationActivity,
  elementOutgoing,
  elementScope,
  elementStart,
  firstOf,
  programBoundary,
  programCalledProcessFor,
  programCaller,
  programChildren,
  programElement,
  programFramesElement,
  programInCalledProcess,
  programProcessOf,
  programSiblings,
  programStandingStart,
  programTarget,
  scopeKindStart,
  triggerView,
  type Element,
  type ElementId,
  type Flow,
  type FlowId,
  type Program,
  type SignalTrigger,
  type Subscription,
  workCall,
} from "../../il/types.js";
import { QueuingMechanism, QueuingSite, joined, queuedAt, queuingMechanisms, races, type NameSet } from "../../il/footprint.js";
import { flowReaches, programEnteredChildren } from "../../il/paths.js";
import {
  VisitTag,
  anchors,
  ancestors,
  beyond,
  broadcasts,
  calledEntry,
  calledLevel,
  calledStarts,
  callers,
  callersOf,
  catching,
  UseTag,
  chainOf,
  conditional,
  conditionalCatches,
  contribution,
  handler,
  handlersEnded,
  handlersOf,
  holdsInput,
  interruption,
  mayHold,
  mayRemove,
  onwardVisits,
  originsOf,
  queuedBeside,
  releasable,
  removal,
  removesChecked,
  runsThrough,
  signalsCaught,
  startingSubProcesses,
  subjectsOf,
  surelyRemoves,
  takesSubscription,
  thrownSignal,
  toComplete,
  toEnter,
  toRelease,
  visitKey,
  usesOf,
  writeWakes,
  type Closure,
  type Reading,
  type Use,
  type Visit,
  type Walk,
  type Withdrawal,
} from "./closure.js";
import { awaitsStimulus, begunInside, flowTargets, leaving, reaches, routing } from "../flow.js";
import { besideIn, crossJoin, entryBlock, sourceBlock } from "./level.js";
import { catchersChecked, checkedWalk } from "./check.js";

/**
 * A unit's walk to its next wait, passing every join (#162) except `join`, the Parallel join closing the block the unit
 * is a branch of or holds its resumption in two regions of (#163, `closingJoin`). It ascends into the completion of
 * every Scope and Call but `shared`, those enclosing both units compared (`enclosingAcross`), which complete only after
 * both: a unit may resume the last wait of a Scope that stood before the closure, which then completes beside the other.
 */
const stoppingAt = (join: ElementId | null, shared: readonly ElementId[]): Walk =>
  ({ stop: (element) => awaitsStimulus(element) || (join !== null && elementHeader(element).id === join), ascends: true,
    ascendsInto: (id) => !shared.includes(id) });

/**
 * Whether `use` and what `other` does to the same standing thing leave a different result in each order. The table, over
 * the subscriptions that hang on an element and an Activity's compensation records alike: a use conflicts with the
 * thing's opening, with its ending and, when either of the two takes it, with another use. Beginning an element opens
 * what hangs on it, and completing the Activity or Scope it hangs on ends it; completing an Activity opens its record, as
 * completing a Scope around it does, which hands the record up (BPMN 2.0.2 §13.5.5). Two openings, two endings and an
 * opening beside an ending never conflict, since neither unit acts on what the other leaves. A write against a
 * Conditional subscription's opening or ending is a race of names instead (`races`, `closureWalk`), since the condition
 * still holds for a subscription that opens after the write. The ending by removal is `interferes`'.
 */
function contends(program: Program, use: Use, other: Closure): boolean {
  const records = use.tag === UseTag.Compensates;
  if (other.uses.some((found) => (found.tag === UseTag.Compensates) === records && found.id === use.id && (found.takes || use.takes))) return true;
  switch (use.tag) {
    case UseTag.Signals: {
      const held = programElement(program, use.id);
      return other.begun.includes(use.id) || (held !== null && elementEnvelope(held) !== null && other.completed.includes(use.id));
    }
    case UseTag.Writes:
      return false;
    case UseTag.Compensates:
      return other.completed.some((id) => id === use.id || encompasses(program, id, use.id));
  }
  return assertNever(use.tag);
}

/**
 * Whether a broadcast of `thrown` surely resumes an open subscription to `caught`, where `sameSignal` asks whether it may:
 * both name one `signalRef`. Two Signals that name none, or whose name an expression states (`SignalNames.Addresses`),
 * may be one Signal or two.
 */
function surelyHeard(program: Program, thrown: SignalTrigger, caught: SignalTrigger): boolean {
  switch (program.options.signalNames) {
    case SignalNames.Identifier: {
      const [ref, other] = [thrown.signalRef, caught.signalRef];
      return ref !== null && other !== null && ref.namespace === other.namespace && ref.localName === other.localName;
    }
    case SignalNames.Addresses:
      return false;
  }
  return assertNever(program.options.signalNames);
}

/**
 * What a broadcast of `signal` leaves standing no longer: the catch, its Event-Based Gateway or the interrupted host of
 * every subscription in the program that surely hears it (`surelyHeard`), called instances included, since the broadcast
 * resumes them all before any token moves (BPMN 2.0.2 §10.5.1). An Event Sub-Process start leaves the Scope it hangs on
 * standing, and a boundary that does not interrupt its host.
 */
function takenBy(reading: Reading, program: Program, signal: SignalTrigger | null): ReadonlySet<ElementId> {
  if (signal === null) return new Set();
  const heard = (subscription: Subscription): boolean => {
    const caught = triggerView(subscription.trigger).signal;
    return caught !== null && surelyHeard(program, signal, caught);
  };
  return new Set(program.elements.flatMap((element) => catching(heard, element))
    .filter((visit) => visit.tag !== VisitTag.Enters && takesSubscription(reading, visit)).flatMap((visit) => anchors(program, visit)));
}

/**
 * `unit`, which a broadcast starts that took `taken` (`takenBy`): a later throw of the unit takes one of those only where a
 * unit of this closure opened it again, which is that unit's own conflict with the throw (`contends`), so against another
 * throw the use takes nothing.
 */
const startedBy = (taken: ReadonlySet<ElementId>, unit: Closure): Closure =>
  ({ ...unit, uses: unit.uses.map((use) => use.tag !== UseTag.Compensates && taken.has(use.id) ? { ...use, takes: false } : use) });

/**
 * Whether `root`'s interior, across Call boundaries, holds `id`, or `removesChecked` cannot settle it: where the elements
 * are declared, which the handlers a throw in `root` begins elsewhere (`mayRemove`) do not change.
 */
const encompasses = (program: Program, root: ElementId, id: ElementId): boolean =>
  removesChecked(program, { source: root, root, inclusive: false, everything: false }, id) ?? true;

/**
 * Whether `own` acts on work of `other` or on a thing both act on, so their order decides what is left: it removes a
 * region holding an element `other` begins or completes outside the called instances its own Calls start (`exposed`) or a standing
 * thing `other` uses, or ends a compensation handler that may hold one (`handlersEnded`), or uses a standing thing
 * `other` opens, ends or takes (`contends`). A removal that ends a Conditional subscription against `other`'s write is a
 * race, not this (`closureWalk`).
 */
function interferes(reading: Reading, program: Program, own: Closure, other: Closure): boolean {
  return own.withdraws.some((withdrawal) => {
    const handlers = handlersEnded(reading, program, withdrawal);
    return other.exposed.some((id) => mayRemove(program, withdrawal, handlers, id)) ||
      other.uses.some((use) => mayRemove(program, withdrawal, handlers, use.id));
  }) || own.uses.some((use) => contends(program, use, other));
}

/**
 * What two closures that may run in either order would answer differently: a name one writes and the other reads or
 * writes, opening or ending a Conditional subscription counting as reading its condition's names (`closureWalk`;
 * `flow.concurrentWrite`), or work one acts on that the other begins or completes (`flow.concurrentInterference`). A
 * closure the checker did not accept (`checkedWalk`) may hold work its walk missed, so it counts as interfering.
 */
function conflict(reading: Reading, program: Program, own: Closure, other: Closure): string | null {
  if (!own.checked || !other.checked) return "flow.concurrentInterference";
  if (races(own.footprint, other.footprint)) return "flow.concurrentWrite";
  return interferes(reading, program, own, other) || interferes(reading, program, other, own) ? "flow.concurrentInterference" : null;
}

/**
 * The first conflict (`conflict`) of `own` with one of `others`, branches one closure begins together, in that closure
 * or in the one a later Signal broadcast starts by resuming a subscription each left open, which it resumes in the order
 * this closure opened them; both as `walk` goes, which stops at the join closing the block they are the branches of.
 */
function branchesAgainst(reading: Reading, program: Program, walk: Walk, own: Closure, others: readonly Closure[]): string | null {
  const found = firstOf(others, (other) => conflict(reading, program, own, other));
  if (found !== null || own.wakes.length === 0) return found;
  return firstOf(others, (other) => firstOf(broadcasts(program, [...own.wakes, ...other.wakes]), ([signal, batch]) => {
    const [ours, theirs] = [own.wakes.filter((visit) => batch.includes(visit)), other.wakes.filter((visit) => batch.includes(visit))];
    if (ours.length === 0 || theirs.length === 0) return null;
    const taken = takenBy(reading, program, signal);
    const wake = (visits: readonly Visit[]): Closure => startedBy(taken, checkedWalk(reading, program, walk, visits));
    return conflict(reading, program, wake(ours), wake(theirs));
  }));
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
      const origin = source ?? programBoundary(program, flow.source)?.[0] ?? null;
      const walk = stoppingAt(sourceBlock(program, flow.source)?.[0] ?? null, sharedBy(program, origin, origin));
      const mayWait = heldBeside(reading, program, flow.source);
      const branch = (start: FlowId): Closure => checkedWalk(reading, program, { ...walk, mayWait }, flowTargets(program, [start]).map(toEnter));
      return branchesAgainst(reading, program, walk, branch(flow.id), leaving(program, flow.source).filter((other) => other !== flow.id).map(branch));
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
 * The Scopes and Calls enclosing both `left` and `right` (`enclosingAcross`), which complete only after everything in
 * them, so after a unit that starts at either. None where an element is unknown or a set is not closed, so that a walk
 * ascends further rather than miss a completion.
 */
function sharedBy(program: Program, left: Element | null, right: Element | null): ElementId[] {
  const enclosing = (element: Element | null): ElementId[] => element === null ? [] : enclosingAcross(program, element) ?? [];
  const other = enclosing(right);
  return enclosing(left).filter((id) => other.includes(id));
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
 * process.
 */
function heldBeside(reading: Reading, program: Program, source: ElementId): (element: Element) => boolean {
  const origin = programElement(program, source) ?? programBoundary(program, source)?.[0] ?? null;
  if (origin === null) return () => true;
  const around = (element: Element): Element[] => [element, ...ancestors(program, elementHeader(element).parent)].reverse();
  const id = (element: Element | undefined): ElementId | null => element === undefined ? null : elementHeader(element).id;
  const outer = around(origin);
  const levels = new Map<ElementId, (other: Element) => boolean>();
  return (element) => {
    const inner = around(element);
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
 * Whether one occurrence of a path meets another in occurrences of `holder` of their own: it may remove the holder, or
 * act on a standing thing as the other does (`contends`), but for the records in the holder, each occurrence's own.
 */
const meetsSibling = (reading: Reading, program: Program, holder: ElementId, path: Closure): boolean =>
  path.withdraws.some((withdrawal) => mayRemove(program, withdrawal, handlersEnded(reading, program, withdrawal), holder)) ||
  path.uses.some((use) => !(use.tag === UseTag.Compensates && encompasses(program, holder, use.id)) && contends(program, use, path));

/**
 * A path against a second occurrence of itself that the elements `held` tell apart: one occurrence's path may not write
 * a name, nor remove an element holding the other occurrence, nor meet it at a standing thing where a holder is `twice`
 * open at once (`meetsSibling`).
 */
function againstHolders(reading: Reading, program: Program, held: readonly ElementId[], twice: (id: ElementId) => boolean, wake: Closure): string | null {
  if (held.length === 0) return null;
  if (!wake.checked) return "flow.concurrentInterference";
  if (races(wake.footprint, wake.footprint)) return "flow.concurrentWrite";
  return wake.withdraws.some((withdrawal) => {
    const handlers = handlersEnded(reading, program, withdrawal);
    return held.some((id) => mayRemove(program, withdrawal, handlers, id));
  }) ||
    held.some((id) => twice(id) && meetsSibling(reading, program, id, wake))
    ? "flow.concurrentInterference"
    : null;
}

/**
 * Whether two tokens may arrive at `element` within one occurrence of its level, each beginning an occurrence while the
 * other may still be open: two flows of one split lead to it, a boundary that does not interrupt, and so may fire beside
 * its host and again, leads to it, a boundary leads to it along two flows, or two of the level's starts or implicitly
 * begun children do (`reaches`, through Activities and boundary flows). One token reaches an element again only after
 * the occurrence it left completed, so a loop without a split adds none. With `joined`, neither does a split or an entry
 * whose block a Parallel join closes (`sourceBlock`, `entryBlock`): each region holds one token and the join emits one.
 */
function arrivesTwice(program: Program, element: Element, joined = false): boolean {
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
    programCaller(program, elementHeader(holder)), work).some((process) => callers(program, process).length >= 2);
}

/** Whether the Scope or Call `id` may be open twice at once (`heldTwice`). */
const openTwice = (reading: Reading, program: Program) => (id: ElementId): boolean => {
  const holder = programElement(program, id);
  return holder !== null && heldTwice(reading, program, holder);
};

/**
 * A resumption against itself, when its subscription may be open twice at once (`holders`, `againstHolders`), along a
 * path that ascends into the completion of every Scope and Call but those that hold both occurrences (`sharedBy`,
 * `heldTwice`, #194): a holder of one may complete in this closure beside the other occurrence's, while one holding both
 * completes only after both. Two tokens that wait at one anchor in one occurrence of its level (`arrivesTwice`) run one
 * path twice with nothing to tell them apart, so it is held against itself as a pair (`conflict`): what one writes, the
 * other may read before or after. A looping Activity's boundary hangs on its body and a Scope's Event Sub-Process start
 * on the Scope, so only a catch and a host that runs no loop wait twice there. A release resumes an occurrence, not a
 * subscription, so two held occurrences of one element may stand together too (`heldAgain`).
 */
function againstItself(reading: Reading, program: Program, visit: Visit, taken: ReadonlySet<ElementId>): string | null {
  const anchor = anchorOf(program, visit);
  const apart = openTwice(reading, program);
  const shared = sharedBy(program, anchor, anchor).filter((id) => !apart(id));
  const wake = startedBy(taken, checkedWalk(reading, program, stoppingAt(null, shared), [visit]));
  const together = (anchor !== null && visit.tag !== VisitTag.Enters && arrivesTwice(program, anchor, true)) ||
    (visit.tag === VisitTag.Released && heldAgain(reading, program, visit.element));
  return (together ? conflict(reading, program, wake, wake) : null) ?? againstHolders(reading, program, holders(reading, program, visit), apart, wake);
}

/** The walk of a resumption's or catcher's path, stopping where it waits and passing every join, beside a unit from `other`. */
const pathOf = (reading: Reading, program: Program, visit: Visit, other: Element | null, join: ElementId | null = null): Closure =>
  checkedWalk(reading, program, stoppingAt(join, sharedBy(program, anchorOf(program, visit), other)), [visit]);

/**
 * Two resumptions against each other, of the broadcast that took `taken` or of one write, which takes nothing: their paths
 * stop at the join closing a block that holds them apart (`joinBetween`, #163).
 */
function pairConflict(reading: Reading, program: Program, left: Visit, right: Visit, taken: ReadonlySet<ElementId>): string | null {
  const join = joinBetween(program, left, right);
  const path = (visit: Visit, other: Visit): Closure =>
    startedBy(taken, pathOf(reading, program, visit, anchorOf(program, other), join));
  return conflict(reading, program, path(left, right), path(right, left));
}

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
 * its thrower's continuation and the resumption of every Signal subscription it may resume (`signalsCaught`), which the
 * closure runs in arming order, an order no input states (BPMN 2.0.2 §10.5.1 lets one Signal reach every catcher; issue
 * #81). A resumption whose first visit removes the thrower (`preempts`) is not held against the continuation: that
 * removal is a queued signal, which runs before any token the thrower's completion emits, whatever the schedule. A
 * resumption that cannot be open while the thrower runs (`closedAt`) is dropped, and one whose subscription may be open
 * twice at once is held against itself (`againstItself`), ascending into the holders that may keep its two occurrences
 * apart. A resumption is compared with the continuation, and two resumptions pairwise, along paths that ascend into the
 * completions of the Scopes and Calls not enclosing both (`enclosingAcross`, `Walk.ascendsInto`): one that holds only
 * one of them may complete in this closure, its completion running beside the other, while one enclosing both completes
 * only after both, so an ascent stops below the least Scope or Call the pair shares, and their shared completion is not
 * held against itself. Two resumptions anchored in distinct regions of a block stop at the join closing it
 * (`joinBetween`, #163). Two resumptions of which one withdraws the other's boundary (`withdrawsHostBoundary`) run in
 * arming order, which decides whether that boundary fires, so the throw refuses with `flow.concurrentInterference`; so
 * it does where the elements around the thrower or a resumption are not settled (`enclosingAcross`).
 */
function signalFanOut(reading: Reading, program: Program, element: Element): string | null {
  const wakes = signalsCaught(program, element).filter((visit) => !closedAt(reading, program, element, visit));
  if (wakes.length === 0) return null;
  const settled = (around: Element | null): boolean => around === null || enclosingAcross(program, around) !== null;
  if (![element, ...wakes.map((visit) => anchorOf(program, visit))].every(settled)) return "flow.concurrentInterference";
  const taken = takenBy(reading, program, thrownSignal(element));
  const own = startedBy(taken, continuation(reading, program, element));
  const pairs = (visits: readonly Visit[]): string | null => {
    for (const [index, visit] of visits.entries()) {
      for (const other of visits.slice(index + 1)) {
        if (withdrawsHostBoundary(reading, program, visit, other) || withdrawsHostBoundary(reading, program, other, visit)) {
          return "flow.concurrentInterference";
        }
        const found = pairConflict(reading, program, visit, other, taken);
        if (found !== null) return found;
      }
    }
    return null;
  };
  return firstOf(wakes.filter((visit) => !preempts(reading, program, visit, element)), (visit) => conflict(reading, program, own, startedBy(taken, pathOf(reading, program, visit, element)))) ??
    pairs(wakes) ?? firstOf(wakes, (visit) => againstItself(reading, program, visit, taken));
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
  if (beside.length === 0) return null;
  const own = continuation(reading, program, element);
  return firstOf(beside, (visit) => conflict(reading, program, own, pathOf(reading, program, visit, element)));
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
 * Whether `second` fires nothing after `first`, whose first visit removes its anchor or withdraws its boundary
 * (`withdrawsHostBoundary`).
 */
function prevents(reading: Reading, program: Program, first: Visit, second: Visit): boolean {
  const anchor = anchorOf(program, second);
  return (anchor !== null && firstWithdrawals(reading, program, first).some((withdrawal) =>
    surelyRemoves(program, withdrawal, elementHeader(anchor).id))) || withdrawsHostBoundary(reading, program, first, second);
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
 * (`excludes`), or both are arms of one Event-Based Gateway.
 */
function contested(reading: Reading, program: Program, left: Visit, right: Visit): boolean {
  const rightAnchors = anchors(program, right);
  return excludes(reading, program, left, right) || excludes(reading, program, right, left) ||
    anchors(program, left).some((id) => {
    const gateway = rightAnchors.includes(id) ? programElement(program, id) : null;
    const payload = gateway === null ? null : elementGateway(gateway);
    return payload !== null && routing(payload[1]).waits;
  });
}

/**
 * What the arming on entering `element` evaluates, and what that entry begins beside it. The arming's Conditional
 * resumptions: the element's Conditional boundaries and the Conditional Event Sub-Process starts of the level its entry
 * opens, a Scope's children or a Call's called processes' (`feature/subscriptions.ts` `evaluateBegun`, which evaluates both as
 * one), or for a start Event of the root process the root's own starts (`step/begin.ts` `startEntry`). What the entry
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
 * What an input's begin of the start Event `start` enters: the start and the Conditional resumptions its entry arms
 * (`armedOn`), at a start of the root process the root level's Conditional Event Sub-Process starts, which the
 * instance's start evaluates before the start begins (`step/root.ts` `beginRoot`, `step/begin.ts` `startEntry`, R-69),
 * an interrupting one leaving the start unbegun. A called process's start arms none: its Call's entry arms them
 * (`calledEntry`). The walk's own `entering` leaves the root level out, since `armingFanOut` holds those firings against
 * the start's walk; a closure an input begins at the start walks from here.
 */
export function startEntered(program: Program, start: Element): Visit[] {
  return [toEnter(start), ...armedOn(program, start)[0]];
}

/**
 * Under `BranchSchedule.OrderInvariant`, the Conditional items one arming finds true may not conflict with the work the
 * entry that armed them begins (`armedOn`), nor with each other: `feature/subscriptions.ts` `evaluateBegun` queues their
 * firings after the entry's `begin` signals, each contest at its first member's place in evaluation order, so the
 * firings' tokens and the entry's join one queue in an order no input states (BPMN 2.0.2 §13.4.4 gives simultaneous
 * triggers no order; issue #81; P1 census, G2). A boundary lies outside the element, so its firing is held against the
 * element's whole run, its completion and what follows it in its Scope included, which ends only after both; a start in
 * the level the entry opens against what begins there. A firing whose first visit removes every element the entry begins
 * (`firstWithdrawals`), an interrupting boundary of the Scope or an interrupting Event Sub-Process start in it, is not
 * held against the entry: that removal is a queued signal, which runs before any token the entry emits, as is an
 * interrupting boundary of an element whose entry begins nothing. Of two firings that
 * are one contest (`contested`) one path alone goes on. Two firings anchored in distinct regions of a block
 * stop at the join closing it (`joinBetween`, #163).
 *
 * A root start whose `asyncBefore` stands its job (`programStandingStart`, R-37) arms its level's Conditional starts when
 * the instance starts and first evaluates them when the job runs (`step/begin.ts` `openInstance`). An unevaluated item
 * records no value, so until then a write of any name fires it where its condition holds, not only one its condition
 * reads, which is all `mayMakeTrue` holds against the writer's continuation; such a start is refused, a
 * forward-compatible restriction.
 */
function armingFanOut(reading: Reading, program: Program, element: Element): string | null {
  const [fired, begun] = armedOn(program, element);
  if (fired.length > 0 && programStandingStart(program, elementHeader(element).id) !== null) return "flow.concurrentInterference";
  const enclosing = sharedBy(program, element, element);
  const { id } = elementHeader(element);
  const clears = (visit: Visit): boolean => firstWithdrawals(reading, program, visit).some((withdrawal) =>
    (begun.length > 0 ? begun.map((child) => elementHeader(child).id) : [id]).every((child) => surelyRemoves(program, withdrawal, child)));
  const finishes = runsThrough(reading, element) || (begun.length === 0 && !awaitsStimulus(element));
  const run = checkedWalk(reading, program, stoppingAt(null, enclosing),
    [...begun.map(toEnter), ...(finishes ? [{ tag: VisitTag.Completes, element } as const] : [])]);
  const inner = (): Closure => checkedWalk(reading, program, stoppingAt(null, [id, ...enclosing]), begun.map(toEnter));
  const found = firstOf(fired.filter((visit) => !clears(visit)), (visit) => visit.tag === VisitTag.Fires
    ? conflict(reading, program, pathOf(reading, program, visit, element), run)
    : conflict(reading, program, pathOf(reading, program, visit, begun[0] ?? element), inner()));
  if (found !== null) return found;
  for (const [index, visit] of fired.entries()) {
    const found = firstOf(fired.slice(index + 1).filter((other) => !contested(reading, program, visit, other)),
      (other) => pairConflict(reading, program, visit, other, new Set()));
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
    !(elementEnvelope(element)?.multiInstance != null && holdsInput(element));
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

/** Whether `element` is a compensation handler whose one subject leaves at most one record (`recordsOnce`), so it begins once. */
const handlesOnce = (reading: Reading, program: Program, element: Element): boolean => {
  const subjects = handler(reading, element) ? handledSubjects(program, element) : [];
  return subjects.length === 1 && recordsOnce(reading, program, subjects[0]!);
};

/**
 * Whether two held occurrences of `element` may stand in one occurrence of its level though no two tokens reach it: a
 * compensation handler, begun once per record, unless it `handlesOnce`, or an Event Sub-Process that does not interrupt,
 * begun at each firing of its start. A Timer that fires once leaves one, which this does not tell apart: a conservative
 * restriction, since no invariant says how often a start fired.
 */
function heldAgain(reading: Reading, program: Program, element: Element): boolean {
  if (handler(reading, element)) return !handlesOnce(reading, program, element);
  const scope = elementScope(element);
  return scope !== null && scopeKindStart(scope[1].kind) !== null && !reading.interrupts(element);
}

/**
 * What runs after `element` completes in its closure: what the completion queues by signal (`queuedBeside`) and the tokens
 * of its own way on, or with `signals` the former alone; a loop's tokens leave it only once its finish, a signal, has run,
 * so they follow either way. A compensation handler has no flow, so what follows it is its trigger's continuation and
 * fellow handlers. Its trigger begins it once per record, so the walk neither runs it again nor completes it when its one
 * subject leaves at most one record (`handlesOnce`).
 */
function resumption(reading: Reading, program: Program, element: Element, signals: boolean): Closure {
  const { id } = elementHeader(element);
  const once = handlesOnce(reading, program, element);
  const walk: Walk = once
    ? { stop: (other) => elementHeader(other).id === id || awaitsStimulus(other), ascends: true, ascendsInto: (into) => into !== id }
    : { stop: awaitsStimulus, ascends: true };
  const tokens = signals && elementEnvelope(element)?.multiInstance == null ? [] : onwardVisits(reading, program, walk, element);
  return checkedWalk(reading, program, walk, [...tokens, ...queuedBeside(reading, program, element)]);
}

/**
 * Whether `visit` fires a boundary of the looping `element` that leaves it standing. An instance's writes are offered
 * while its body stands (`step.ts` `continueAfter`), so they may fire it, and the last instance queues the body's
 * finish in the same step, whose completion of the body disarms the boundary, so a firing that runs after it does
 * nothing. Any other Activity has left before its writes are offered, and a write inside an instance fires before the
 * token that ends the instance moves. A static bound over every name the element writes: the loop's output collection,
 * written after the finish disarmed the boundary, and an instance whose finish waits for its `asyncAfter` job cannot
 * race, and count.
 */
function disarmedByFinish(element: Element, visit: Visit): boolean {
  if (visit.tag !== VisitTag.Fires) return false;
  const envelope = elementEnvelope(element);
  return (envelope?.multiInstance ?? null) !== null && !visit.boundary.interrupting &&
    (envelope?.boundaries ?? []).some((attached) => attached.id === visit.boundary.id);
}

/**
 * Under `BranchSchedule.OrderInvariant`, a write's Conditional firings may not conflict with the writer's continuation
 * nor with each other: `feature/subscriptions/conditions.ts` `offerWrites` queues the firings of the items one write
 * makes true after the writer's completion, each contest at its first member's place in evaluation order, an order no
 * input states (issue #81, review change 2). A writer is an element whose run writes, or a boundary whose firing
 * writes; what runs after it (`resumption`) is held against each resumption its write may make true (`mayMakeTrue`),
 * one whose first visit removes it (`preempts`) against what it queues by signal alone; a loop's own boundary its write
 * may fire without interrupting it is refused, since the loop's finish disarms it (`disarmedByFinish`); an Event Sub-Process writes
 * its start's outputs as it begins, so its entered children are held against them too. The Conditional resumptions
 * `element` holds are held against every other one, whatever their reads: one write signal may write several names, a
 * variable command's or a completion's outputs, and fire every Conditional reading any of them in one batch (#211);
 * unless they are one contest (`contested`), of which one path alone goes on, two anchored in distinct regions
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
      .map((visit) => [visit, pathOf(reading, program, visit, element)] as const);
  const written = contribution(reading, program, element).footprint.writes;
  const scope = elementScope(element);
  const inside = scope !== null && scopeKindStart(scope[1].kind) !== null ? begunInside(program, element).map(toEnter) : [];
  const own = (): string | null => {
    if (written.names.length === 0 && !written.all) return null;
    const next = resumption(reading, program, element, false);
    const signals = resumption(reading, program, element, true);
    const begun = checkedWalk(reading, program, stoppingAt(null, [elementHeader(element).id, ...sharedBy(program, element, element)]), inside);
    return firstOf(resumed(written), ([visit, wake]) => {
      if (disarmedByFinish(element, visit)) return "flow.concurrentInterference";
      if (preempts(reading, program, visit, element)) return conflict(reading, program, signals, wake);
      return conflict(reading, program, next, wake) ?? conflict(reading, program, begun, wake);
    });
  };
  const fired = (): string | null => firstOf(elementEnvelope(element)?.boundaries ?? [], (attached) => {
    const names = reading.fires(attached);
    if (names.length === 0) return null;
    const next = checkedWalk(reading, program, { stop: awaitsStimulus, ascends: true }, flowTargets(program, attached.outgoing).map(toEnter));
    return firstOf(resumed({ names, all: false }), ([, wake]) => conflict(reading, program, next, wake));
  });
  const together = (left: Visit) => (right: Visit): boolean =>
    visitKey(left) !== visitKey(right) && !contested(reading, program, left, right);
  const owned = [...catching(conditional, element), ...(mayHold(program, element) ? [toRelease(element)] : [])];
  const wakes = [...conditionalCatches(program), ...releasable(program)];
  const rivals = (): string | null => firstOf(owned, (visit) => againstItself(reading, program, visit, new Set()) ??
    firstOf(wakes.filter((other) => together(visit)(other) && !pendingApart(reading, program, visit, other)),
      (other) => pairConflict(reading, program, visit, other, new Set())));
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
 * an Event Sub-Process handler, whose one subject `subjectsOf` lists twice, is not. The records its subject kept stand in
 * the context of the one run that begins it (`feature/compensation.ts` `beginHandler`), so no other handler finds them.
 */
function compensationFanOut(reading: Reading, program: Program, element: Element): string | null {
  if (!reading.compensates(element)) return null;
  const unit = (handlerElement: Element): Closure => {
    const id = elementHeader(handlerElement).id;
    const begun = checkedWalk(reading, program, stoppingAt(id, [id, ...sharedBy(program, handlerElement, handlerElement)]), [toEnter(handlerElement)]);
    if (awaitsStimulus(handlerElement)) return begun;
    const run = contribution(reading, program, handlerElement);
    const all = joined(begun.footprint, run.footprint);
    const completed = [id, ...begun.completed];
    const kept = (use: Use): boolean => use.tag === UseTag.Compensates && subjectsOf(program, handlerElement).some((subject) => encompasses(program, subject, use.id));
    return { ...begun, footprint: all, withdraws: [...run.withdraws, ...begun.withdraws], completed, uses: usesOf(reading, program, completed, all.writes).filter((use) => !kept(use)) };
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
      (other) => conflict(reading, program, unit(handlerElement), unit(other)));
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
  const walk = stoppingAt(entryBlock(program, element)?.[0] ?? null, [scope[0].id, ...sharedBy(program, element, element)]);
  const paths = programEnteredChildren(program, scope[0].id).map((child) => checkedWalk(reading, program, walk, [toEnter(child)]));
  for (const [index, own] of paths.entries()) {
    const found = branchesAgainst(reading, program, walk, own, paths.slice(index + 1));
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
 * two occurrences of its Scope or called process may park at once (`joinHolders`, `againstHolders`): the joins ready at
 * one rest fire in one round (`readyJoins` in `step/offer.ts`, DC16), so the continuations of two joins Table 13.3
 * activates by one state are enabled together and run in an order no input states (issue #81; P1 census, G4). A
 * Parallel join counts because the Inclusive join may become ready with no arrival of its own in the closure, when the
 * unit that fills the Parallel join takes away the last position reaching its empty flows, and then no split holds the
 * two apart. Two Parallel joins are not held here: each fires in the closure of its last arrival, whose fan-out pairs
 * them. Any such pair counts, a conservative bound: whether both can be parked and ready at once is the run's.
 */
function rejoinFanOut(reading: Reading, program: Program, element: Element): string | null {
  if (!inclusiveJoin(element)) return null;
  const id = elementHeader(element).id;
  const own = continuation(reading, program, element);
  return firstOf(program.elements.filter((other) => offeredBeside(other) && elementHeader(other).id !== id),
    (other) => conflict(reading, program, own, continuation(reading, program, other))) ??
    againstHolders(reading, program, joinHolders(reading, program, element), openTwice(reading, program), pathOf(reading, program, toComplete(element), element));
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
 * removes the body, or acts on a standing thing a sibling instance acts on (`meetsSibling`), there or after one broadcast
 * resumes them all, since every instance has the same closure and so meets its own, and `completes` when an instance may
 * complete in either.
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
  const id = elementHeader(element).id;
  const walk = (begun: readonly Visit[]): Closure => checkedWalk(reading, program, stoppingAt(null, [id, ...sharedBy(program, element, element)]), begun);
  const conflicts = (closure: Closure): boolean =>
    !closure.checked || races(closure.footprint, closure.footprint) || meetsSibling(reading, program, id, closure);
  const scope = elementScope(element);
  if (scope !== null) {
    const closure = walk(programEnteredChildren(program, scope[0].id).map(toEnter));
    // A broadcast resumes every instance's subscription in one closure, which completes the idle instances in scope
    // order (`step.ts` `settle`), so an instance completing there meets the completion condition in an order no input
    // states.
    const woken = broadcasts(program, closure.wakes).map(([signal, batch]) => startedBy(takenBy(reading, program, signal), walk(batch)));
    // A walk the checker did not accept may miss where an instance ends, so it counts as completing.
    const ends = (walked: Closure): boolean => !walked.checked || walked.ends;
    return { races: [closure, ...woken].some(conflicts), completes: [closure, ...woken].some(ends) };
  }
  if (awaitsStimulus(element)) return { races: false, completes: false };
  // The instance's run counts as every path counts a run (`contribution`), its unhandled Error's withdrawal included; a
  // Call instance's entry begins its called instance beside it (`calledEntry`).
  const run = contribution(reading, program, element);
  const beside = walk([...calledEntry(program, element), ...beyond(reading, program, element, true)]);
  return {
    races: !beside.checked || races(run.footprint, run.footprint) ||
      meetsSibling(reading, program, id, { ...beside, withdraws: [...run.withdraws, ...beside.withdraws] }),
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

/**
 * Lean's `heldFrame`: whether `element` frames its occurrences (`programFramesElement`, only under
 * `LocalValues.ActivityLocals`) or begins carrying a raise's unoffered writes (`carries`), and may hold (`mayHold`), which
 * admission refuses (`flow.heldFrame`, R-49, CIB-EXT-0028), since a held occurrence would stand without its frame and
 * keeps no carried write (CIB-LIM-0013: CIB performs no Data Association).
 */
export function heldFrame(program: Program, element: Element, carries: boolean): string | null {
  return (programFramesElement(program, element) || carries) && mayHold(program, element) ? "flow.heldFrame" : null;
}
