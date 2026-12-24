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
  elementActivity,
  elementEnvelope,
  elementGateway,
  elementHeader,
  elementIncoming,
  elementIsCompensationActivity,
  elementScope,
  elementStart,
  firstOf,
  programBoundary,
  programChildren,
  programElement,
  programFramesElement,
  programInCalledProcess,
  programProcessOf,
  programSiblings,
  programStandingStart,
  scopeKindStart,
  triggerView,
  workCall,
  type Element,
  type ElementId,
  type Flow,
  type FlowId,
  type Program,
  type SignalTrigger,
  type Subscription,
} from "../../il/types.js";
import { QueuingMechanism, QueuingSite, joined, queuedAt, queuingMechanisms, races, type NameSet } from "../../il/footprint.js";
import { flowReaches, programEnteredChildren, structurallyBefore } from "../../il/paths.js";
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
  catching,
  UseTag,
  after,
  conditional,
  conditionalCatches,
  contribution,
  handlersEnded,
  handlersOf,
  mayHold,
  mayRemove,
  onwardVisits,
  queuedBeside,
  releasable,
  removesChecked,
  runsThrough,
  signalled,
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
} from "./closure.js";
import { awaitsStimulus, begunInside, continuing, flowTargets, leaving, reaches, routing } from "../flow.js";
import { besideIn, crossJoin, entryBlock, sourceBlock } from "./level.js";
import { catchersChecked, checkedWalk } from "./check.js";
import {
  anchorOf,
  arrivesTwice,
  closedAt,
  contested,
  enclosingAcross,
  firstWithdrawals,
  handlesOnce,
  heldAgain,
  heldBeside,
  holders,
  holdsWriter,
  jointly,
  lasting,
  openTwice,
  pendingApart,
  preempts,
  runsOnce,
  sharedBy,
  solitary,
  withdrawsHostBoundary,
} from "./occurrences.js";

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
 * Whether a walk may have gone on in another occurrence of what holds its first visit: it resumed a subscription by a Signal
 * or a write, or released a held occurrence, any of which may stand anywhere in the instance. Everything else a walk takes
 * lies in the occurrences around its first visit or in ones it began.
 */
const wanders = (closure: Closure): boolean =>
  closure.uses.some((use) => use.tag !== UseTag.Compensates) || closure.taken.some(([visit]) => visit.tag === VisitTag.Released);

/**
 * The walk of a unit that one occurrence of each holder it shares with the unit beside it holds where it starts, and of those
 * holders the ones that hold it whatever else is open (`lasting`).
 */
type Holding = Readonly<{ walk: Walk; sure: readonly ElementId[] }>;

/** The holding of what `element` begins below `shared`, up to the join `join` closing its block (`stoppingAt`). */
const holding = (reading: Reading, program: Program, element: Element | null, shared: readonly ElementId[], join: ElementId | null = null): Holding =>
  ({ walk: stoppingAt(join, shared), sure: lasting(reading, program, element, shared) });

/**
 * A unit's walk from `begun` below the holders it shares. One that wanders (`wanders`), or whose unit had `wandered` before,
 * may complete another occurrence of a holder, which does not wait for the unit beside it, so it stops below the sure ones
 * alone.
 */
function heldWalk(reading: Reading, program: Program, unit: Holding, begun: readonly Visit[], wandered = false): Closure {
  const found = checkedWalk(reading, program, unit.walk, begun);
  return wandered || wanders(found)
    ? checkedWalk(reading, program, { ...unit.walk, ascendsInto: (id) => !unit.sure.includes(id) }, begun)
    : found;
}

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
 * this closure opened them; both as `unit` goes, which stops at the join closing the block they are the branches of.
 */
function branchesAgainst(reading: Reading, program: Program, unit: Holding, own: Closure, others: readonly Closure[]): string | null {
  const found = firstOf(others, (other) => conflict(reading, program, own, other));
  if (found !== null || own.wakes.length === 0) return found;
  return firstOf(others, (other) => firstOf(broadcasts(program, [...own.wakes, ...other.wakes]), ([signal, batch]) => {
    const [ours, theirs] = [own.wakes.filter((visit) => batch.includes(visit)), other.wakes.filter((visit) => batch.includes(visit))];
    if (ours.length === 0 || theirs.length === 0) return null;
    const taken = takenBy(reading, program, signal);
    const wake = (path: Closure, visits: readonly Visit[]): Closure => startedBy(taken, heldWalk(reading, program, unit, visits, wanders(path)));
    return conflict(reading, program, wake(own, ours), wake(other, theirs));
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
      const unit = holding(reading, program, origin, sharedBy(program, origin, origin), sourceBlock(program, flow.source)?.[0] ?? null);
      const mayWait = heldBeside(reading, program, flow.source);
      const branch = (start: FlowId): Closure => heldWalk(reading, program, { ...unit, walk: { ...unit.walk, mayWait } }, flowTargets(program, [start]).map(toEnter));
      return branchesAgainst(reading, program, unit, branch(flow.id), leaving(program, flow.source).filter((other) => other !== flow.id).map(branch));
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
  const wake = startedBy(taken, pathBeside(reading, program, visit, anchor));
  const together = (anchor !== null && visit.tag !== VisitTag.Enters && arrivesTwice(program, anchor, true)) ||
    (visit.tag === VisitTag.Released && heldAgain(reading, program, visit.element));
  return (together ? conflict(reading, program, wake, wake) : null) ?? againstHolders(reading, program, holders(reading, program, visit), openTwice(reading, program), wake);
}

/** The walk of a catcher's or an arming's path, stopping where it waits and passing every join, beside a unit from `other` in the same occurrence of what encloses both, until it wanders (`heldWalk`). */
const pathOf = (reading: Reading, program: Program, visit: Visit, other: Element | null): Closure =>
  heldWalk(reading, program, holding(reading, program, anchorOf(program, visit), sharedBy(program, anchorOf(program, visit), other)), [visit]);

/**
 * The walk of a resumption's path beside a unit from `other`, whichever occurrences the two run in: it ascends into the
 * completion of every Scope and Call but those surely holding both (`jointly`).
 */
const pathBeside = (reading: Reading, program: Program, visit: Visit, other: Element | null, join: ElementId | null = null): Closure =>
  checkedWalk(reading, program, stoppingAt(join, jointly(reading, program, anchorOf(program, visit), other)), [visit]);

/**
 * Two resumptions against each other, of the broadcast that took `taken` or of one write, which takes nothing: their paths
 * stop at the join closing a block that holds them apart (`joinBetween`, #163).
 */
function pairConflict(reading: Reading, program: Program, left: Visit, right: Visit, taken: ReadonlySet<ElementId>): string | null {
  const join = joinBetween(program, left, right);
  const path = (visit: Visit, other: Visit): Closure =>
    startedBy(taken, pathBeside(reading, program, visit, anchorOf(program, other), join));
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
  return firstOf(wakes.filter((visit) => !preempts(reading, program, visit, element)), (visit) => conflict(reading, program, own, startedBy(taken, pathBeside(reading, program, visit, element)))) ??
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
  const run = heldWalk(reading, program, holding(reading, program, element, enclosing),
    [...begun.map(toEnter), ...(finishes ? [{ tag: VisitTag.Completes, element } as const] : [])]);
  const inner = (): Closure => heldWalk(reading, program, holding(reading, program, element, [id, ...enclosing]), begun.map(toEnter));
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
      .map((visit) => [visit, pathBeside(reading, program, visit, element)] as const);
  const written = contribution(reading, program, element).footprint.writes;
  const scope = elementScope(element);
  const inside = scope !== null && scopeKindStart(scope[1].kind) !== null ? begunInside(program, element).map(toEnter) : [];
  const own = (): string | null => {
    if (written.names.length === 0 && !written.all) return null;
    const next = resumption(reading, program, element, false);
    const signals = resumption(reading, program, element, true);
    const begun = heldWalk(reading, program, holding(reading, program, element, [elementHeader(element).id, ...sharedBy(program, element, element)]), inside);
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
 * after every handler it races. `feature/compensation.ts` `precedes` orders some records; handlers it leaves unordered
 * begin together, in declaration order, an order no input states (BPMN 2.0.2 §13.5.5; issue #81). So every two handlers are
 * compared, and each with itself, since a handler runs once per record, unless every pair of their subjects is ordered in
 * every run (`orderedSubjects`). Two records of one closure `precedes` orders by the program's structure
 * (`structurallyBefore`), which admission holds to the closure's own order wherever that is needed (`admission/flow/order.ts`).
 * The records a subject kept stand in the context of the one run that begins its Event Sub-Process handler
 * (`feature/compensation.ts` `beginHandler`), so no other handler finds them.
 */
function compensationFanOut(reading: Reading, program: Program, element: Element): string | null {
  if (!reading.compensates(element)) return null;
  const unit = (handlerElement: Element): Closure => {
    const id = elementHeader(handlerElement).id;
    const begun = heldWalk(reading, program, holding(reading, program, handlerElement, [id, ...sharedBy(program, handlerElement, handlerElement)], id), [toEnter(handlerElement)]);
    if (awaitsStimulus(handlerElement)) return begun;
    const run = contribution(reading, program, handlerElement);
    const all = joined(begun.footprint, run.footprint);
    const completed = [id, ...begun.completed];
    const kept = (use: Use): boolean => use.tag === UseTag.Compensates && subjectsOf(program, handlerElement).some((subject) => encompasses(program, subject, use.id));
    return { ...begun, footprint: all, withdraws: [...run.withdraws, ...begun.withdraws], completed, uses: usesOf(reading, program, completed, all.writes).filter((use) => !kept(use)) };
  };
  const ordered = (left: Element, right: Element): boolean =>
    subjectsOf(program, left).every((first) => subjectsOf(program, right).every((second) => orderedSubjects(reading, program, element, first, second)));
  const handlers = handlersOf(reading, program, element);
  for (const [index, handlerElement] of handlers.entries()) {
    const found = firstOf(handlers.slice(index).filter((other) => !ordered(handlerElement, other)),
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
  const unit = holding(reading, program, element, [scope[0].id, ...sharedBy(program, element, element)], entryBlock(program, element)?.[0] ?? null);
  const paths = programEnteredChildren(program, scope[0].id).map((child) => heldWalk(reading, program, unit, [toEnter(child)]));
  for (const [index, own] of paths.entries()) {
    const found = branchesAgainst(reading, program, unit, own, paths.slice(index + 1));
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

/** Whether `element` is a Parallel join, which under `orderInvariant` fires only when a quiescent closure offers it (`parksOnly` in `feature/flow.ts`). */
function parallelJoin(element: Element): boolean {
  const gateway = elementGateway(element);
  if (gateway === null) return false;
  const routed = routing(gateway[1]);
  return routed.concurrent && routed.conditional === null && gateway[1].incoming.length >= 2;
}

/**
 * Under `BranchSchedule.OrderInvariant`, the continuation of an Inclusive join one quiescent closure may offer again may
 * not conflict with that of another Inclusive or a Parallel join it may offer beside it, nor two occurrences of one join that
 * two occurrences of its Scope or called process may park at once (`joinHolders`, `againstHolders`): the joins ready at
 * one rest fire in one round (`readyJoins` in `step/offer.ts`, DC16), so the continuations of two joins Table 13.3
 * activates by one state are enabled together and run in an order no input states (issue #81; P1 census, G4). A
 * Parallel join counts because the Inclusive join may become ready with no arrival of its own in the closure, when the
 * unit that fills the Parallel join takes away the last position reaching its empty flows, and then no split holds the
 * two apart. Any such pair counts, a conservative bound: whether both can be parked and ready at once is the run's.
 *
 * Two Parallel joins are a pair where both may be held at once (`heldBeside`). The fan-out their last arrivals part at
 * does not always pair them: two resumptions in distinct regions of a block stop at the join closing it (`joinBetween`,
 * #163), and what one of them completes elsewhere, a second join a stray branch of the block or a Signal thrown on one
 * reaches, fires in the same round as that join.
 */
function rejoinFanOut(reading: Reading, program: Program, element: Element): string | null {
  const id = elementHeader(element).id;
  if (parallelJoin(element)) {
    const beside = heldBeside(reading, program, id);
    return firstOf(program.elements.filter((other) => parallelJoin(other) && elementHeader(other).id !== id && beside(other)),
      (other) => pairConflict(reading, program, toComplete(element), toComplete(other), new Set()));
  }
  if (!inclusiveJoin(element)) return null;
  const own = continuation(reading, program, element);
  return firstOf(program.elements.filter((other) => (inclusiveJoin(other) || parallelJoin(other)) && elementHeader(other).id !== id),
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
  const unit = holding(reading, program, element, [id, ...sharedBy(program, element, element)]);
  const conflicts = (closure: Closure): boolean =>
    !closure.checked || races(closure.footprint, closure.footprint) || meetsSibling(reading, program, id, closure);
  const scope = elementScope(element);
  if (scope !== null) {
    const closure = heldWalk(reading, program, unit, programEnteredChildren(program, scope[0].id).map(toEnter));
    // A broadcast resumes every instance's subscription in one closure, which completes the idle instances in scope
    // order (`step.ts` `settle`), so an instance completing there meets the completion condition in an order no input
    // states.
    const woken = broadcasts(program, closure.wakes).map(([signal, batch]) => startedBy(takenBy(reading, program, signal), heldWalk(reading, program, unit, batch, wanders(closure))));
    // A walk the checker did not accept may miss where an instance ends, so it counts as completing.
    const ends = (walked: Closure): boolean => !walked.checked || walked.ends;
    return { races: [closure, ...woken].some(conflicts), completes: [closure, ...woken].some(ends) };
  }
  if (awaitsStimulus(element)) return { races: false, completes: false };
  // The instance's run counts as every path counts a run (`contribution`), its unhandled Error's withdrawal included; a
  // Call instance's entry begins its called instance beside it (`calledEntry`).
  const run = contribution(reading, program, element);
  const beside = heldWalk(reading, program, unit, [...calledEntry(program, element), ...beyond(reading, program, element, true)]);
  return {
    races: !beside.checked || races(run.footprint, run.footprint) ||
      meetsSibling(reading, program, id, { ...beside, withdraws: [...run.withdraws, ...beside.withdraws] }),
    completes: true,
  };
}

/**
 * Whether each completion of `element` takes an input of its own, so that no closure completes it twice or beside another
 * such: it waits for a stimulus and is no Multi-Instance Activity, which completes without one where it has no item.
 */
export const endsAlone = (element: Element): boolean =>
  awaitsStimulus(element) && (elementEnvelope(element)?.multiInstance ?? null) === null;

/**
 * Whether `element` is a Multi-Instance Sub-Process or Transaction, whose body retains the records its instances left as one
 * group (COMPENSATION-SEMANTICS-SPEC I9).
 */
const loopingScope = (element: Element): boolean =>
  elementScope(element) !== null && (elementEnvelope(element)?.multiInstance ?? null) !== null;

/**
 * Whether one Signal or write may resume several occurrences of `element`: it holds a Signal or Conditional subscription or
 * may wait for its InputSet.
 */
const resumesTogether = (program: Program, element: Element): boolean =>
  mayHold(program, element) || catching((subscription) => signalled(subscription) || conditional(subscription), element).length > 0;

/** Whether `element` holds work of its own that its completion waits for: a Scope's children or a Call's called instance. */
function holdsWork(element: Element): boolean {
  const activity = elementActivity(element);
  return elementScope(element) !== null || (activity !== null && workCall(activity[1].work) !== null);
}

/**
 * The walk of one closure: it stops where an element waits and at every Scope and Call, which it completes where a token
 * inside ends (`ascends`), whatever moved that token: the closure's own entry, or a Signal, a write or a raise that
 * resumed what waited there. So `completed` names what the closure completes, never what it only enters.
 */
export const closureOrder: Walk = { stop: (element) => awaitsStimulus(element) || holdsWork(element), ascends: true };

/**
 * Whether a token leaving `element` may release the Inclusive join `join` parked beside it: the two lie in one level whose
 * tokens may rest on both at once (`besideIn`), and the token could still go to the join, on by its own flows, a boundary
 * Event's or, where `element` is an arm of an Event-Based Gateway, another arm's.
 */
function unblocks(program: Program, join: Element, element: Element): boolean {
  const { id } = elementHeader(element), level = programSiblings(program, elementHeader(join));
  if (!level.some((other) => elementHeader(other).id === id)) return false;
  const gateways = level.filter((other) => awaitsStimulus(other) && elementGateway(other) !== null &&
    continuing(program, other).some((arm) => elementHeader(arm).id === id));
  return reaches(program, [id, ...(elementEnvelope(element)?.boundaries ?? []).map((attached) => attached.id),
    ...gateways.map((gateway) => elementHeader(gateway).id)], elementHeader(join).id) && besideIn(program, level, element)(join);
}

/**
 * The whole closure `begun` begins after `left` completed: its walk, with the way on from every Inclusive join a token the
 * closure moves may release (`unblocks`). Such a join fires at rest though no token arrives at it in this closure
 * (`step/offer.ts` `readyJoins`), and what it releases may release another.
 */
function settledWalk(reading: Reading, program: Program, left: readonly Element[], begun: readonly Visit[]): Closure {
  const joins = program.elements.filter(inclusiveJoin);
  let visits = begun, released: readonly Element[] = [];
  for (;;) {
    const closure = checkedWalk(reading, program, closureOrder, visits);
    const moved = [...left, ...closure.taken.flatMap(([visit]) => { const anchor = anchorOf(program, visit); return anchor === null ? [] : [anchor]; })];
    const more = joins.filter((join) => !released.includes(join) && moved.some((element) => unblocks(program, join, element)));
    if (more.length === 0) return closure;
    released = [...released, ...more];
    visits = [...visits, ...more.map(toComplete)];
  }
}

/** What runs after `element` completes, in the closure it completed in; `null` where the checker does not accept the walk. */
export function following(reading: Reading, program: Program, element: Element): Closure | null {
  const closure = settledWalk(reading, program, [element], after(reading, program, closureOrder, element));
  return closure.checked ? closure : null;
}

/**
 * Whether `element` may complete again in the closure it completed in: what follows its completion begins and completes it
 * once more, a wait it runs through (`runsThrough`) included, or the checker does not accept the walk.
 */
function comesAgain(reading: Reading, program: Program, element: Element): boolean {
  const next = following(reading, program, element);
  const id = elementHeader(element).id;
  return next === null || (next.begun.includes(id) && next.completed.includes(id));
}

/**
 * Whether `subject` may complete twice in one closure, so that its records there have no order and their handlers run
 * together (COMPENSATION-SEMANTICS-SPEC I1 (d), DC15 (c)): it may complete without an input of its own (`endsAlone`) and does
 * not run once along one token's path (`runsOnce`), or that token may come round and complete it again (`comesAgain`), or it
 * is a Multi-Instance Sub-Process whose instances may complete in the closure that begins them (`instanceClosure`) or,
 * whenever one Signal or write resumes them together, in a later one.
 */
export function completesTwice(reading: Reading, program: Program, subject: Element): boolean {
  return !endsAlone(subject) && (!runsOnce(reading, program, subject) || comesAgain(reading, program, subject) || (loopingScope(subject) &&
    (instanceClosure(reading, program, subject).completes || program.elements.some((inner) =>
      resumesTogether(program, inner) && encompasses(program, elementHeader(subject).id, elementHeader(inner).id)))));
}

/**
 * The Multi-Instance Scopes around `subject` and not around `thrower`, innermost first: each keeps `subject`'s records in a
 * group, whose handlers begin in a run of their own (`feature/compensation.ts` `beginHandler`).
 */
function groupsOf(program: Program, thrower: Element, subject: ElementId): ElementId[] {
  const around = (element: Element): Element[] => ancestors(program, elementHeader(element).parent);
  const outside = around(thrower).map((scope) => elementHeader(scope).id);
  const found = programElement(program, subject);
  return found === null ? [] : around(found).filter(loopingScope).map((scope) => elementHeader(scope).id).filter((id) => !outside.includes(id));
}

/**
 * The visits each input may begin a closure with: a root start, with the root
 * level's Conditional Event Sub-Processes its entry arms (`startEntered`), a waiting element's completion, an Event
 * Sub-Process start, a boundary's firing other than a Compensation start's, and a variable command, whose one write may
 * resume every Conditional subscription and release every held occurrence together. A job's run is none: the walk passes an
 * `asyncBefore` or `asyncAfter` as though its job ran at once, so the input that stood the job covers what its run begins.
 */
function closureStarts(reading: Reading, program: Program): Visit[][] {
  return [writeWakes(program, { names: [], all: true }), ...program.elements.flatMap((element) => {
    const scope = elementScope(element);
    const eventSubProcess = scope !== null && scopeKindStart(scope[1].kind) !== null;
    const root = elementHeader(element).parent === null && elementIncoming(element).length === 0 && !elementIsCompensationActivity(element);
    const starts: Visit[][] = [
      ...(root || eventSubProcess ? [elementStart(element) !== null ? startEntered(program, element) : [toEnter(element)]] : []),
      ...(awaitsStimulus(element) ? [[toComplete(element)]] : []),
      ...(elementEnvelope(element)?.boundaries ?? []).filter((boundary) => !reading.compensationStart(boundary.subscription))
        .map((boundary): Visit[] => [{ tag: VisitTag.Fires, boundary }]),
    ];
    return starts;
  })];
}

/** Every closure an input may begin, beside the visits it begins with (`closureStarts`). */
export function inputClosures(reading: Reading, program: Program): Array<readonly [Visit[], Closure]> {
  return closureStarts(reading, program).map((begun) => [begun, settledWalk(reading, program, [], begun)] as const);
}

/** Whether one closure may complete both `first` and `second`: some input's does, or the checker does not accept its walk. */
function sharesClosure(reading: Reading, program: Program, first: ElementId, second: ElementId): boolean {
  return inputClosures(reading, program).some(([, closure]) =>
    !closure.checked || (closure.completed.includes(first) && closure.completed.includes(second)));
}

/**
 * Whether `feature/compensation.ts` `precedes` orders a record of `first` and one of `second` the same closure completed: it
 * asks a path from the earlier to the later, and of two records of one closure the program's structure says which that is.
 */
function structureOrders(program: Program, first: ElementId, second: ElementId): boolean {
  return [[first, second], [second, first]].some(([earlier, later]) =>
    flowReaches(program, [earlier!], later!) && structurallyBefore(program, earlier!, later!));
}

/**
 * Whether every record of `first` precedes a later one of `second`, and a record of `first` after one of `second` precedes
 * it too or cannot exist: a path leads from `first` to `second`, `first` runs once along one token's path (`runsOnce`), and
 * either a path leads back or no way a token can go from `second` returns (`reaches`, which passes Activities and follows
 * boundary flows, unlike `flowReaches`). Where a second token moves, one may complete `first` after `second`. Where one closure
 * may complete both (`sharesClosure`), the program's structure must order the two (`structureOrders`).
 */
function followsOnce(reading: Reading, program: Program, first: ElementId, second: ElementId): boolean {
  const subject = programElement(program, first);
  return flowReaches(program, [first], second) && subject !== null && runsOnce(reading, program, subject) &&
    (flowReaches(program, [second], first) || !reaches(program, [second], first)) &&
    (structureOrders(program, first, second) || !sharesClosure(reading, program, first, second));
}

/** Whether a path leads from a boundary Event of `first` to `second`, which orders their records whenever each completed. */
function bounds(program: Program, first: ElementId, second: ElementId): boolean {
  const host = programElement(program, first);
  return flowReaches(program, (host === null ? [] : elementEnvelope(host)?.boundaries ?? []).map((attached) => attached.id), second);
}

/**
 * Whether paths lead both ways between two subjects of which no closure completes two (`endsAlone`), so that their completion
 * orders any two of their records.
 */
function alternate(program: Program, first: ElementId, second: ElementId): boolean {
  return [first, second].every((id) => { const subject = programElement(program, id); return subject !== null && endsAlone(subject); }) &&
    flowReaches(program, [first], second) && flowReaches(program, [second], first);
}

/**
 * Whether `feature/compensation.ts` `precedes` orders every record of `first` and every record of `second` one Compensation
 * throw or Cancel End `thrower` meets, in every run. It orders the records of one run only, so two subjects are compared
 * where their records, or the groups that hold them (`groupsOf`), stand in one run: the groups around both are the same and
 * none may complete twice in one closure (`completesTwice`), which would begin two runs beside each other. There the records
 * of one subject are ordered by completion unless it may complete twice in one closure, and those of two by a path (`bounds`,
 * `followsOnce`, `alternate`). A data dependency is not counted, a conservative reading.
 */
function orderedSubjects(reading: Reading, program: Program, thrower: Element, first: ElementId, second: ElementId): boolean {
  const once = (id: ElementId): boolean => {
    const subject = programElement(program, id);
    return subject === null || !completesTwice(reading, program, subject);
  };
  const groups = (id: ElementId): ElementId[] => groupsOf(program, thrower, id);
  const alike = (left: readonly ElementId[], right: readonly ElementId[]): boolean =>
    left.length === right.length && left.every((id, index) => id === right[index]);
  return (first === second && [first, ...groups(first)].every(once)) ||
    [first, ...groups(first)].some((left) => [second, ...groups(second)].some((right) =>
      left !== right && alike(groups(left), groups(right)) && groups(left).every(once) &&
        (bounds(program, left, right) || bounds(program, right, left) || followsOnce(reading, program, left, right) ||
          followsOnce(reading, program, right, left) || alternate(program, left, right))));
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
