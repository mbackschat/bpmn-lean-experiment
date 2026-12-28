/**
 * The single step function, transcribed from `Kernel/Step.lean`.
 *
 * It owns dispatch on element kind, event role, input kind, signal and continuation, the one completion pipeline, and
 * the order in which hooks run. An input's own transition comes first, then the closure: hand the next signal to its
 * hook; else route the next token to the element at the end of its flow, or dispatch the deferred begin it is as its
 * `begin` signal; else complete one idle scope occurrence; until none is left. A closure that would run a unit beyond
 * `closureBound` units after the input's own micro-step, or beyond `closureWorkBound` state entries its units scan
 * together (`step/budget.ts`), is `unsupported`, never silently truncated. Each of those is one micro-step and appends one `Transition` to the journal; a completion
 * that is the only signal a micro-step enqueued runs inside that micro-step, so a pass-through element begins and
 * completes in one transition.
 *
 * A scope occurrence is idle when it holds no token, no blocking open item, no begun occurrence and no child
 * occurrence, and no slot keeps it alive. An idle Scope element is completed by its hook, an idle called instance's
 * root by its Call Activity's, an idle Multi-Instance body by its feature; an idle process root completes the
 * instance, removing the passive items left in it. An Activity's local-variable scope occurrence has no completion of
 * its own: the completion pipeline disposes of it with its Activity.
 *
 * How a micro-step's draft becomes a journalled transition is `step/commit.ts`; how a closure's failure becomes its
 * input's outcome where CIB runs the work in a job is `step/jobs.ts`; what becomes of a queued signal whose target an
 * interruption removed is `step/stale.ts`; the clock an input advances, its ranking of competing Conditional items and the
 * transitions of a command and an effect result are `step/inputs.ts`; which parked join a quiescent closure fires is
 * `step/offer.ts`; which unit a Multi-Instance body's finish runs as is `step/finish.ts`; the context a hook reads is
 * `step/context.ts`; the counter a begun occurrence numbers on and the feature it is handed to are `step/begin.ts`; what a start input runs in
 * the fresh instance is `step/root.ts`.
 */
import {
  BranchSchedule, ElementTag, assertNever, elementActivity, elementHeader, elementJobBefore, programElement,
  programSourceType, programTarget, type ElementId, type FlowId, type MultiInstance, type Program,
} from "./il/types.js";
import {
  CauseTag, ContinuationTag, FailureTag, FiredTag, InputTag,
  InstanceStatus, instanceStatusEndMark, instanceStatusIsRunning, LeaveTag, ListenerEvent, SignalTag, Terminal, TokenTag, WriteRule, WriteSourceTag, beginOccurrence, beginRequest,
  queueBatch, committed, emptyDraft, failed, failedWith, idle, initial, keyOf, localScope, occurrenceOf, recordEnd, reserve, root, signal as enqueue, startReserved, type BeginRequest,
  type Binding, type Cause, type Fired, type Input, type Token, type InstanceFailure, type Leave, type Occurrence, type OpenItem, type Outcome,
  type Result, type ScopeOccurrence, type ScopeOccurrenceId, type Signal, type StartInput, type State,
  SemanticCause, semanticFailure, itemAt, openKindView, type OccurrenceId, compareUnitKey, idleUnit, occurrenceIdParts, orderedErase, orderedGet, orderedHas,
  orderedSize, issuerFor, type UnitKey, unitRoot, UnitRootTag, type TransientMark, type Outputs, outputValues, type Issue,
  type FlowSource, type WriteEvent,
} from "./state.js";
import {
  admitThen, cancelOccurrence, chooseStart, clearInside, closeOwnItems, ctxPositionLe, interruptedIn, removeOccurrence, takeToken, type Ctx, type Hooks,
  InstanceCompletion, Listened, TakeOrder,
} from "./hooks.js";
import { boundIdentities, journalDraft, orderJournal } from "./step/commit.js";
import {
  batchOf, chosenUnit, defaultSchedule, drawnRound, type Enabled, EnabledTag, emptyRunLog, idleChecks, firstBreadth, rereadRuns, runRecord, type RunLog,
  type Schedule, seededRuns, type TokenQueue, tokenQueueNext, tokenQueueOf, tokenQueueRan, unitCtx,
} from "./step/order.js";
import { runDeferred } from "./step/deferred.js";
import { deferred, effectContinuation, jobFailure, jobRun, locate } from "./step/jobs.js";
import { advanceClock, admitHeadThen, cancelInstance, command, deliverEffectResult, startForm, startVariables } from "./step/inputs.js";
import { interruptBehind, loopInstance, perform, requireScope, writeAheadOfEnd, type SignalRun } from "./step/stale.js";
import { offerQueueMarkReported, offerQueuePending, readyIndexed } from "./step/offer-queue.js";
import { offerSlot, type SlotKey } from "./step/offer.js";
import { type IdleRanked, idleRankedPick, idleRankedReported, idleRankedSeeded } from "./step/idle.js";
import { finishOf, groupKey, groupsFresh, offerFiring } from "./step/finish.js";
import { commandResumed, deliveredResumed, effectResumed, firedResumed, issuerContext, timerItem, withTakeOrder } from "./step/context.js";
import { queueReleases, releaseHeld } from "./step/release.js";
import { begin, beginActs, bodyLoop, listenEnd, markOffered, offerCaught, takeFlow } from "./step/begin.js";
import { resolveOutputs } from "./step/outputs.js";
import { beginRoot } from "./step/root.js";
import { closureBound, closureWorkBound, spend } from "./step/budget.js";

/** The name a transition records for a signal: its tag, which spells the Lean constructor. */
export function signalName(next: Signal): string {
  return next.tag;
}

/**
 * Lean's `continueAfter`: an occurrence's continuation, or a body's or compensation run's notice of one raised away. A completed
 * instance goes on only once its writes' offer (`Hooks.evaluateTaken`) removed nothing of it, else it is only checked (CIB-INT-0042).
 */
function continueAfter(hooks: Hooks, ctx: Ctx, occurrence: Occurrence, leave: Leave, writes: readonly Binding[], state: State): Outcome {
  const raised = leave.tag === LeaveTag.Raised;
  const continuation = occurrence.continuation;
  switch (continuation.tag) {
    case ContinuationTag.Flow:
      return raised ? committed(state) : hooks.outflow(ctx, occurrence, leave, state);
    case ContinuationTag.MultiInstance: {
      if (raised) return hooks.instanceEnded(ctx, continuation.body, occurrence, state);
      const offer = hooks.evaluateTaken(ctx, occurrence.scope, state.writes.slice(state.draft.offered), state);
      const marked = offer.ok ? markOffered(Listened.Ran, state, offer.value[0]) : state;
      const counted = offer.ok ? hooks.instanceCompleted(ctx, continuation.body, occurrence, writes, offer.value[1] ? InstanceCompletion.Interrupted : InstanceCompletion.Counted, marked) : offer;
      return counted.ok && offer.ok && offer.value[1] ? committed(marked) : counted;
    }
    case ContinuationTag.Compensation:
      return raised ? hooks.handlerEnded(ctx, occurrence, state) : hooks.handlerCompleted(ctx, occurrence, state);
  }
  return assertNever(continuation);
}

/**
 * The one completion pipeline: disarm, select, run the end listeners (`listenEnd`), resolve the outputs, write, retain,
 * continue, remove and journal, in that order. The occurrence's record and owned scope go before its continuation runs,
 * so that a continuation leaving its instance or handler scope does not cancel the occurrence that just completed. An
 * occurrence raised away gets no retention, outflow or continuation, only a body's or a compensation run's notice
 * (`continueAfter`). A Sub-Process an interrupting Event Sub-Process ended (`interruptedIn`) is journalled cancelled
 * although its flow goes on, since it never completed (CIB-INT-0007). A completion naming an occurrence that is gone is
 * an invariant failure (`queued-work-occurrence-gone`), never dropped, which `gone` refuses first and argues no admitted
 * schedule reaches. Signals run first in, first out, so a thrower's completion runs before any cancellation its receivers
 * queue: the kernel completes a thrower its receiver then removes, where CIB leaves it only after its receivers ran (`ThrowSignalEventActivityBehavior#execute`); the order matters only once a per-activity end state is observed.
 */
function complete(
  hooks: Hooks, ctx: Ctx, id: OccurrenceId, requested: Leave, outputs: Outputs, rule: WriteRule, offers: readonly WriteEvent[], before: State,
): Outcome {
  const found = occurrenceOf(before, id);
  if (found === null) return semanticFailure(SemanticCause.Invariant, "queued-work-occurrence-gone");
  const sourceType = programSourceType(ctx.program, found.element);
  if (sourceType === null) return semanticFailure(SemanticCause.Invariant, "complete-without-element");
  const [started, occurrence] = startReserved(before, found, sourceType);
  const caught = offerCaught(hooks, ctx, occurrence, offers, closeOwnItems(started, id));
  if (!caught.ok) return caught;
  const [offeredCaught, cut] = caught.value;
  if (cut) return committed(offeredCaught);
  const left = hooks.leave(ctx, occurrence, offeredCaught);
  if (!left.ok) return left;
  const selected = hooks.select(ctx, occurrence, requested, left.value);
  if (!selected.ok) return selected;
  const heard = listenEnd(hooks, ctx, occurrence, selected.value, left.value);
  if (!heard.ok) return heard;
  const [offered, through] = heard.value;
  if (!through) return committed(offered);
  const resolved = resolveOutputs(ctx, occurrence, outputs, offered);
  if (!resolved.ok) return failedWith(resolved.failure);
  const writes = resolved.value;
  const written = hooks.writeOutputs(ctx, occurrence.scope, writes,
    { rule, source: { tag: WriteSourceTag.Occurrence, key: keyOf(offered, occurrence) } }, offered);
  if (!written.ok) return written;
  const state = written.value;
  const key = keyOf(state, occurrence);
  const leave = selected.value;
  const terminal = interruptedIn(state, id) ? Terminal.Cancelled : Terminal.Completed;
  switch (leave.tag) {
    case LeaveTag.Raised:
      return continueAfter(hooks, ctx, occurrence, leave, writes, recordEnd(removeOccurrence(state, ctxPositionLe(ctx, state), id), key, Terminal.Cancelled));
    case LeaveTag.Outgoing:
    case LeaveTag.Flows: {
      const retained = hooks.completed(ctx, occurrence, state);
      if (!retained.ok) return retained;
      const removed = removeOccurrence(retained.value, ctxPositionLe(ctx, retained.value), id);
      // An `asyncAfter` boundary lies before the continuation, though the completion's fact is journalled after it. Only a
      // failure reads that state, so a continuation that goes on does not build it.
      const after = continueAfter(hooks, ctx, occurrence, leave, writes, removed);
      const continued = after.ok ? after : deferred(ctx.program, recordEnd(removed, key, terminal), after);
      return continued.ok ? committed(recordEnd(continued.value, key, terminal)) : continued;
    }
  }
  return assertNever(leave);
}

/**
 * A subscription an Activity opened goes back to its Activity; every other one, an asynchronous continuation's job
 * included, to `Hooks.trigger`.
 */
function fireItem(hooks: Hooks, ctx: Ctx, item: OpenItem, fired: Fired, state: State): Outcome {
  if (openKindView(item.kind).job !== null) return hooks.trigger(ctx, item, fired, state);
  const element = programElement(ctx.program, item.element);
  const activity = element === null ? null : elementActivity(element);
  return activity === null
    ? hooks.trigger(ctx, item, fired, state)
    : hooks.triggerActivity(ctx, activity[0], activity[1], item, fired, state);
}

/**
 * Lean's `processEnd`: the process end listeners of an instance a micro-step stopped, marked cancelled for a cancelled
 * instance (R-18), which `conclude` runs after the cancelled occurrences' end listeners; a running instance runs none.
 */
function processEnd(hooks: Hooks, ctx: Ctx, state: State): Outcome {
  const cancelled = instanceStatusEndMark(state.status);
  if (cancelled === null) return committed(state);
  return hooks.processListen(ctx, cancelled ? ListenerEvent.CancelledEnd : ListenerEvent.End, root, state);
}

/** The one writer of `State.status`: everything left in the instance goes first. */
function endInstance(ctx: Ctx, status: InstanceStatus, failure: InstanceFailure | null, state: State): State {
  return { ...clearInside(state, ctxPositionLe(ctx, state), root), status, failure };
}

const other = (
  run: (state: State) => Outcome, scopes: readonly ScopeOccurrenceId[] = [], occurrences: readonly OccurrenceId[] = [],
  requires: readonly ScopeOccurrenceId[] = [], acts: readonly OccurrenceId[] = [],
): SignalRun => ({ completion: false, run, scopes, occurrences, requires, acts, ready: null, subject: () => null, changes: false, ends: () => false });

/** `Kernel.Step.signalWork`: what a queued signal does, the targets it names and the element it runs for (`step/stale.ts`). */
function signalRun(hooks: Hooks, ctx: Ctx, next: Signal): SignalRun {
  switch (next.tag) {
    case SignalTag.Raise:
      return {
        ...other((state) => {
          const raised = hooks.raise(ctx, next.event, next.origin, state);
          if (!raised.ok) return raised;
          return raised.value[1] ? committed(raised.value[0]) : hooks.written(ctx, next.origin.offers ?? [], raised.value[0]);
        }),
        subject: () => next.origin.element, ends: () => true,
      };
    case SignalTag.Begin:
      return { ...other((state) => begin(hooks, ctx, next.request, state), [next.request.scope], [], [], beginActs(next.request)),
        subject: () => next.request.element };
    case SignalTag.Complete:
      return { ...other((state) => complete(hooks, ctx, next.occurrence, next.leave, next.outputs, next.rule, [], state), [], [], [], [next.occurrence]),
        completion: true, subject: (state) => occurrenceOf(state, next.occurrence)?.element ?? null, ends: (state) => loopInstance(state, next.occurrence) };
    case SignalTag.Write:
      return { ...other((state) => hooks.writeOutputs(ctx, next.scope, next.writes, next.writer, state), [], [], [next.scope]), changes: true };
    case SignalTag.Remove:
      return { ...other((state) => hooks.removeVariables(ctx, next.scope, next.names, next.source, state), [], [], [next.scope]), changes: true };
    case SignalTag.Occur:
      return { ...other((state) => {
        const missing = requireScope(state, next.scope);
        if (missing !== null) return missing;
        const [reserved, occurrence] = reserve(state, next.element, next.scope);
        return complete(hooks, ctx, occurrence.id, next.leave, outputValues(next.writes), next.rule, next.offers ?? [], reserved);
      }, [next.scope]), subject: () => next.element };
    case SignalTag.Cancel:
      return other((state) => committed(cancelOccurrence(state, ctxPositionLe(ctx, state), next.occurrence)), [], [], [], [next.occurrence]);
    case SignalTag.Fire:
      return { ...other((state) => {
        const open = itemAt(state.openItems, next.item);
        return open === undefined ? committed(state) : fireItem(hooks, ctx, open, next.fired, state);
      }), subject: (state) => itemAt(state.openItems, next.item)?.element ?? null };
    case SignalTag.EndInstance:
      return other((state) => committed(endInstance(ctx, next.status, next.failure, state)));
    case SignalTag.Compensate:
      return other((state) => hooks.compensate(ctx, next.scope, next.activity, next.trigger, next.leave, next.resume, state), [], [],
        [next.scope]);
    case SignalTag.CompensationReady:
      return { ...other((state) => hooks.compensationReady(ctx, next.scope, next.trigger, next.ordinal, state), [], [],
        [next.scope]), ready: [next.scope, next.trigger, next.ordinal] };
    case SignalTag.Interrupt:
      return { ...other((state) => committed(interruptBehind(ctx, next.scope, next.element, state)), [], [], [next.scope]), subject: () => next.element };
    case SignalTag.Release:
      return { ...other((state) => releaseHeld(hooks, ctx, next.occurrence, state)), subject: (state) => occurrenceOf(state, next.occurrence)?.element ?? null };
  }
  return assertNever(next);
}

/** `Kernel.Step.dispatchSignal`: run a queued signal, refused when what it names is gone (`perform`). */
function dispatchSignal(hooks: Hooks, ctx: Ctx, next: Signal): (state: State) => Outcome {
  const work = signalRun(hooks, ctx, next);
  return (state) => perform(work, state);
}

/** Run a completion when it is the only signal the micro-step enqueued, inside the micro-step, as `dispatchSignal` runs it. */
function absorb(hooks: Hooks, ctx: Ctx, before: number, state: State): Outcome {
  const [only, second] = state.batchSignals.slice(before);
  const sole = only === undefined || second !== undefined ? null : signalRun(hooks, ctx, only);
  return sole?.completion === true && finishOf(ctx, state, sole) === null && !offerFiring(ctx, state)
    ? perform(sole, { ...state, batchSignals: state.batchSignals.slice(0, before) }) : committed(state);
}

/**
 * Tell the features what the micro-step removed and wrote, turn the draft, with what they add to it (a dropped firing),
 * into the transition of the unit `unit` (`journalDraft`), and queue the batches under `unit` (`queueBatch`), a body's
 * finish and a compensation run's readiness under their group roots (`groupKey`), each fresh (`groupsFresh`), refusing
 * a batch that queues a variable change ahead of a raise or a loop instance's completion (`writeAheadOfEnd`).
 */
function conclude(hooks: Hooks, ctx: Ctx, unit: UnitKey, cause: Cause, element: ElementId | null, owner: ScopeOccurrenceId, state: State): Outcome {
  let folded = state;
  for (const occurrence of state.draft.cancelled) {
    const notified = hooks.cancelled(ctx, occurrence, folded);
    if (!notified.ok) return notified;
    folded = notified.value;
  }
  const ended = processEnd(hooks, ctx, folded);
  if (!ended.ok) return ended;
  folded = ended.value;
  const offered = hooks.written(ctx, folded.writes.slice(folded.draft.offered), folded);
  if (!offered.ok) return offered;
  const written = queueReleases(ctx, folded.writes, journalDraft(unit, cause, element, owner, offered.value));
  const groups: (UnitKey | null)[] = [];
  for (const next of written.batchSignals) {
    const key = groupKey(ctx, written, signalRun(hooks, ctx, next));
    if (!key.ok) return key;
    groups.push(key.value);
  }
  if (!groupsFresh(written, groups)) return semanticFailure(SemanticCause.Invariant, "group-key-collision");
  if (writeAheadOfEnd(written, written.batchSignals.map((next) => signalRun(hooks, ctx, next)))) return semanticFailure(SemanticCause.Invariant, "queued-write-ahead-of-end");
  return committed({ ...queueBatch(written, unit, (index) => groups[index] ?? null), issuing: null, issueNext: 0 });
}

/**
 * One micro-step: run `body`, absorb its sole completion and record the transition. Each stage's failure is `deferred`
 * against the state it started from, so a boundary an earlier micro-step or stage crossed counts. Every identity the
 * micro-step issues is `unit`'s (DC12), numbered from 0. A unit key the closure already ran, or the seed's reserved
 * root, is an invariant failure before the body runs, never a second transition under one key (DC4): the issuer reset
 * needs `unit` to hold no issue yet, which a unit that never ran guarantees, so a command that commits ran each unit once
 * and its issues are fresh; a failed command's issues are discarded with its speculative state. A failure no queued work
 * located is at `element`, else at the element of the micro-step that queued this one (`locate`).
 */
function microStep(
  hooks: Hooks, ctx: Ctx, unit: UnitKey, cause: Cause, element: ElementId | null, owner: ScopeOccurrenceId,
  body: (state: State) => Outcome, started: State,
): Outcome {
  if (orderedHas(started.transitions, unit, compareUnitKey) || compareUnitKey(unit, unitRoot({ tag: UnitRootTag.Seed })) === 0) {
    return semanticFailure(SemanticCause.Invariant, "unit-key-reused");
  }
  const state = { ...started, issuing: issuerFor(started, unit), issueNext: 0 };
  const before = state.batchSignals.length;
  const queuer = (): ElementId | null => unit.parent === null ? null : orderedGet(started.transitions, unit.parent, compareUnitKey)?.element ?? null;
  const at = (outcome: Outcome): Outcome => locate(outcome, () => element ?? queuer());
  const next = deferred(ctx.program, state, body(state));
  if (!next.ok) return at(next);
  const absorbed = deferred(ctx.program, next.value, absorb(hooks, ctx, before, next.value));
  return at(absorbed.ok ? deferred(ctx.program, absorbed.value, conclude(hooks, ctx, unit, cause, element, owner, absorbed.value)) : absorbed);
}

/** Route a token on `flow`, left by the occurrence of activation `source`, to its target once the flow's take listeners let
 * it go on (`takeFlow`); the target opens its `asyncBefore` job where it stands one (`Hooks.standBefore`), else begins. */
function arrive(hooks: Hooks, ctx: Ctx, flow: FlowId, scope: ScopeOccurrenceId, source: FlowSource | null, state: State): Outcome {
  const element = programTarget(ctx.program, flow);
  if (element === null) return semanticFailure(SemanticCause.Invariant, "flow-without-target");
  const took = takeFlow(hooks, ctx, flow, scope, source, state);
  if (!took.ok || !took.value[1]) return took.ok ? committed(took.value[0]) : took;
  const found = programElement(ctx.program, element);
  if (found === null || !elementJobBefore(found)) return begin(hooks, ctx, beginRequest({ element, scope, incoming: flow }), took.value[0]);
  return requireScope(took.value[0], scope) ?? hooks.standBefore(ctx, element, flow, scope, took.value[0]);
}

/**
 * Move one token in its own micro-step: route a flow token to the element at the end of its flow; dispatch a deferred
 * begin as the `begin` signal it was, with that signal's journal cause; run a deferred action (`runDeferred`).
 */
function moveToken(hooks: Hooks, ctx: Ctx, unit: UnitKey, token: Token, state: State): Outcome {
  switch (token.tag) {
    case TokenTag.Flow:
      return microStep(hooks, ctx, unit, { tag: CauseTag.Arrive, flow: token.flow }, programTarget(ctx.program, token.flow), token.scope,
        (current) => arrive(hooks, ctx, token.flow, token.scope, token.source, current), state);
    case TokenTag.Begin: {
      const next: Signal = { tag: SignalTag.Begin, request: token.request };
      return microStep(hooks, ctx, unit, { tag: CauseTag.Signal, name: signalName(next) }, null, root, dispatchSignal(hooks, ctx, next), state);
    }
    case TokenTag.Deferred:
      return microStep(hooks, ctx, unit, { tag: CauseTag.Signal, name: "deferred" }, null, token.scope, () => runDeferred(token.action), state);
  }
  return assertNever(token);
}

/**
 * Complete an idle scope occurrence through the occurrence that owns it: a Scope's by its hook, a called instance's
 * root by its Call Activity's, a Multi-Instance body by its feature.
 */
function completeIdleScope(hooks: Hooks, ctx: Ctx, scope: ScopeOccurrence, state: State): Outcome {
  const notScope: Outcome = semanticFailure(SemanticCause.Invariant, "scope-occurrence-without-scope");
  const occurrence = scope.occurrence === null ? null : occurrenceOf(state, scope.occurrence);
  if (occurrence === null) return notScope;
  const element = programElement(ctx.program, occurrence.element);
  if (element === null) return notScope;
  const loop = bodyLoop(element, occurrence);
  if (loop !== null) return hooks.completeBody(ctx, elementHeader(element), loop[0], loop[1], occurrence, state);
  switch (element.tag) {
    case ElementTag.Scope:
      return hooks.completeScope(ctx, element.header, element.payload, scope, occurrence, state);
    case ElementTag.Activity:
      return scope.calledInstance !== null
        ? hooks.completeCall(ctx, element.header, element.payload, scope, occurrence, state)
        : notScope;
    case ElementTag.Event:
    case ElementTag.Gateway:
    case ElementTag.Start:
      return notScope;
  }
  return assertNever(element);
}

/**
 * Lean's `nextIndexed`: the token the closure moves next, read off the token schedule index `queue` (DC21), and the index
 * without the places of tokens gone it skipped: the oldest under `BranchSchedule.orderInvariant`, whose admitted models
 * no order changes (`flow.concurrentWrite`); the newest under `declarationDepthFirst` (CIB-OP-0016), where `Flow` queues a
 * split's flows reversed and `Feature.MultiInstance` a parallel body's instances, so each branch and each instance runs to
 * its next wait, join or end before the next one starts. Under `declarationDepthFirst` an idle scope occurrence completes
 * before any token moves, as CIB ends a Sub-Process in the operation that ends its last execution, before its LIFO queue
 * reaches a sibling branch (`PvmAtomicOperationActivityEnd:105`).
 */
function nextIndexed(
  ctx: Ctx, log: RunLog, queue: TokenQueue, idleIndex: IdleRanked, state: State,
): readonly [readonly [UnitKey, Token] | undefined, TokenQueue, IdleRanked] {
  switch (ctx.program.options.branchSchedule) {
    case BranchSchedule.OrderInvariant:
      return [...tokenQueueNext(queue, state.queuedTokens, false), idleIndex];
    case BranchSchedule.DeclarationDepthFirst: {
      const [ready, idleKept] = idleIndexed(ctx, log, idleIndex, state);
      return ready !== undefined ? [undefined, queue, idleKept] : [...tokenQueueNext(queue, state.queuedTokens, true), idleKept];
    }
  }
  return assertNever(ctx.program.options.branchSchedule);
}

/**
 * Lean's `idleIndexed`: Lean's `idleScope?` read off the idle index `idleIndex` (DC21, DC29), under the run log `log`: the
 * scope occurrence of `idleChecks` of least order position (`ctxPositionLe`, DC25), which the closure completes through
 * its owner, and the index without the places it dropped.
 */
function idleIndexed(
  ctx: Ctx, log: RunLog, idleIndex: IdleRanked, state: State,
): readonly [ScopeOccurrence | undefined, IdleRanked] {
  return idleRankedPick(ctx.program.options.branchSchedule, idleIndex, log, state, (entry) => !entry.frame);
}

/** Run the unit `enabled` names under its key, or `null` for an idle scope occurrence the issue table gives no idle key. */
function runEnabled(hooks: Hooks, ctx: Ctx, enabled: Enabled, state: State): readonly [UnitKey, Outcome] | null {
  switch (enabled.tag) {
    case EnabledTag.Signal:
      return [enabled.unit, microStep(hooks, ctx, enabled.unit, { tag: CauseTag.Signal, name: signalName(enabled.signal) }, null, root,
        dispatchSignal(hooks, ctx, enabled.signal), { ...state, queuedSignals: orderedErase(state.queuedSignals, enabled.unit, compareUnitKey) })];
    case EnabledTag.Token:
      return [enabled.unit, moveToken(hooks, ctx, enabled.unit, enabled.token, takeToken(state, enabled.unit))];
    case EnabledTag.Idle: {
      const { scope } = enabled;
      const idling = idleUnit(state.issued, scope.id);
      return idling === null ? null : [idling, microStep(hooks, ctx, idling, { tag: CauseTag.Idle, scope: scope.id }, scope.element, scope.id,
        (current) => completeIdleScope(hooks, ctx, scope, current), state)];
    }
  }
  return assertNever(enabled);
}

/**
 * Lean's `fireJoin`: fire the join slot `slot` of a round in its turn, as the unit its offer runs under (`offerUnit`),
 * journalled with the `idle` cause of the join's scope occurrence. Its offer is computed on `state`, where the round's
 * earlier firings left their own arrivals consumed and their completions queued; a slot that no longer fires there is an
 * invariant failure, since a firing takes no other slot's arrivals and adds no position.
 */
function fireJoin(hooks: Hooks, ctx: Ctx, slot: SlotKey, state: State): Result<readonly [UnitKey, State]> {
  const offer = offerSlot(hooks, ctx, state, slot);
  if (!offer.ok) return failedWith(offer.failure);
  if (offer.value === null) return semanticFailure(SemanticCause.Invariant, "ready-join-refused");
  const { gateway, scope, unit, state: offered } = offer.value;
  const after = microStep(hooks, ctx, unit, { tag: CauseTag.Idle, scope }, gateway, scope, () => committed(offered), state);
  return after.ok ? committed([unit, after.value] as const) : failedWith(after.failure);
}

/**
 * Signals first, in breadth-first key order (`firstBreadth`), then tokens (`nextIndexed`, read off the token schedule
 * index the loop threads beside the run log), then idle scope occurrences,
 * then the parked joins a quiescent closure offers again, then the instance's completion, once no signal is queued (DC5).
 * The joins ready at one rest are its round (`readyIndexed`), and `round` holds those still to fire: they fire one a step,
 * each its own unit (`fireJoin`), before any signal they queue runs (DC16). Each unit runs under its unit key, and
 * the run log records when it ran; each body reads the settle record of fresh arrivals the loop also threads (`unitCtx`),
 * re-read from each unit's reports (`rereadRuns`). The committed closure's journal and intents are put in run order
 * (`orderJournal`), its issues compacted against `opening`, the state the closure began from before its first
 * micro-step.
 */
function settle(hooks: Hooks, ctx: Ctx, bound: number, opening: State, start: State, unit: UnitKey, choice: Schedule): Outcome {
  // Lean's `settleFrom`: the offer queue starts from the commit's renamed arrivals and the first unit's reports.
  let offers = offerQueueMarkReported(unit, start, offerQueuePending(opening.offerSeed));
  let state = start.reporting === null ? start : { ...start, reporting: null };
  let log = runRecord(emptyRunLog, unit);
  let queue = tokenQueueOf(log, state.queuedTokens);
  let idleIndex = idleRankedSeeded(ctx.program.options.branchSchedule, log, state);
  let runs = seededRuns(ctx.program.options.branchSchedule, log, state);
  let work = closureWorkBound(ctx);
  let batch: UnitKey | null = null;
  let round: readonly SlotKey[] = [];
  for (let fuel = bound; ; fuel -= 1) {
    const schedule = ctx.program.options.branchSchedule;
    if (!instanceStatusIsRunning(state.status)) return orderJournal(schedule, opening, state, log);
    // every unit's body orders the closure's pending positions by the units `log` records (DC13)
    const body = unitCtx(ctx, log, runs);
    const firing = round.length > 0;
    // The unit to run before a round and the finish: a `choose` schedule's pick, or the kernel's own order.
    const chosen: Enabled | undefined = firing ? undefined : chosenUnit(ctx.program.options.branchSchedule, choice, fuel, batch, state, () => idleChecks(state));
    let next: Enabled | undefined = chosen;
    if (next === undefined && !firing) {
      const signalled = firstBreadth(state.queuedSignals);
      let token: readonly [UnitKey, Token] | undefined;
      if (signalled === undefined) [token, queue, idleIndex] = nextIndexed(ctx, log, queue, idleIndex, state);
      let ready: ScopeOccurrence | undefined;
      if (signalled === undefined && token === undefined) [ready, idleIndex] = idleIndexed(body, log, idleIndex, state);
      next = signalled !== undefined ? { tag: EnabledTag.Signal, unit: signalled[0], signal: signalled[1], batch: batchOf(signalled[0]) }
        : token !== undefined ? { tag: EnabledTag.Token, unit: token[0], token: token[1] }
        : ready !== undefined ? { tag: EnabledTag.Idle, scope: ready } : undefined;
    }
    batch = chosen !== undefined && next?.tag === EnabledTag.Signal ? next.batch : null;
    let slot: SlotKey | undefined;
    if (next === undefined) {
      if (!firing) {
        const [ready, kept] = readyIndexed(hooks, body, log, state, offers);
        offers = kept;
        if (!ready.ok) return failedWith(ready.failure);
        round = ready.value;
      }
      round = drawnRound(choice, fuel, round);
      slot = round[0];
      if (slot === undefined && (!idle(state, root) || orderedSize(state.queuedSignals) > 0)) return orderJournal(schedule, opening, state, log);
    }
    // A unit runs: the signal, token or idle check picked, the instance's completion or the round's next join.
    const spent = spend(fuel, work, state);
    if (!spent.ok) return failedWith(spent.failure);
    work = spent.value;
    let stepped: Outcome;
    let ran: UnitKey;
    if (next !== undefined) {
      const run = runEnabled(hooks, body, next, state);
      if (run === null) return semanticFailure(SemanticCause.Invariant, "idle-unit-unkeyed");
      [ran, stepped] = run;
    } else if (slot === undefined) {
      const finish = unitRoot({ tag: UnitRootTag.Idle, scope: root });
      const finished = microStep(hooks, body, finish, { tag: CauseTag.Idle, scope: root }, null, root,
        (current) => committed(endInstance(body, InstanceStatus.Completed, null, current)), state);
      return finished.ok ? orderJournal(schedule, opening, finished.value, runRecord(log, finish)) : finished;
    } else {
      round = round.slice(1);
      const fired = fireJoin(hooks, body, slot, state);
      if (!fired.ok) return failedWith(fired.failure);
      ran = fired.value[0];
      stepped = committed(fired.value[1]);
    }
    if (!stepped.ok) return stepped;
    state = stepped.value;
    log = runRecord(log, ran);
    queue = tokenQueueRan(queue, log, ran, state.queuedTokens);
    idleIndex = idleRankedReported(schedule, idleIndex, log, ran, state);
    runs = rereadRuns(schedule, runs, log, ran, state);
    offers = offerQueueMarkReported(ran, state, offers);
    if (state.reporting !== null) state = { ...state, reporting: null };
  }
}

/** Lean's `boundIdentities` on a settled closure's commit. */
function boundedCommit(ctx: Ctx, settled: Outcome): Outcome {
  return settled.ok ? boundIdentities(ctx.program.options.bounds.instanceIdentityBytes, settled.value) : settled;
}

/**
 * Run an input's transition on a running instance at its logical time `atMs`, then settle. A Timer firing without its own
 * time happens at the deadline it names; a host that wakes later states the later time. The input starts from an empty
 * per-input record (journal, intents, draft and write log), and the records it completes take the compensation counter
 * as it stands as their closure stamp (`State.completionBase`); a committed state holds no draft, which the commit
 * empties (`orderJournal`), or write log, since every micro-step's `conclude` empties it and the registered `cancelled`
 * and `written` hooks it then runs refill none, so emptying them here changes no run.
 */
function onRunning(
  hooks: Hooks, ctx: Ctx, tag: InputTag, issuerAdmitted: boolean, transients: readonly TransientMark[], atMs: number | null,
  before: State | null,
  transition: (state: State) => Outcome, choice: Schedule,
): Outcome {
  if (before === null) return failed(FailureTag.Rejected, "instance-not-started");
  if (!instanceStatusIsRunning(before.status)) return failed(FailureTag.Rejected, "instance-not-running");
  const advanced = advanceClock(atMs, {
    ...before, journal: [], intents: [], transitions: null, offerRounds: null, outboxes: null, draft: emptyDraft, writes: [],
    completionBase: before.nextOrder,
  });
  if (!advanced.ok) return advanced;
  const unit = unitRoot({ tag: UnitRootTag.Input });
  const started = admitHeadThen(hooks, ctx, issuerAdmitted, transients, () => microStep(hooks, ctx, unit, { tag: CauseTag.Input, input: tag }, null, root, transition, advanced.value));
  return started.ok ? boundedCommit(ctx, settle(hooks, ctx, closureBound(ctx), advanced.value, started.value, unit, choice)) : started;
}

/**
 * The root starts a start input fires (`Hooks.startsFired`), its submitted values admitted first and its form
 * (`startForm`) next: values are admitted before any transition reads them, and a Conditional start's predicate reads the
 * submitted variables (`Subscriptions.conditionHolds`), so a value outside the domain rejects the input whole as
 * `value-outside-domain` (PBV-BOUND-01) before any start's trigger is asked, whatever the start choice would answer. The
 * start step and a population's Conditional start evaluation (`conditionalStartVerdict`) both fire starts through it.
 */
export function admittedStartsFired(hooks: Hooks, ctx: Ctx, input: StartInput): Result<readonly ElementId[]> {
  return admitThen(ctx.program.options.bounds, input.variables.map(([, value]) => value), () => {
    const formed = startForm(input);
    return formed.ok ? hooks.startsFired(ctx, input) : failedWith(formed.failure);
  });
}

/**
 * One input, run on `before` in the kernel's own closure order. `null` is the state before the instance starts; only a
 * start applies to it. The start Event's begin runs once the root's Event Sub-Process starts are open (`openRootStart`). Every hook of
 * the input's closure reads its ranking of competing Conditional items and evaluates as its issuer.
 */
export function step(hooks: Hooks, program: Program, before: State | null, input: Input): Outcome {
  return stepUnder(hooks, program, before, input, defaultSchedule);
}

/** `step` with the closure's units picked by `choice` (`Schedule`, K3), which no host passes and the package does not export. */
export function stepUnder(hooks: Hooks, program: Program, before: State | null, input: Input, choice: Schedule): Outcome {
  const ctx = {
    ...issuerContext(hooks, program, input.payload.issuer, input.payload.answers), conditionChoices: input.payload.conditionChoices,
  };
  switch (input.tag) {
    case InputTag.Start: {
      const payload = input.payload;
      if (before !== null) return failed(FailureTag.Rejected, "instance-already-started");
      const fired = admittedStartsFired(hooks, ctx, payload);
      const start = fired.ok ? chooseStart(payload.startEvent, fired.value) : failedWith<ElementId>(fired.failure);
      if (!start.ok) return start;
      const fresh = advanceClock(payload.atMs,
        queueBatch(initial(payload.instanceId, startVariables(program, payload), payload.businessKey), unitRoot({ tag: UnitRootTag.Seed })));
      if (!fresh.ok) return fresh;
      const unit = unitRoot({ tag: UnitRootTag.Input });
      const started = admitHeadThen(hooks, ctx, true, payload.transients ?? [], () => microStep(hooks, ctx, unit, { tag: CauseTag.Input, input: InputTag.Start }, start.value, root,
        (state) => beginRoot(hooks, ctx, start.value, payload.trigger, state), fresh.value));
      return started.ok ? boundedCommit(ctx, settle(hooks, ctx, closureBound(ctx), fresh.value, started.value, unit, choice)) : started;
    }
    case InputTag.Command: {
      const resumed = withTakeOrder(ctx, before, TakeOrder.LastFirst, (state) => commandResumed(ctx, state, input.payload));
      return onRunning(hooks, resumed, input.tag, true, input.payload.transients ?? [], input.payload.atMs, before, (state) => command(hooks, resumed, input.payload, state), choice);
    }
    case InputTag.Deliver: {
      const resumed = withTakeOrder(ctx, before, TakeOrder.LastFirst, (state) => deliveredResumed(hooks, ctx, input.payload, state));
      return onRunning(hooks, resumed, input.tag, true, input.payload.transients ?? [], input.payload.atMs, before, (state) => {
        const target = hooks.delivered(resumed, input.payload, state);
        return target.ok ? fireItem(hooks, resumed, target.value[0], target.value[1], state) : target;
      }, choice);
    }
    case InputTag.TimerFire: {
      const data = input.payload;
      const resumed = withTakeOrder(ctx, before, TakeOrder.LastFirst, (state) =>
        firedResumed(ctx, state, timerItem(ctx, state, data.occurrence)));
      const fired = onRunning(hooks, resumed, input.tag, false, [], data.atMs ?? data.logicalTimeMs, before, (state) => {
        const item = timerItem(resumed, state, data.occurrence);
        return item === null
          ? failed(FailureTag.Rejected, "unknown-timer")
          : fireItem(hooks, resumed, item, { tag: FiredTag.Timer, logicalTimeMs: data.logicalTimeMs }, state);
      }, choice);
      return jobRun(resumed.program.options.continuationFailure, fired, (element, code) =>
        onRunning(hooks, resumed, input.tag, false, [], data.atMs ?? data.logicalTimeMs, before, (state) => jobFailure(hooks, resumed, data, element, code, state), choice));
    }
    case InputTag.EffectResult: {
      const resumed = { ...withTakeOrder(ctx, before, TakeOrder.Declared, (state) => effectResumed(ctx, state, input.payload)), userUnknown: true };
      return effectContinuation(resumed, input.payload, (data) => onRunning(hooks, resumed, InputTag.EffectResult, false, input.payload.transients ?? [], data.atMs, before,
        (state) => deliverEffectResult(hooks, resumed, data, state), choice));
    }
    case InputTag.CancelInstance:
      return onRunning(hooks, ctx, input.tag, true, [], input.payload.atMs, before, (state) => cancelInstance(hooks, ctx, input.payload, state), choice);
  }
  return assertNever(input);
}
