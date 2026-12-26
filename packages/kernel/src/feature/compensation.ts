/**
 * Compensation and Transaction cancellation, transcribed from `Kernel/Feature/Compensation.lean`.
 *
 * Owns `FeatureSlots.compensation`. An Activity or Scope with a compensation handler that completes is retained in the
 * scope occurrence it completed in, together with the context its handler restores: for a Sub-Process whose handler is a
 * Compensation Event Sub-Process, its own variables as they were when it completed ("snapshot data … associated with the
 * parent Activity", BPMN 2.0.2 §13.5.5; CIB copies only them, `CompensationUtil.java:118-124`), and for an instance of a
 * Multi-Instance Sub-Process also the locals of its own iteration scope occurrence whose names those lack, its item and
 * `loopCounter` ("for each instance the dedicated snapshot is restored", §13.5.5; CIB-DEV-0014); every other name the
 * handler reads live through its context's chain (D9), and a write to a restored name lands in the context's copy. A
 * boundary handler restores none.
 *
 * A trigger (`Signal.compensate`) takes every record visible from its scope occurrence (`visibleScopes`), or its
 * target's, and runs their handlers, each begun in a context scope occurrence of its own inside that one, holding the
 * restored context, with continuation `compensation`. Order (§13.5.5): when A's record completed before B's, a Sequence
 * Flow from A or from a boundary Event of A to B, a name B reads that A can write, or A and B being records of one
 * subject makes B's handler complete before A's starts (`precedes`); handlers without such a dependency run
 * concurrently, so every pending handler none of whose successors is still pending or running starts at once, in
 * program order. Once the last handler has completed, the trigger continues as its thrower asked.
 *
 * Under `ImplicitCompensation.EverySubProcess` (I5) a completed Sub-Process without a handler that holds records is
 * retained as one group record without a handler: compensating it runs its children as a nested run in a context
 * holding the Sub-Process's own variables, which resumes the outer run once they all completed (`RunEndTag.Group`).
 *
 * A handler that an Error leaves uncaught fails the process instance: every token, item and occurrence is removed and
 * the failure is published. BPMN 2.0.2 §13.3.2 leaves this open; it is the interpretation COMPH-FAIL-01 of the trigger
 * account.
 */
import { programJobPrioritySource,
  CancelledInstanceCompensation,
  ImplicitCompensation,
  BranchSchedule,
  assertNever,
  elementActivity,
  elementEnvelope,
  elementHeader,
  elementScope,
  mergeSort,
  programElement,
  programStandsHandler,
  scopeKindStart,
  type ElementId,
  type Program,
} from "../il/types.js";
import { laterReads, meets, subjectData } from "../il/footprint.js";
import { beginsAfter, beginsOnce, flowReaches, structurallyBefore } from "../il/paths.js";
import {
  scopeOccurrenceParent,
  ContinuationTag,
  FailureTag,
  ResumeTag,
  RunEndTag,
  SignalTag,
  WriteRule,
  beginRequest,
  committed,
  compensationsHeld,
  compensationsHolder,
  compensationsRestoredIn,
  completeSignal,
  enterScope,
  recordSnapshot,
  eventFrame,
  openHandlerJob,
  failed,
  failedWith,
  idle,
  instanceOf,
  keyOf,
  publishedIn,
  issuePosition,
  compareIssue,
  orderedErase,
  orderedEntries,
  orderedFilter,
  orderedGetD,
  orderedGet,
  orderedHas,
  orderedInsert,
  orderedValues,
  type Issue,
  type Records,
  compareScopeOccurrenceId,
  signal,
  type Compensable,
  compensationsRetainedWithin,
  type CompensationRun,
  type InstanceFailure,
  type Occurrence,
  type OccurrenceName,
  type Origin,
  type Outcome,
  type Result,
  type Resume,
  type Signal,
  type ScopeOccurrence,
  type ScopeOccurrenceId,
  type State,
  SemanticCause,
  semanticFailure, type OccurrenceId, ownVariableSet, insertVariableIfNew, variableList,
  ActivationRole,
  compareOccurrenceName,
  calledRoot,
  exitOrigin,
  exitOwner,
  RaisedTag,
  scopeSegments,
  scopeOf,
  compensationsGet, orderedFind,
  orderedSize, ownedBy,
  roleMember, type OccurrenceKey,
  activationRoleIsBody,
  activationRoleIsElement,
  activationRoleIsJob,
  activationRoleSharesCounter,
  spelledRole,
  cancelsInstances,
  lookupRun,
  outputValues,
} from "../state.js";
import { scopeRole, ScopeRole, ctxPositionLe, runsAsInstance, evalContext, inside, interruptedIn, jobPriority, leaveScope, type Ctx } from "../hooks.js";
import { dropRuns, eraseRun, retain, startRun, storeRun, unholdRun } from "../state/summarized.js";
import { begunChildren, childRecords, keptRecords, recordsOf } from "./compensation/kept.js";

/** The scope occurrence of the Scope element `occurrence` is; a Call's or Activity's owned scope holds no records that outlive it. */
function ownedScope(ctx: Ctx, occurrence: Occurrence, state: State): ScopeOccurrence | null {
  const element = programElement(ctx.program, occurrence.element);
  if (element === null || elementScope(element) === null) return null;
  return ownedBy(state, occurrence.id)[0] ?? null;
}

/**
 * Whether `occurrence` is an instance of a Multi-Instance Activity: it completes in its own iteration scope
 * occurrence, the one `Iteration.active` names, holding its item and, under `cibLocals`, its `loopCounter`.
 */
function isInstance(occurrence: Occurrence, state: State): boolean {
  return runsAsInstance(state, occurrence.element, occurrence.scope);
}

/**
 * Whether `occurrence` is the body of a loop that may not be compensated, since its end cancels instances it began
 * (BPMN 2.0.2 §13.3.7; CIB-INT-0048). Its run still stands: the pipeline removes it with the occurrence, after
 * `Hooks.completed`.
 */
function cancelledInstances(ctx: Ctx, occurrence: Occurrence, state: State): boolean {
  const selected = ctx.program.options.cancelledInstanceCompensation;
  switch (selected) {
    case CancelledInstanceCompensation.NotCompensable: {
      const run = lookupRun(state.slots.multiInstances, occurrence.id);
      return run !== null && cancelsInstances(run);
    }
    case CancelledInstanceCompensation.Compensable:
      return false;
  }
  return assertNever(selected);
}

/**
 * Where a completion retains its record, and with which handler (D6, I9): an instance of a Multi-Instance Activity
 * completes in its own iteration scope occurrence, which `MultiInstance.instanceCompleted` leaves, so a Sub-Process
 * instance's record goes to that occurrence's parent, the body's instance-holding `MultiInstanceRun.scope`, and a Task
 * or Call instance retains none (`null`), since §13.5.5 compensates a Multi-Instance Activity "only once", by its body's
 * record; a completed Multi-Instance Sub-Process body retains the group of its instance records without the handler,
 * which they carry (§10.7.2: compensation "individually triggers compensation for all instances"). A body that ends
 * while instances it began still run retains none under `NotCompensable` (`cancelledInstances`), so its instances'
 * records go with the scope occurrence it owns. A Sub-Process an interrupting Event Sub-Process ended retains none, since
 * it never completed (`interruptedIn`, §13.3.2).
 */
function placement(ctx: Ctx, occurrence: Occurrence, state: State): readonly [ElementId | null, ScopeOccurrenceId] | null {
  const element = programElement(ctx.program, occurrence.element);
  const envelope = element === null ? null : elementEnvelope(element);
  // Admission admits at most one handler (`compensation.handlerCount`).
  const handler = envelope?.compensationHandlers[0] ?? null;
  const looping = (envelope?.multiInstance ?? null) !== null;
  const isScope = element !== null && elementScope(element) !== null;
  // A job's anchor stands for no activity instance; its element's own completion retained the record already.
  if (activationRoleIsJob(occurrence.role) || interruptedIn(state, occurrence.id)) return null;
  if (isInstance(occurrence, state)) {
    if (!isScope) return null;
    return [handler, scopeOccurrenceParent(scopeOf(state, occurrence.scope)) ?? occurrence.scope];
  }
  if (cancelledInstances(ctx, occurrence, state)) return null;
  if (looping && isScope) return [null, occurrence.scope];
  return [handler, occurrence.scope];
}

/**
 * `Hooks.completed`, before the pipeline disposes of the owned scope: a completed Scope's inner records stay
 * compensable (BPMN 2.0.2 §13.5.5). A Scope with a handler keeps them as the children its handler may trigger; one
 * without keeps them as a group under `ImplicitCompensation.EverySubProcess` (I5) or as a Multi-Instance body (I9),
 * else they move to the parent. A Compensation Event Sub-Process, the handler inside its subject, and a group restore
 * the completed Scope's own variables ("snapshot data"), and for a Multi-Instance Sub-Process instance also the locals
 * of its own iteration scope occurrence whose names those lack, its item and, under `cibLocals`, its `loopCounter`
 * (§13.5.5: "for each instance the dedicated snapshot is restored"; §10.3.8 assigns both to each inner instance); a
 * boundary handler restores none (§13.5.5: it "can only perform black-box compensation"), so it reads the item live.
 */
/**
 * Lean's `retainedBefore`: the order the readers of the retained records take them in, never their storage order; under
 * `DeclarationDepthFirst` by completion, through the closure's position order (DC13).
 */
function retainedBefore(ctx: Ctx, state: State): (record: Compensable, other: Compensable) => boolean {
  switch (ctx.program.options.branchSchedule) {
    case BranchSchedule.DeclarationDepthFirst: {
      const notAfter = ctxPositionLe(ctx, state);
      return (record, other) => notAfter(record.completion, other.completion);
    }
    case BranchSchedule.OrderInvariant:
      return (record, other) => {
        const name = (key: OccurrenceKey): OccurrenceName =>
          ({ processInstanceId: key.processInstanceId, element: key.element, activation: key.activation, ...roleMember(key.role) });
        const order = compareOccurrenceName(name(record.occurrence), name(other.occurrence));
        return order < 0 || (order === 0 && (activationRoleIsElement(record.occurrence.role) || activationRoleIsBody(other.occurrence.role)));
      };
  }
  return assertNever(ctx.program.options.branchSchedule);
}

export function completed(ctx: Ctx, occurrence: Occurrence, state: State): Outcome {
  const placed = placement(ctx, occurrence, state);
  if (placed === null) return committed(state);
  const [handler, target] = placed;
  const owned = ownedScope(ctx, occurrence, state);
  const compensation = state.slots.compensation;
  const inner = mergeSort(owned === null ? [] : compensationsRetainedWithin(compensation, [owned.id]), retainedBefore(ctx, state));
  // Moving no record leaves the retained records unwritten, so the commit renames none of them (`retain`'s mark).
  if (handler === null && inner.length === 0) return committed(state);
  const element = programElement(ctx.program, occurrence.element);
  const body = ((element === null ? null : elementEnvelope(element))?.multiInstance ?? null) !== null;
  const grouped = (ctx.program.options.implicitCompensation === ImplicitCompensation.EverySubProcess || body) && inner.length > 0;
  const taken = inner.map((record) => record.completion);
  if (handler === null && !grouped) {
    return committed(retain(state, taken, inner.map((record) => ({ ...record, scope: target }))));
  }
  const [issued, completion] = issuePosition(state);
  const handlerElement = handler === null ? null : programElement(ctx.program, handler);
  const inside = handler === null || (handlerElement !== null && elementHeader(handlerElement).parent === occurrence.element);
  const locals = (scope: ScopeOccurrenceId): Compensable["snapshot"] => ownVariableSet(issued, scope);
  const own = owned === null ? null : locals(owned.id);
  const iteration = isInstance(occurrence, issued) ? variableList(locals(occurrence.scope)) : [];
  const snapshot = !inside ? null : iteration.reduce((kept, [name, value]) => insertVariableIfNew(kept, name, value), own);
  const record: Compensable = {
    subject: occurrence.element, handler, scope: target, occurrence: keyOf(issued, occurrence), completion, closure: issued.completionBase, rank: ctx.issueRank(issued.issued, completion), snapshot,
    children: childRecords(inner.flatMap(keptRecords)),
  };
  return committed(retain(issued, taken, [record]));
}

/** Lean's `rankBefore`: whether a completion's place in its closure's run order (`Compensable.rank`) comes strictly first. */
function rankBefore(rank: readonly [number, number], other: readonly [number, number]): boolean {
  return rank[0] < other[0] || (rank[0] === other[0] && rank[1] < other[1]);
}

/**
 * Whether `record` completed before `other` in the order §13.5.5 reads: a record of an earlier closure first; of one
 * closure the one of the earlier place in the closure's run order (`rank`, DC13), which under `DeclarationDepthFirst`
 * is the order they completed in, as CIB numbers them, and under `OrderInvariant` ties; and of one place the one whose
 * subject the other's structurally follows (`structurallyBefore`, DC15 (c), candidate (iii)), so under
 * `OrderInvariant` no schedule changes it, and two records the structural order leaves unordered, one subject's
 * included, have no order (I1 (d)). The schedule's choice is `Ctx.issueRank`'s, made where the record is stamped.
 */
function completedBefore(ctx: Ctx, record: Compensable, other: Compensable): boolean {
  return record.closure < other.closure || (record.closure === other.closure &&
    (rankBefore(record.rank, other.rank) ||
      (record.rank[0] === other.rank[0] && record.rank[1] === other.rank[1] && structurallyBefore(ctx.program, record.subject, other.subject))));
}

/**
 * Whether `reader` read nothing `writer` wrote in a process instance: `reader` begins there once (`beginsOnce`) and `writer` only
 * after it (`beginsAfter`), so what it read as it began was there before, and `writer` writes nothing it may read later
 * (`laterReads`). It asks the program only: a record's activation number changes as its closure commits, and the order may not.
 */
function readsBefore(program: Program, reader: ElementId, writer: ElementId): boolean {
  return beginsOnce(program, reader) && beginsAfter(program, reader, writer) && !meets(laterReads(program, reader), subjectData(program, writer).writes);
}

/**
 * `record`'s subject ran before `other`'s in a way §13.5.5 orders, so `other`'s handler completes before `record`'s
 * starts: (b) a Sequence Flow path (`flowReaches`) leads from a boundary Event attached to `record`'s subject to
 * `other`'s, a different one, whose record may complete while the subject still runs; or `record` completed first
 * (`completedBefore`) and (a) a Sequence Flow path leads from its subject to `other`'s, (c) `other`'s subject reads a
 * name `record`'s can write (`subjectData`), or (d) both are records of one subject. (c) leaves out what `other` cannot have read
 * (`readsBefore`).
 */
function precedes(ctx: Ctx, record: Compensable, other: Compensable): boolean {
  const subject = programElement(ctx.program, record.subject);
  const boundaries = ((subject === null ? null : elementEnvelope(subject))?.boundaries ?? []).map((boundary) => boundary.id);
  return (record.subject !== other.subject && flowReaches(ctx.program, boundaries, other.subject)) ||
    (completedBefore(ctx, record, other) &&
      (record.subject === other.subject || flowReaches(ctx.program, [record.subject], other.subject) ||
        (!readsBefore(ctx.program, other.subject, record.subject) && meets(subjectData(ctx.program, other.subject).reads, subjectData(ctx.program, record.subject).writes))));
}

function position(ctx: Ctx, element: ElementId): number {
  const index = ctx.program.elements.findIndex((candidate) => elementHeader(candidate).id === element);
  return index < 0 ? ctx.program.elements.length : index;
}

/**
 * The recursion bound of `advance` for a unit of the run in, or holding a context in, `scope`: a nested run starts at
 * most once per element nesting level, and a run's end resumes at most the runs whose contexts hold it, each in the
 * parent of the scope occurrence of the one it resumes from, so at most `scope`'s depth of them. It reads that run's own
 * key, never the other runs, so no compensation unit's footprint meets every other's (K0.12).
 */
function runBound(ctx: Ctx, scope: ScopeOccurrenceId): number {
  return 2 * (ctx.program.elements.length + scopeSegments(scope).length) + 2;
}

/**
 * Whether `run` is the one `trigger` started in `scope`. Two runs may share a scope occurrence (#103), never a trigger
 * there: a nested group run has a context of its own.
 */
function isRun(scope: ScopeOccurrenceId, trigger: OccurrenceName): (run: CompensationRun) => boolean {
  return (run) => run.scope === scope && compareOccurrenceName(run.trigger, trigger) === 0;
}

/**
 * Lean's `joinsOf`: the completion positions of `records` whose handler waits for two or more of the others (`precedes`),
 * each with its readiness ordinal, its place among them in `records`' order, the run's record order (`retainedBefore`):
 * their start is readiness work under `orderInvariant` (DC30, `CompensationRun.joins`).
 */
function joinsOf(ctx: Ctx, state: State, records: readonly Compensable[]): Records<number> {
  return records.filter((record) => records.filter((other) => precedes(ctx, record, other)).length >= 2)
    .reduce<Records<number>>((joins, record, ordinal) => orderedInsert(joins, record.completion, ordinal, compareIssue), null);
}

/** Lean's `unhold`: `state` with the handler context `context` no longer running in `owner`. */
function unhold(context: ScopeOccurrenceId, owner: CompensationRun, state: State): State {
  return unholdRun(state, owner.scope, owner.trigger, context);
}

/** Lean's `leaveContext`: `state` with the handler context `context` left and no longer running in `owner`. */
function leaveContext(ctx: Ctx, context: ScopeOccurrenceId, owner: CompensationRun, state: State): State {
  return unhold(context, owner, leaveScope(state, ctxPositionLe(ctx, state), context));
}

/**
 * Lean's `newlyReady`: the joins of `run` that may start and whose readiness is not yet queued, under `orderInvariant`
 * (DC30): each starts in a readiness unit of its own, keyed by its readiness ordinal in the joins, in that order, never in
 * whichever handler's completion the closure ran last; none under `declarationDepthFirst`, where CIB starts it in the
 * operation that ends its last predecessor.
 */
function newlyReady(ctx: Ctx, state: State, run: CompensationRun): readonly Issue[] {
  switch (ctx.program.options.branchSchedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return [];
    case BranchSchedule.OrderInvariant: {
      const remaining = [...orderedValues(run.pending), ...orderedValues(run.running)];
      const newly = orderedValues(run.pending).filter((record) => orderedHas(run.joins, record.completion, compareIssue) &&
        !orderedHas(run.readied, record.completion, compareIssue) && !remaining.some((other) => precedes(ctx, record, other)))
        .map((record) => record.completion);
      const ordinal = (completion: Issue): number => orderedGetD(run.joins, completion, compareIssue, 0);
      return mergeSort(newly, (completion, other) => ordinal(completion) <= ordinal(other));
    }
  }
  return assertNever(ctx.program.options.branchSchedule);
}

/** Lean's `marked`: `run` with the joins that may now start marked readied (`newlyReady`). */
function marked(ctx: Ctx, state: State, run: CompensationRun): CompensationRun {
  return { ...run, readied: newlyReady(ctx, state, run).reduce((readied, completion) => orderedInsert(readied, completion, true as const, compareIssue), run.readied) };
}

/** Lean's `joinReady`: the readiness signal of the join of completion position `completion` in `run`, at its readiness ordinal (`newlyReady`). */
function joinReady(run: CompensationRun, completion: Issue): Signal {
  return { tag: SignalTag.CompensationReady, scope: run.scope, trigger: run.trigger, ordinal: orderedGetD(run.joins, completion, compareIssue, 0) };
}

/**
 * Under `orderInvariant`, whether leaving the handler or group context `context` ends `owner`, the run holding it:
 * nothing else of it is pending or running, so its end, which lands in whichever of its handlers the closure completed
 * last (probe P17 W2), runs as a readiness unit of its own, at the joins' size (`Signal.compensationReady`); the run
 * holds the left context as running until then, so between the two it is neither settled nor ended. Never under
 * `declarationDepthFirst`, where CIB goes on in the operation that ends the last handler: it signals the waiting thrower
 * there (`PvmExecutionImpl.java:415-426`), which leaves once no compensating execution remains
 * (`CompensationEventActivityBehavior.java:66-77`).
 */
function endsRun(ctx: Ctx, context: ScopeOccurrenceId, owner: CompensationRun): boolean {
  switch (ctx.program.options.branchSchedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return false;
    case BranchSchedule.OrderInvariant:
      return orderedSize(owner.pending) === 0 && orderedSize(orderedErase(owner.running, context, compareScopeOccurrenceId)) === 0;
  }
  return assertNever(ctx.program.options.branchSchedule);
}

/** Lean's `holdEnd`: `context` left and its run's end queued as readiness work, the context held until then (`endsRun`). */
function holdEnd(ctx: Ctx, context: ScopeOccurrenceId, owner: CompensationRun, state: State): State {
  return signal(leaveScope(state, ctxPositionLe(ctx, state), context),
    { tag: SignalTag.CompensationReady, scope: owner.scope, trigger: owner.trigger, ordinal: orderedSize(owner.joins) });
}

/**
 * Begin `record`'s handler in a new context scope occurrence inside `scope`, where the records of its children become
 * the ones a throw inside the handler compensates. A group (I5) runs its children instead, as a nested run of that
 * context, which resumes the run in `scope` once they all completed (`RunEndTag.Group`). The context's snapshot is
 * recorded once it began, a fact no later step of the begin reads.
 */
function beginHandler(
  ctx: Ctx, trigger: OccurrenceName, scope: ScopeOccurrenceId, state: State, record: Compensable, fuel: number,
): Result<readonly [State, ScopeOccurrenceId]> {
  if (fuel === 0) return semanticFailure(SemanticCause.Invariant, "compensation-run-depth");
  const handler = record.handler;
  if (handler === null) {
    const [entered, context] = enterScope(state, record.subject, scope, variableList(record.snapshot), null);
    const pending = mergeSort(begunChildren(record, context), retainedBefore(ctx, entered));
    const nested: CompensationRun = {
      trigger, scope: context, pending: recordsOf(pending), running: null, leave: null, onEnd: { tag: RunEndTag.Group },
      joins: joinsOf(ctx, entered, pending), readied: null,
    };
    const advanced = advance(ctx, context, trigger, storeRun(entered, nested), fuel - 1);
    return advanced.ok ? committed([recordSnapshot(advanced.value, record.occurrence, record.snapshot), context]) : advanced;
  }
  const element = programElement(ctx.program, handler);
  if (element === null) return semanticFailure(SemanticCause.Invariant, "compensation-handler-missing");
  if (elementActivity(element) === null && elementScope(element) === null) {
    return semanticFailure(SemanticCause.Invariant, "compensation-handler-not-activity");
  }
  const [entered, context] = enterScope(state, handler, scope, variableList(record.snapshot), null);
  const children = begunChildren(record, context);
  const stored = retain(entered, [], children);
  // R-07: a Compensation Event Sub-Process marked `asyncBefore` stands its job in the context, where CIB's compensating
  // execution holds it before the Event Sub-Process's scope exists; the job's run begins the handler there (`fireJob` in
  // `feature/subscriptions.ts`). R-43: CIB evaluates the job's priority as it creates the job on that execution, whose
  // variables are the snapshot the context holds.
  const stands = programStandsHandler(ctx.program, handler);
  const priority = stands
    ? jobPriority(ctx, evalContext(stored, ctx.program, context), programJobPrioritySource(ctx.program, handler, false))
    : committed(null);
  if (!priority.ok) return failedWith(priority.failure);
  const begun = stands ? openHandlerJob(stored, stored.logicalTimeMs, priority.value, handler, context)[0] : signal(stored, {
    tag: SignalTag.Begin,
    request: beginRequest({
      element: handler, scope: context, continuation: { tag: ContinuationTag.Compensation, home: publishedIn(stored, ctx.program, scope) },
    }),
  });
  return committed([recordSnapshot(begun, record.occurrence, record.snapshot), context]);
}

/** What an ended run in `scope` does for its thrower: nothing where none waits. */
function resumeThrower(state: State, scope: ScopeOccurrenceId, resume: Resume | null): Outcome {
  if (resume === null) return committed(state);
  switch (resume.tag) {
    case ResumeTag.Complete:
      return committed(signal(state, completeSignal(resume.occurrence, resume.leave, outputValues([]), WriteRule.Outward)));
    case ResumeTag.Occur:
      return committed(signal(state, {
        tag: SignalTag.Occur,
        element: resume.element,
        scope: resume.scope,
        leave: resume.leave,
        writes: [],
        rule: WriteRule.Outward,
      }));
    case ResumeTag.Raise: {
      const owner = exitOwner(state, scope);
      if (owner === null) return semanticFailure(SemanticCause.Invariant, "compensation-exit-owner-missing");
      return committed(signal(state, {
        tag: SignalTag.Raise,
        event: { tag: RaisedTag.Error, code: resume.code, message: resume.message },
        origin: exitOrigin(owner, resume.decided),
      }));
    }
  }
  return assertNever(resume);
}

/** What the ended run `run` does next (`CompensationRun.onEnd`), a group's nested run leaving its own scope occurrence. */
function endRun(ctx: Ctx, state: State, run: CompensationRun, fuel: number): Outcome {
  switch (run.onEnd.tag) {
    case RunEndTag.Resume:
      return resumeThrower(state, run.scope, run.onEnd.waiting);
    case RunEndTag.Group: {
      if (!idle(state, run.scope)) return semanticFailure(SemanticCause.Invariant, "compensation-context-left-busy");
      // Some run holds the context where the queued readiness work fits its run (Lean's `hooks_find_runs`, under
      // `ReadinessFits`), which the state alone does not say, so unlike `advance`'s lookup this one stays a check.
      const owner = compensationsHolder(state.slots.compensation, run.scope);
      return owner === null ? semanticFailure(SemanticCause.Invariant, "compensation-run-missing") : release(ctx, run.scope, owner, state, fuel);
    }
  }
  return assertNever(run.onEnd);
}

/**
 * Start every pending handler of the run `trigger` started in `scope` that no pending or running handler of that run
 * succeeds, but a join whose readiness is queued, and queue the readiness of every join that may now start
 * (`newlyReady`); once none is pending or running, end the run: cancel the occurrence it leaves, if any, then do
 * what `onEnd` says, a group's nested run leaving the group's context, its own scope occurrence (`release`). Another run
 * in the same scope neither delays nor ends it.
 * Leaving a group's context that still holds anything but what the run left there is the invariant failure
 * `compensation-context-left-busy`, never a silent drop of that work: a context stands for a completed subject's place,
 * where no path may run, and admission and the search refuse every entrance into one (`compensation.handlerBoundary`,
 * `propagation/candidates.ts` `contextCatcher`).
 */
function advance(ctx: Ctx, scope: ScopeOccurrenceId, trigger: OccurrenceName, state: State, fuel: number): Outcome {
  if (fuel === 0) return semanticFailure(SemanticCause.Invariant, "compensation-run-depth");
  const compensation = state.slots.compensation;
  const found = compensationsGet(compensation, { scope, trigger });
  if (found === null) return semanticFailure(SemanticCause.Invariant, "compensation-run-missing");
  const newly = newlyReady(ctx, state, found);
  const run = marked(ctx, state, found);
  const remaining = [...orderedValues(run.pending), ...orderedValues(run.running)];
  const startable = (record: Compensable): boolean =>
    !orderedHas(run.readied, record.completion, compareIssue) && !remaining.some((other) => precedes(ctx, record, other));
  const ready = orderedValues(run.pending).filter(startable);
  if (orderedSize(run.pending) === 0 && orderedSize(run.running) === 0) {
    const ended = eraseRun(state, scope, trigger);
    const left = run.leave === null ? ended : signal(ended, { tag: SignalTag.Cancel, occurrence: run.leave });
    return endRun(ctx, left, run, fuel - 1);
  }
  // dynamic-only(interpretation CIB-INT-0047): a dependency cycle needs the retained set, which depends on the run.
  if (ready.length === 0 && orderedSize(run.running) === 0 && orderedSize(run.readied) === 0) return failed(FailureTag.Unsupported, "compensation-dependency-cycle");
  const ordered = mergeSort(ready, (left, right) =>
    position(ctx, left.subject) < position(ctx, right.subject) ||
    (position(ctx, left.subject) === position(ctx, right.subject) && ctxPositionLe(ctx, state)(right.completion, left.completion)));
  let current = state;
  let started = run.running;
  for (const record of ordered) {
    const begun = beginHandler(ctx, run.trigger, scope, current, record, fuel - 1);
    if (!begun.ok) return begun;
    current = begun.value[0];
    started = orderedInsert(started, begun.value[1], record, compareScopeOccurrenceId);
  }
  // A group's nested run joined the runs while its handlers began.
  const updated: CompensationRun = {
    ...run, pending: orderedFilter(run.pending, (record) => !startable(record)), running: started,
  };
  const stored = storeRun(current, updated);
  return committed(newly.reduce((queued, completion) => signal(queued, joinReady(run, completion)), stored));
}

/**
 * The handler or group that ran in `context` is done: the context is left and `owner`, the run holding it, starts what
 * that releases, or queues its end as readiness work where that ends it (`endsRun`). A caller finds `owner` by the
 * context and never by its scope, which a second run may share (#103).
 */
function release(ctx: Ctx, context: ScopeOccurrenceId, owner: CompensationRun, state: State, fuel: number): Outcome {
  if (fuel === 0) return semanticFailure(SemanticCause.Invariant, "compensation-run-depth");
  return endsRun(ctx, context, owner)
    ? committed(holdEnd(ctx, context, owner, state))
    : advance(ctx, owner.scope, owner.trigger, leaveContext(ctx, context, owner, state), fuel - 1);
}

/**
 * The scope occurrences whose records a throw in `scope` sees (I2, D15): the Activities "visible" from it, those at its
 * own level or, from a Compensation Event Sub-Process, in the Sub-Process containing it (BPMN 2.0.2 Tables 10.88 and
 * 10.89). The walk goes outward from `scope` through the throw's own frame (`eventFrame`), which is no level of the process,
 * and Event Sub-Process occurrences up to and including the first scope occurrence of another kind, as CIB's does
 * (`CompensationUtil.java:184-206`); a compensation handler's context ends it, included, since `beginHandler` moved the
 * records of the handler's subject there.
 */
function visibleScopes(program: Program, state: State, scope: ScopeOccurrenceId): ScopeOccurrenceId[] {
  const go = (fuel: number, id: ScopeOccurrenceId): ScopeOccurrenceId[] => {
    if (fuel === 0) return [];
    const entry = scopeOf(state, id);
    const element = entry?.element == null ? null : programElement(program, entry.element);
    const payload = element === null ? null : elementScope(element);
    const eventSubProcess = payload !== null && scopeKindStart(payload[1].kind) !== null;
    const parent = scopeOccurrenceParent(entry);
    if (parent === null) return [id];
    const passed = eventSubProcess || (entry !== null && eventFrame(program, entry));
    return scopeRole(state, id) !== ScopeRole.CompensationHandler && passed ? [id, ...go(fuel - 1, parent)] : [id];
  };
  return go(orderedSize(state.scopes) + 1, scope);
}

/**
 * Lean's `coveredScopes`: the scope occurrences whose records a run that `trigger` starts in `scope` takes: an Error
 * exit's (R-22), whose trigger is issued on the `errorExit` counter, only the level the Error leaves, "all contained
 * Activities of that Sub-Process" (BPMN 2.0.2 §10.7.3), per left occurrence and across levels innermost first, so an
 * Event Sub-Process the Error leaves never takes the records of a parent its catch keeps (INTERP-R-22-Q1); a throw
 * every scope it sees (`visibleScopes`, D15), which is no level an Error leaves.
 */
function coveredScopes(program: Program, state: State, scope: ScopeOccurrenceId, trigger: OccurrenceName): ScopeOccurrenceId[] {
  return activationRoleSharesCounter(spelledRole(trigger), ActivationRole.ErrorExit) ? [scope] : visibleScopes(program, state, scope);
}

/**
 * `Signal.compensate`: take into a new run in `scope` every record its trigger covers (`coveredScopes`), or only
 * `activity`'s when one is named (I3). A run in progress does not hold it back: the records that run claimed, pending
 * ones included, are Compensating from its trigger (BPMN 2.0.2 §13.5.5, Figure 13.2) and no longer retained, so the
 * new run takes only what is left, an empty set included (COMPH-EXCLUSIVE-01, #103).
 */
export function compensate(
  ctx: Ctx,
  scope: ScopeOccurrenceId,
  activity: ElementId | null,
  trigger: OccurrenceName,
  leave: OccurrenceId | null,
  resume: Resume | null,
  state: State,
): Outcome {
  const compensation = state.slots.compensation;
  const covered = coveredScopes(ctx.program, state, scope, trigger);
  const selected = mergeSort(compensationsRetainedWithin(compensation, covered)
    .filter((record) => activity === null || activity === record.subject), retainedBefore(ctx, state));
  return advance(ctx, scope, trigger,
    startRun(state, { trigger, scope, pending: recordsOf(selected), running: null, leave, onEnd: { tag: RunEndTag.Resume, waiting: resume }, joins: joinsOf(ctx, state, selected), readied: null }),
    runBound(ctx, scope));
}

/**
 * `Hooks.handlerCompleted`: the handler's context, the scope occurrence it began in, is left and the run holding that
 * context starts what that releases; the context, not a run's scope, names the run, since two runs of one scope share it.
 * A run that leaving it ends queues its end as readiness work instead (`endsRun`). A context that still holds anything
 * once its handler completed is the invariant failure `compensation-context-left-busy`, as in `advance`. No run holds the
 * context once a catcher that interrupts the run's scope occurrence has decided (`dropWithin`): the handler then ends
 * while its removal is still queued, work an interruption overtakes, which `stale` refuses with the same code.
 */
export function handlerCompleted(ctx: Ctx, occurrence: Occurrence, state: State): Outcome {
  if (!idle(state, occurrence.scope)) return semanticFailure(SemanticCause.Invariant, "compensation-context-left-busy");
  const owner = compensationsHolder(state.slots.compensation, occurrence.scope);
  // dynamic-only(mechanism CIB-LIM-0055): whether a run still holds the context depends on what was raised meanwhile.
  if (owner === null) return failed(FailureTag.Unsupported, "interrupted-before-wait");
  return release(ctx, occurrence.scope, owner, state, runBound(ctx, occurrence.scope));
}

/**
 * `Signal.compensationReady`: the readiness work at `ordinal` of the run `trigger` started in `scope` (DC30). Below the
 * joins' length it begins the join there, which waited for two or more of the run's handlers, all done; at it the run
 * ends, releasing the context it held (`endsRun`). A join some pending or running handler of the run still blocks is an
 * invariant failure: none starts after the join was readied. A run that went meanwhile, dropped by a catcher that
 * interrupts `scope` (`dropWithin`), is work an interruption overtakes, as in `handlerCompleted`.
 */
export function ready(ctx: Ctx, scope: ScopeOccurrenceId, trigger: OccurrenceName, ordinal: number, state: State): Outcome {
  const owner = compensationsGet(state.slots.compensation, { scope, trigger });
  // dynamic-only(mechanism CIB-LIM-0055): whether the run still stands depends on what was raised meanwhile.
  if (owner === null) return failed(FailureTag.Unsupported, "interrupted-before-wait");
  const completion = orderedEntries(owner.joins).find(([, at]) => at === ordinal)?.[0];
  if (completion === undefined) {
    const [held, ...others] = orderedEntries(owner.running);
    if (held === undefined || others.length > 0) return semanticFailure(SemanticCause.Invariant, "compensation-end-unheld");
    return advance(ctx, scope, trigger, unhold(held[0], owner, state), runBound(ctx, scope));
  }
  const record = orderedGet(owner.pending, completion, compareIssue);
  if (record === undefined) return semanticFailure(SemanticCause.Invariant, "compensation-join-missing");
  if (!orderedHas(owner.readied, completion, compareIssue)) return semanticFailure(SemanticCause.Invariant, "compensation-join-unreadied");
  // No handler joins a run once it began, so a readied join stays unblocked; the order law rests on this check.
  const remaining = [...orderedValues(owner.pending), ...orderedValues(owner.running)];
  if (remaining.some((other) => precedes(ctx, record, other))) {
    return semanticFailure(SemanticCause.Invariant, "compensation-join-blocked");
  }
  const begun = beginHandler(ctx, owner.trigger, scope, state, record, runBound(ctx, scope));
  if (!begun.ok) return begun;
  const [current, context] = begun.value;
  const updated: CompensationRun = {
    ...owner,
    pending: orderedErase(owner.pending, completion, compareIssue),
    running: orderedInsert(owner.running, context, record, compareScopeOccurrenceId),
    readied: orderedErase(owner.readied, completion, compareIssue),
  };
  return committed(storeRun(current, updated));
}

/**
 * The runs in `scope` and inside it go at once, when a catcher that interrupts `scope` has decided
 * (`PropagationHooks.dropRuns`): its interruption is still queued, and a run it would remove must begin no handler before
 * then.
 */
export function dropWithin(_ctx: Ctx, scope: ScopeOccurrenceId, state: State): State {
  return dropRuns(state, inside(state, scope));
}

/**
 * Lean's `Compensation.exitRetained`: where an Error leaving levels compensates first under
 * `ErrorExitCompensation.compensatesContained` (R-22, `PropagationHooks.exitRetained`), the innermost level the Error from
 * `origin`, caught at `catcher`, leaves that still retains records of its own, walking outward from the thrower's scope
 * occurrence. `catcher` is left only by a boundary's catch (`inclusive`). A level is a scope occurrence an occurrence
 * owns (`exitOwner`) and no called root.
 */
export function exitRetained(_ctx: Ctx, origin: Origin, catcher: ScopeOccurrenceId, inclusive: boolean, state: State): ScopeOccurrenceId | null {
  let current: ScopeOccurrenceId | null = origin.scope;
  for (let fuel = orderedSize(state.scopes) + 1; fuel > 0 && current !== null; fuel -= 1) {
    const id: ScopeOccurrenceId = current;
    if (id === catcher && !inclusive) return null;
    if (exitOwner(state, id) !== null && !calledRoot(state, id)
      && compensationsRetainedWithin(state.slots.compensation, [id]).length > 0) return id;
    if (id === catcher) return null;
    const entry = scopeOf(state, id);
    current = entry === null ? null : scopeOccurrenceParent(entry);
  }
  return null;
}

/**
 * The record whose handler or group runs in the context `context`, of the first run holding it as `scopeRole`
 * reads it (`PropagationHooks.handlerRecord`): its scope is where the record was retained, which a group's children name
 * as the group's context.
 */
export function runningRecord(_ctx: Ctx, context: ScopeOccurrenceId, state: State): Compensable | null {
  return compensationsRestoredIn(state.slots.compensation, context);
}

/**
 * `Hooks.handlerEnded`: a handler left without completing, raised away by an event. It has reached a final state (BPMN
 * 2.0.2 §13.3.2) and its record is consumed, so under every profile the run goes on as `handlerCompleted` does (I11),
 * unless a catcher that interrupts a scope occurrence holding the run dropped it when the catch was decided
 * (`dropWithin`). A handler whose Error ends the instance never arrives here: it goes with the instance
 * (`Propagation.hostLeaves`).
 */
export function handlerEnded(ctx: Ctx, occurrence: Occurrence, state: State): Outcome {
  return compensationsHeld(state.slots.compensation, occurrence.scope) ? handlerCompleted(ctx, occurrence, state) : committed(state);
}

/**
 * What an Error raised at `origin`, an effect's reported Error or an Error End Event inside a handler Sub-Process, names
 * in the failure of its instance when it leaves the handler context `context` uncaught (COMPH-FAIL-01,
 * `PropagationHooks.handlerFailed`): the run's trigger and the handler. The handler's public occurrence is the raising
 * Activity itself or, for a Sub-Process handler, its occurrence in that context.
 */
export function handlerFailed(
  _ctx: Ctx,
  context: ScopeOccurrenceId,
  origin: Origin,
  state: State,
): Result<InstanceFailure["related"]> {
  const run = compensationsHolder(state.slots.compensation, context);
  const record = compensationsRestoredIn(state.slots.compensation, context);
  if (run === null || record === null) return semanticFailure(SemanticCause.Invariant, "compensation-handler-without-run");
  const element = record.handler ?? record.subject;
  let activation = origin.activation;
  let role = ActivationRole.Element;
  if (origin.element !== element) {
    // A pass over every occurrence, linear by necessity: the failure these name ends the instance, whose clearing
    // removes every occurrence anyway (`endInstance`).
    const started = orderedFind(state.occurrences, (candidate) => candidate.scope === context && candidate.element === element);
    if (started === undefined) return semanticFailure(SemanticCause.Invariant, "compensation-handler-not-started");
    activation = started.activation;
    role = started.role;
  }
  return committed([
    ["trigger", run.trigger],
    ["handler", { processInstanceId: instanceOf(state, context), element, activation, ...roleMember(role) }],
  ]);
}
