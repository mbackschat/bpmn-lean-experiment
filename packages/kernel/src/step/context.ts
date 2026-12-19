/**
 * The `Ctx` every hook of a program reads, its queries filled from `Hooks`, transcribed from `Kernel/Step/Context.lean`:
 * the evaluator and the structured-value constructor, both fixed to the running input's issuer for the input's closure,
 * and the scope role read from the slots. `step.ts` builds one per input (`issuerContext`), the population per
 * publication, broadcast or evaluation.
 */
import { BranchSchedule, assertNever, elementJobAfter, programBoundary, programElement, programOutgoing, type Program } from "../il/types.js";
import { ScopeRole, TakeOrder, itemOf, type Ctx, type Hooks, unranked } from "../hooks.js";
import {
  type Answers, activationRoleIsJob, type DeliveryInput, DeliveryTriggerTag, type EffectInput, type OccurrenceRef, SignalReach, breadthUnitKey, CommandActionTag, type CommandInput, CommandSubjectTag, compensationsHeld,
  compareOccurrenceId, instanceRunning, type Occurrence, type OccurrenceId, occurrenceOf, openKindView, type OpenItem, orderedAny, orderedSize,
  scopeOf, type Issuer, type ScopeOccurrenceId, type State,
  continuationBody,
} from "../state.js";

/** `Ctx.scopeRole`: read from the slots, since the occurrences that ended there may be gone when an event arrives. */
export function scopeRole(state: State, scope: ScopeOccurrenceId): ScopeRole {
  const owned = scopeOf(state, scope)?.occurrence ?? null;
  const owner = owned === null ? null : occurrenceOf(state, owned);
  const ownedByInstance = owner !== null && continuationBody(owner.continuation) !== null;
  if (compensationsHeld(state.slots.compensation, scope)) return ScopeRole.CompensationHandler;
  if (ownedByInstance || instanceRunning((body) => scopeOf(state, body)?.occurrence ?? null, state.slots.multiInstances, scope)) {
    return ScopeRole.MultiInstanceInstance;
  }
  return ScopeRole.Ordinary;
}

/** The context every hook of `program` reads, its queries filled from `hooks`, for an unauthenticated call. */
export function context(hooks: Hooks, program: Program): Ctx { return issuerContext(hooks, program, null, []); }

/**
 * `context` for a call `issuer` makes with the script `answers` its input carries: the evaluator reads both, so
 * `Ctx.evaluate` and every law over it keep their type. The one place answers enter evaluation: it sets them on every
 * context a hook evaluates in, so no hook passes or drops them.
 */
export function issuerContext(hooks: Hooks, program: Program, issuer: Issuer | null, answers: Answers): Ctx {
  return {
    program, evaluate: (context, expression) => hooks.evaluate(issuer, { ...context, answers }, expression),
    construct: (context, nodes) => hooks.construct(issuer, { ...context, answers }, nodes), catches: hooks.catches,
    eventStart: hooks.eventStart, scopeRole, conditionChoices: [], issuer, userUnknown: false, answers, issuerOrder: breadthUnitKey, issueRank: unranked, parkedRuns: null,
    numbersExact: false,
    takeOrder: () => TakeOrder.Declared,
  };
}

/**
 * Lean's `startedInClosure`: whether an occurrence other than a job's anchor began in the running input's closure so far:
 * a start a transition the closure journalled records, or the running micro-step's draft. Every element entry, process
 * start and flow take of the closure begins one (a take's token begins its target), and a resumption at a command's top
 * and the completions it cascades to begin none; a job's anchor begins at its run (`fireJob`) without running its element.
 */
export function startedInClosure(state: State): boolean {
  return state.draft.started.some((fact) => !activationRoleIsJob(fact.occurrence.role)) ||
    orderedAny(state.transitions, (_, transition) => transition.started.some((fact) => !activationRoleIsJob(fact.occurrence.role)));
}

/**
 * Lean's `resumptionChain`: the occurrences whose completion continues `occurrence`'s resumption at the command's top,
 * `occurrence` first: when it leaves by no flow, the owner of its scope occurrence (a Sub-Process, an Event Sub-Process,
 * a Call Activity by its called root), which completes when it was the last inside; when it is an instance, its
 * Multi-Instance body, which finishes when it was the last instance. CIB ends a scope in the operation that ends its last
 * execution (`PvmAtomicOperationActivityEnd.java:75-106`), outside any loop when that execution ended outside one. A
 * compensation handler's context has no owner, so the chain stops there. `fuel` bounds the walk by the scope occurrences.
 */
export function resumptionChain(program: Program, state: State, fuel: number, occurrence: Occurrence): OccurrenceId[] {
  const chain: OccurrenceId[] = [];
  let current: Occurrence | null = occurrence;
  for (let left = fuel; left > 0 && current !== null; left -= 1) {
    chain.push(current.id);
    const body = continuationBody(current.continuation);
    if (body !== null) current = occurrenceOf(state, body);
    else if (programOutgoing(program, current.element)?.length === 0) {
      const owner: OccurrenceId | null = scopeOf(state, current.scope)?.occurrence ?? null;
      current = owner === null ? null : occurrenceOf(state, owner);
    } else current = null;
  }
  return chain;
}

/**
 * Lean's `endsPathAtTop`: whether the job `item` stands for ends its element's path once it runs: a job of an element or
 * boundary with an `asyncAfter` mark and no outgoing flow, whose only job after its completion is the `finish` job, CIB's
 * deferred `ACTIVITY_END`, which runs at the job's command top since it is not asynchronous-capable
 * (`PvmAtomicOperationActivityEnd.java:45-47`). Its `asyncBefore` job, where it has one, begins the element, so its chain
 * reaches no completion before an element entry.
 */
export function endsPathAtTop(program: Program, item: OpenItem): boolean {
  if (openKindView(item.kind).job === null || programOutgoing(program, item.element)?.length !== 0) return false;
  const element = programElement(program, item.element);
  return (element !== null && elementJobAfter(element)) || (programBoundary(program, item.element)?.[1].envelope.asyncAfter ?? false);
}

/**
 * Lean's `commandResumed?`: the occurrence a command resumes from outside, at the command's top: the User Task's it
 * completes (`TaskEntity.java:345-348`); none for every other command, which completes no occurrence of its own.
 */
export function commandResumed(ctx: Ctx, state: State, data: CommandInput): Occurrence | null {
  if (data.action.tag !== CommandActionTag.CompleteUserTask || data.subject.tag !== CommandSubjectTag.Occurrence) return null;
  const item = itemOf(ctx, state, data.subject.ref, (view) => view.userTask);
  return item === null ? null : occurrenceOf(state, item.id.occurrence);
}

/**
 * Lean's `firedResumed?`: the occurrence a delivery or a Timer or job firing of `item` resumes from outside, at the
 * command's top: the begun occurrence whose own wait the item is (`EventHandlerImpl.java:73-74`,
 * `TimerCatchIntermediateEventJobHandler.java:42-44`), never a boundary's, an Event-Based Gateway arm's or an Event
 * Sub-Process start's reservation, which CIB begins in an element entry (`EventHandlerImpl.java:83`); or the anchor of a
 * job that ends its element's path (`endsPathAtTop`).
 */
export function firedResumed(ctx: Ctx, state: State, item: OpenItem | null): Occurrence | null {
  if (item === null) return null;
  const occurrence = occurrenceOf(state, item.id.occurrence);
  return occurrence !== null && (occurrence.begun || endsPathAtTop(ctx.program, item)) ? occurrence : null;
}

/**
 * Lean's `timerItem?`: the open item a Timer or job firing of `occurrence` names: its deadline's, its job's, or its
 * Timer's. A Timer whose incident is open names no deadline; its lookup reaches `trigger`, which refuses it as exhausted.
 */
export function timerItem(ctx: Ctx, state: State, occurrence: OccurrenceRef): OpenItem | null {
  return itemOf(ctx, state, occurrence, (view) => view.deadlineMs) ?? itemOf(ctx, state, occurrence, (view) => view.job) ??
    itemOf(ctx, state, occurrence, (view) => view.timer);
}

/**
 * Lean's `deliveredResumed?`: the occurrence a delivery resumes from outside (`firedResumed`), that of the item a Message
 * or a targeted Signal fires. A broadcast receiver's delivery resumes none: CIB runs an outside broadcast's receivers
 * each at its command's top (`SignalEventReceivedCmd.java:158-162`), but a thrown Signal's receivers in other instances
 * inline in the thrower's command, inside its loop (`ThrowSignalEventActivityBehavior.java:57-60`), and the population
 * delivers both alike (`reachOccurrence`), so the catch the delivery fires leaves `Undecided`. Telling them apart needs
 * the delivery's origin.
 */
export function deliveredResumed(hooks: Hooks, ctx: Ctx, data: DeliveryInput, state: State): Occurrence | null {
  if (data.trigger.tag === DeliveryTriggerTag.Signal && data.trigger.reach !== SignalReach.Targeted) return null;
  const target = hooks.delivered(ctx, data, state);
  return target.ok ? firedResumed(ctx, state, target.value[0]) : null;
}

/**
 * Lean's `effectResumed?`: the occurrence an effect result resumes, the host whose effect item it answers. CIB runs a
 * delegate's work inside the command that reached the host, and completes an external task outside any loop
 * (`ExternalTaskEntity.java:390`); the result carries no word of which, so the host's chain leaves `Declared`
 * (`work.service.externalOutflows` refuses an external task whose completion could take two or more flows).
 */
export function effectResumed(ctx: Ctx, state: State, data: EffectInput): Occurrence | null {
  const item = itemOf(ctx, state, data.occurrence, (view) => view.effect);
  return item === null ? null : occurrenceOf(state, item.id.occurrence);
}

/**
 * Lean's `withTakeOrder`: `ctx` for an input's closure with its `Ctx.takeOrder` (CIB-EXT-0027, CIB-OP-0016): under
 * `declarationDepthFirst`, on the state `before` the input found, the occurrences of the chain of `resumed`, the
 * occurrence the input resumes (`resumptionChain`), leave in `chain`: `LastFirst` for a command, a delivery or a Timer or
 * job firing, `Declared` for an effect result. Any other occurrence begun before the input leaves `Undecided` while no
 * element entry, start or take of the closure has begun one (`startedInClosure`); every other leave, and every leave
 * under `orderInvariant`, is `Declared`. A start and a cancellation keep the default, `Declared`.
 */
export function withTakeOrder(ctx: Ctx, before: State | null, chain: TakeOrder, resumed: (state: State) => Occurrence | null): Ctx {
  switch (ctx.program.options.branchSchedule) {
    case BranchSchedule.OrderInvariant:
      return ctx;
    case BranchSchedule.DeclarationDepthFirst: {
      if (before === null) return ctx;
      const entered = before;
      const root = resumed(entered);
      const members = root === null ? [] : resumptionChain(ctx.program, entered, orderedSize(entered.scopes) + 1, root);
      return {
        ...ctx,
        takeOrder: (state, id) => {
          if (members.some((member) => compareOccurrenceId(member, id) === 0)) return chain;
          const found = occurrenceOf(entered, id);
          if (found !== null && found.begun && !startedInClosure(state)) return TakeOrder.Undecided;
          return TakeOrder.Declared;
        },
      };
    }
  }
  return assertNever(ctx.program.options.branchSchedule);
}
