/**
 * Subscriptions: Conditional Events, transcribed from `Kernel/Feature/Subscriptions/Conditions.lean`.
 *
 * A Conditional catch, boundary, Event Sub-Process start or Event-Based Gateway arm is evaluated when it is armed and
 * whenever a write is offered to it; it fires through a `Signal.fire`, so a firing that cancels another item first
 * leaves that item's pending firing nothing to fire. `feature/subscriptions.ts` arms and fires the items; this module
 * owns when they fire, the first evaluations a begin, a root start and a take's listeners run included
 * (`Hooks.evaluateBegun`, `evaluateRoot`, `evaluateTaken`).
 */
import {
  ConditionalRetrigger,
  OvertakenFiring,
  VariableEvent,
  assertNever,
  compareStrings,
  elementEnvelope,
  elementHeader,
  elementScope,
  elementStart,
  programBoundary,
  programChildren,
  programElement,
  programInitiatorOf,
  programItemScope,
  programPublicId,
  triggerCondition,
  type ConditionTrigger,
  type ElementId,
  type Expression,
} from "../../il/types.js";
import {
  FailureTag,
  FiredTag,
  OpenKindTag,
  SignalTag,
  committed,
  failed,
  failedWith,
  openKindView,
  ownScope,
  scopeOccurrenceParent,
  signal,
  activationRoleIsBody,
  type EvalContext,
  type OpenItem,
  type Outcome,
  type Result,
  type ScopeOccurrenceId,
  type State,
  type WriteEvent,
  itemKeyText, itemsInOrder, sameItemKey, type OccurrenceId,
  scopeOf,
  orderedSize, ownedBy, keyOf, occurrenceOf, recordDropped, type DroppedFact,
  compareItemKey, itemList, type ItemKey, type OrderedMap, orderedEntries, orderedGet, orderedInsert,
  requested, openItemAttachedTo, openItemPassive, ItemSiteTag,
  calledProcessAt, childrenOf, inOpenOrder, itemByElement, itemsIn, type Occurrence, calledRoot, ownVariables,
} from "../../state.js";
import { rekindItem } from "../../state/summarized.js";
import {
  EvaluationTag, attachedItems, ctxPositionLe, disarm, evalContext, inSubtree, inside, itemKeysWithin, outsideContext, ownItems,
  subscriptionOf, withdrawHost, withdrawInside, withdrawOccurrence, type Ctx,
  asBool,
} from "../../hooks.js";

/**
 * `ownScope` of an open item: its host's own scope or a catch Event's frame (R-16), else the item's scope. CIB evaluates a
 * catch's condition on the catch's own execution, once its input parameters are there
 * (`IntermediateConditionalEventBehavior.java:47`).
 */
function homeScope(state: State, item: OpenItem): ScopeOccurrenceId {
  return ownScope(state, openItemAttachedTo(item) ?? item.id.occurrence, item.scope);
}

/**
 * Lean's `homeContext`: what the condition of an open item reads from its `homeScope`: a boundary Event stands outside its
 * host and reads none of the host's items (`outsideContext`), any other item reads its home scope.
 */
function homeContext(ctx: Ctx, state: State, item: OpenItem): EvalContext {
  const attached = openItemAttachedTo(item);
  const host = attached === null ? null : occurrenceOf(state, attached);
  const home = homeScope(state, item);
  return host === null ? evalContext(state, ctx.program, home) : outsideContext(state, ctx.program, host.element, home);
}

/**
 * A predicate's reading. An unknown variable or property makes it false where the read is reached, as CIB's
 * `UelExpressionCondition.tryEvaluate` swallows `PropertyNotFoundException` (`:57-67`); a non-Boolean result, `null`
 * included (`:51`), and any other failure roll the input back.
 */
export function predicateHolds(ctx: Ctx, context: EvalContext, condition: Expression): Result<boolean> {
  const evaluation = ctx.evaluate(context, condition);
  switch (evaluation.tag) {
    case EvaluationTag.Value: {
      const held = asBool(evaluation.result);
      if (!held.ok) return held;
      return held.value === null ? failed(FailureTag.RolledBack, "condition-not-boolean") : committed(held.value);
    }
    case EvaluationTag.Failure:
      return evaluation.code === "unknown-variable" || evaluation.code === "juel.propertyNotFound"
        ? committed(false)
        : failed(FailureTag.RolledBack, evaluation.code);
    case EvaluationTag.Unsupported:
      return failed(FailureTag.Unsupported, evaluation.code);
    case EvaluationTag.Request:
      return requested(evaluation.request);
  }
  return assertNever(evaluation);
}

/**
 * Evaluate an open Conditional item: under `eachWrite` it fires whenever the predicate holds, under `edge` only when it
 * holds after an evaluation that did not, which the item records. The flag says whether the item fires; its firing is
 * enqueued once the evaluation's contests are resolved (`resolveContests`).
 */
export function evaluateItem(ctx: Ctx, item: OpenItem, condition: ConditionTrigger, state: State): Result<readonly [State, boolean]> {
  const detail = openKindView(item.kind).conditional;
  if (detail === null) return committed([state, false]);
  const value = predicateHolds(ctx, homeContext(ctx, state, item), condition.condition);
  if (!value.ok) return failedWith(value.failure);
  switch (ctx.program.options.conditionalRetrigger) {
    case ConditionalRetrigger.EachWrite:
      return committed([state, value.value]);
    case ConditionalRetrigger.Edge: {
      const recorded = rekindItem(state, item.id, { tag: OpenKindTag.Conditional, detail: { ...detail, lastValue: value.value } });
      return committed([recorded, value.value && detail.lastValue !== true]);
    }
  }
  return assertNever(ctx.program.options.conditionalRetrigger);
}

/**
 * Enqueue the firing of each of `items`, in order, for the offered write `write` (`null` at arming). A firing goes
 * through `Signal.fire`, so one that an earlier firing withdrew finds nothing to fire.
 */
export function fireAll(write: WriteEvent | null, items: readonly OpenItem[], state: State): State {
  return items.reduce((current, item) => signal(current, { tag: SignalTag.Fire, item: item.id, fired: { tag: FiredTag.Condition, write } }), state);
}

/** What firing an item withdraws at once, the same removal its firing makes (`fireBoundary`, `fireCatch`, `fireEventStart`). */
enum WithdrawalTag {
  /**
   * An interrupting boundary: whatever its host occurrence's cancellation removes, the host's other boundaries and
   * everything inside the host.
   */
  Host = "host",
  /** An Event-Based Gateway arm: its gateway's arms. */
  Arms = "arms",
  /**
   * An interrupting Event Sub-Process start: the boundaries of the Sub-Process owning its scope occurrence
   * (`withdrawHost`) and everything inside that scope occurrence.
   */
  Inside = "inside",
}
export type Withdrawal =
  | Readonly<{ tag: WithdrawalTag.Host; occurrence: OccurrenceId }>
  | Readonly<{ tag: WithdrawalTag.Arms; gateway: OccurrenceId }>
  | Readonly<{ tag: WithdrawalTag.Inside; scope: ScopeOccurrenceId }>;

/** `Withdrawal.withdrawFrom`: apply a withdrawal to `state`. */
function withdrawFrom(withdraw: Withdrawal, state: State): State {
  switch (withdraw.tag) {
    case WithdrawalTag.Host:
      return withdrawOccurrence(state, withdraw.occurrence);
    case WithdrawalTag.Arms:
      return disarm(state, withdraw.gateway);
    case WithdrawalTag.Inside:
      return withdrawInside(withdrawHost(state, withdraw.scope), withdraw.scope);
  }
  return assertNever(withdraw);
}

/** `Withdrawal.removes`: whether the withdrawal removes the occurrence `id` itself: an interrupting boundary of it. */
export function withdrawalRemoves(id: OccurrenceId, withdraw: Withdrawal): boolean {
  switch (withdraw.tag) {
    case WithdrawalTag.Host:
      return withdraw.occurrence === id;
    case WithdrawalTag.Arms:
    case WithdrawalTag.Inside:
      return false;
  }
  return assertNever(withdraw);
}

/**
 * `Withdrawal.region`: the scope occurrences a withdrawal's interruption removes once its queued cancellation or begin
 * runs: those the host occurrence owns and everything inside them, or the scope occurrence an Event Sub-Process start
 * interrupts and everything inside it, its own tokens included; disarming removes none.
 */
export function region(state: State, withdraw: Withdrawal): readonly ScopeOccurrenceId[] {
  switch (withdraw.tag) {
    case WithdrawalTag.Host:
      return ownedBy(state, withdraw.occurrence).flatMap((scope) => inside(state, scope.id));
    case WithdrawalTag.Arms:
      return [];
    case WithdrawalTag.Inside:
      return inside(state, withdraw.scope);
  }
  return assertNever(withdraw);
}

/**
 * What firing `item` withdraws, read off its site; `null` for an item whose firing withdraws nothing else: a
 * non-interrupting boundary or start, a catch Event's own wait, a job or an instance's job.
 */
export function withdrawal(ctx: Ctx, item: OpenItem): Withdrawal | null {
  const site = item.site;
  switch (site.tag) {
    case ItemSiteTag.Boundary: {
      const boundary = programBoundary(ctx.program, item.element);
      return boundary !== null && boundary[1].interrupting ? { tag: WithdrawalTag.Host, occurrence: site.host } : null;
    }
    case ItemSiteTag.Arm: return { tag: WithdrawalTag.Arms, gateway: site.gateway };
    case ItemSiteTag.Start: {
      const element = programElement(ctx.program, item.element);
      const start = element === null ? null : elementStart(element);
      const parent = start === null || start[0].parent === null ? null : programElement(ctx.program, start[0].parent);
      const scope = parent === null ? null : elementScope(parent);
      const interrupting = scope === null ? null : ctx.eventStart(scope[1])?.[1] ?? null;
      return interrupting === true ? { tag: WithdrawalTag.Inside, scope: item.scope } : null;
    }
    case ItemSiteTag.Wait: case ItemSiteTag.Job: case ItemSiteTag.Staged: case ItemSiteTag.Timeout: case ItemSiteTag.Delivery:
      return null;
  }
  return assertNever(site);
}

/** The open items other than `item` that firing `item` would withdraw from `state`, by identity. */
function withdrawnBy(ctx: Ctx, state: State, item: OpenItem): readonly string[] {
  const withdraw = withdrawal(ctx, item);
  if (withdraw === null) return [];
  const kept = itemList(withdrawFrom(withdraw, state).openItems).map((open) => itemKeyText(open.id));
  const own = itemKeyText(item.id);
  return itemsInOrder(ctxPositionLe(ctx, state), state.openItems).map((open) => itemKeyText(open.id))
    .filter((open) => open !== own && !kept.includes(open));
}

/** The refusal of a contest the ranking leaves undecided: the Event-Based Gateway code when it holds an arm. */
function contestCode(ctx: Ctx, contest: readonly OpenItem[]): string {
  return contest.some((item) => withdrawal(ctx, item)?.tag === WithdrawalTag.Arms)
    // dynamic-only(capacity CIB-LIM-0053): the ranking an input carries can leave a contest undecided
    ? "gateway-arms-simultaneous"
    // dynamic-only(capacity CIB-LIM-0053): the ranking an input carries can leave a contest undecided
    : "conditions-simultaneous";
}

/** The contest of an item: the items of `fired` connected to `members` by `linked`, in evaluation order. */
function contestOf(
  linked: (left: OpenItem, right: OpenItem) => boolean, fired: readonly OpenItem[], fuel: number, members: readonly OpenItem[],
): readonly OpenItem[] {
  let current = members;
  for (let left = fuel; left > 0; left -= 1) {
    const grown = fired.filter((item) => current.some((member) => sameItemKey(member.id, item.id) || linked(member, item)));
    if (grown.length === current.length) return current;
    current = grown;
  }
  return current;
}

/**
 * The firings of one contest (SUBSCRIPTIONS-SPEC "Conditions", CIB-LIM-0053): the members whose interrupting firing an
 * earlier write of the micro-step already enqueued (`pending`) first, then, entry by entry of the input's ranking, every
 * live member whose element the entry names, a firing withdrawing what it cancels. The contest is decided when every
 * member fired or was withdrawn; otherwise, or when two members one entry names withdraw one another, no order the
 * kernel may take separates them and the input is `unsupported`.
 */
function walk(
  ctx: Ctx, withdraws: (member: OpenItem, other: OpenItem) => boolean, pending: readonly OpenItem[], contest: readonly OpenItem[],
): Result<readonly OpenItem[]> {
  let live = contest;
  const firings: OpenItem[] = [];
  const fire = (member: OpenItem): void => {
    live = live.filter((other) => !sameItemKey(other.id, member.id) && !withdraws(member, other));
    firings.push(member);
  };
  for (const member of pending) if (live.some((other) => sameItemKey(other.id, member.id))) fire(member);
  for (const choice of ctx.conditionChoices) {
    const listed = live.filter((member) => programPublicId(ctx.program, member.element) === choice.element);
    // dynamic-only(via contestCode): which Conditions hold at one evaluation is the run's data
    if (listed.some((member) => listed.some((other) => withdraws(member, other)))) return failed(FailureTag.Unsupported, contestCode(ctx, contest));
    for (const member of listed) fire(member);
  }
  // dynamic-only(via contestCode): which Conditions hold at one evaluation is the run's data
  return live.length === 0 ? committed(firings) : failed(FailureTag.Unsupported, contestCode(ctx, contest));
}

/** Lean's `interruptsAround`: whether firing `later` interrupts the scope occurrence in which `item`'s own work would continue. */
function interruptsAround(ctx: Ctx, state: State, later: OpenItem, item: OpenItem): boolean {
  const withdraw = withdrawal(ctx, later);
  return withdraw !== null && region(state, withdraw).includes(item.scope);
}

/**
 * Whether a firing of `sequence` interrupts the scope occurrence in which another, earlier in it, continues: its handler
 * begins there or its boundary's token leaves into it, and the kernel runs the interruption's removal before that work
 * reaches its first wait, where CIB runs each firing to its wait first (CIB-LIM-0055).
 */
function overtakes(ctx: Ctx, state: State, sequence: readonly OpenItem[]): boolean {
  return sequence.some((later, index) => {
    const withdraw = withdrawal(ctx, later);
    const removed = withdraw === null ? [] : region(state, withdraw);
    return sequence.slice(0, index).some((earlier) => !sameItemKey(earlier.id, later.id) && removed.includes(earlier.scope));
  });
}

/**
 * Lean's `settleOvertaken`: the firings of one evaluation that fire, in order, and the journal's records of those a later
 * one's interruption overtakes, under `OvertakenFiring.dropped`: each occurred and is consumed, and its continuation is
 * cancelled before it begins. BPMN 2.0.2 allows it, since a token's movement has no timing constraint (§13.3.1,
 * `BPMN-2.0.2.md:12302`) and the Activity is terminated whenever its interrupting Event occurs (§10.5.6, `:8183`); it
 * orders neither before the other, so that the cancellation comes first is the kernel's schedule. The dropped item stays
 * open until the interrupting firing withdraws it. A Conditional's firing carries no data, so none is lost with it. An
 * Event Sub-Process start and a boundary of its Sub-Process are two EventDefinitions even where their conditions are equal,
 * as the ranking that names the boundary alone takes them: admission refuses the one form that shares a definition
 * (`Subscription.definitionRefs`), whose inline handler §10.5.6 (`:8211-8217`) performs before the boundary may fire.
 */
function settleOvertaken(ctx: Ctx, state: State, firings: readonly OpenItem[]): readonly [readonly OpenItem[], readonly DroppedFact[]] {
  switch (ctx.program.options.overtakenFiring) {
    case OvertakenFiring.Refused:
      return [firings, []];
    case OvertakenFiring.Dropped: {
      const fires: OpenItem[] = [];
      const dropped: DroppedFact[] = [];
      for (const item of [...firings].reverse()) {
        const later = fires.find((other) => interruptsAround(ctx, state, other, item));
        const occurred = occurrenceOf(state, item.id.occurrence);
        const interrupting = later === undefined ? null : occurrenceOf(state, later.id.occurrence);
        if (later === undefined || occurred === null || interrupting === null) fires.unshift(item);
        else dropped.unshift({ occurrence: keyOf(state, occurred), interruptedBy: keyOf(state, interrupting) });
      }
      return [fires, dropped];
    }
  }
  return assertNever(ctx.program.options.overtakenFiring);
}

/**
 * The firings of one evaluation (one arming, or one offered write) in order. Of `fired`, the items it found true in
 * evaluation order, two compete when firing one withdraws the other (`withdrawnBy`), and a contest is a connected set of
 * competing items: which fires and in which order is a choice neither BPMN, which states no order for simultaneous
 * triggers (§13.4.4 says only that the first one of an Event-Based Gateway's arms wins), nor CIB (CIB-LIM-0053) makes, so
 * the input's ranking decides it (`walk`) and the kernel takes none. An
 * uncontested item fires at its place in evaluation order, a contest at the place of its first member. `earlier` are
 * the firings earlier writes of the micro-step enqueued; an item one of their withdrawing firings (`pending`) withdraws,
 * a member of this evaluation's contests or not, takes part in none: that firing runs first and leaves it nothing to
 * fire. A firing that interrupts where an earlier one of the sequence continues overtakes it (`overtakes`): the earlier one is
 * dropped and journaled where the profile says so (`settleOvertaken`), and a sequence that still holds such a pair is
 * `unsupported`.
 */
export function resolveContests(
  ctx: Ctx, state: State, earlier: readonly OpenItem[], offered: readonly OpenItem[],
): Result<readonly [readonly OpenItem[], readonly DroppedFact[]]> {
  const pending = earlier.filter((item) => withdrawal(ctx, item) !== null);
  const gone = pending.flatMap((item) => withdrawnBy(ctx, state, item));
  const fired = offered.filter((item) => !gone.includes(itemKeyText(item.id)));
  const takes = new Map(fired.map((item) => [itemKeyText(item.id), withdrawnBy(ctx, state, item)] as const));
  const withdraws = (member: OpenItem, other: OpenItem): boolean =>
    (takes.get(itemKeyText(member.id)) ?? []).includes(itemKeyText(other.id));
  const firings: OpenItem[] = [];
  const handled: string[] = [];
  for (const item of fired) {
    if (handled.includes(itemKeyText(item.id))) continue;
    const contest = contestOf((left, right) => withdraws(left, right) || withdraws(right, left), fired, fired.length, [item]);
    if (contest.length === 1) {
      firings.push(item);
      handled.push(itemKeyText(item.id));
      continue;
    }
    const walked = walk(ctx, withdraws, pending, contest);
    if (!walked.ok) return walked;
    firings.push(...walked.value);
    handled.push(...contest.map((member) => itemKeyText(member.id)));
  }
  if (!overtakes(ctx, state, [...earlier, ...firings])) return committed([firings, []]);
  const [fires, dropped] = settleOvertaken(ctx, state, firings);
  // dynamic-only(mechanism CIB-LIM-0055): which Conditions hold at one evaluation is the run's data
  if (overtakes(ctx, state, [...earlier, ...fires])) return failed(FailureTag.Unsupported, "interrupted-before-wait");
  return committed([fires, dropped]);
}

/** The Conditional trigger of the element `id`'s subscription, if it has one. */
function conditionOfElement(ctx: Ctx, id: ElementId): ConditionTrigger | null {
  const subscription = subscriptionOf(ctx, id);
  return subscription === null ? null : triggerCondition(subscription.trigger);
}

/** The Conditional trigger of an open item's subscription, if it has one. */
export function conditionOf(ctx: Ctx, item: OpenItem): ConditionTrigger | null {
  return conditionOfElement(ctx, item.element);
}

/** Evaluate each Conditional item of `items` once, in order; answers those that fire. */
export function evaluateItems(ctx: Ctx, items: readonly OpenItem[], state: State): Result<readonly [State, readonly OpenItem[]]> {
  let current = state;
  const fired: OpenItem[] = [];
  for (const item of items) {
    const condition = conditionOf(ctx, item);
    if (condition === null) continue;
    const next = evaluateItem(ctx, item, condition, current);
    if (!next.ok) return failedWith(next.failure);
    [current] = next.value;
    if (next.value[1]) fired.push(item);
  }
  return committed([current, fired]);
}

/**
 * `Hooks.competes`: whether some element or boundary whose public identity is `element` opens a Conditional item, a
 * catch, an Event-Based Gateway arm, a boundary or an Event Sub-Process start, interrupting or not.
 */
export function competes(ctx: Ctx, element: ElementId): boolean {
  return ctx.program.elements.some((declared) =>
    [elementHeader(declared).id, ...(elementEnvelope(declared)?.boundaries.map((boundary) => boundary.id) ?? [])].some((id) =>
      programPublicId(ctx.program, id) === element && conditionOfElement(ctx, id) !== null));
}

/** Whether a write passes a Conditional item's `camunda:variableName` and `camunda:variableEvents` filters. */
function passes(condition: ConditionTrigger, write: WriteEvent): boolean {
  return (condition.variableName === null || condition.variableName === write.name) &&
    (condition.variableEvents.length === 0 || condition.variableEvents.includes(write.kind));
}

/** How deep an item's subscription sits: an Event Sub-Process start on its scope, any other item one level below. */
function depth(state: State, item: OpenItem): number {
  let levels = openItemPassive(item) ? 0 : 1;
  let current: ScopeOccurrenceId = item.scope;
  for (let fuel = orderedSize(state.scopes); fuel > 0; fuel -= 1) {
    const at: ScopeOccurrenceId = current;
    const parent = scopeOccurrenceParent(scopeOf(state, at));
    if (parent === null) break;
    current = parent;
    levels += 1;
  }
  return levels;
}

/**
 * Lean's `candidateKeys`: the keys of the open items of each element whose Conditional trigger passes `write`, keyed
 * within the write's scope occurrence (one key range of the element index per such element, DC21), with those of the
 * items attached to the occurrence that owns it and its own, whose home scope it may be (`homeScope`), each once, in key order. The
 * fold visits one entry per element that holds an open item, bounded by the program's elements, not by the items.
 */
function candidateKeys(ctx: Ctx, state: State, write: WriteEvent): ItemKey[] {
  const add = (keys: OrderedMap<ItemKey, true>, key: ItemKey): OrderedMap<ItemKey, true> =>
    orderedInsert(keys, key, true, compareItemKey);
  const within = orderedEntries(state.elements).reduce<OrderedMap<ItemKey, true>>((keys, [element, items]) => {
    const condition = conditionOfElement(ctx, element);
    return condition !== null && passes(condition, write) ? itemKeysWithin(items, write.scope).reduce(add, keys) : keys;
  }, null);
  const host = scopeOf(state, write.scope)?.occurrence ?? null;
  const keys = host === null ? within : [...attachedItems(state, host), ...ownItems(state, host)].map((item) => item.id).reduce(add, within);
  return orderedEntries(keys).map(([key]) => key);
}

/**
 * Lean's `hostItem`: whether `write` set an item of the Scope `item` is attached to: a boundary Event stands outside its
 * host and reads none of the host's items (`homeContext`), so such a write is none it could read. Only the host's own frame
 * holds its items, not the frame of a Multi-Instance body.
 */
function hostItem(ctx: Ctx, state: State, write: WriteEvent, item: OpenItem): boolean {
  const attached = openItemAttachedTo(item);
  const host = attached === null ? null : occurrenceOf(state, attached);
  return host !== null && !activationRoleIsBody(host.role) && write.scope === homeScope(state, item) &&
    programItemScope(ctx.program, write.name) === host.element;
}

/**
 * Lean's `writeCandidates`: the open Conditional items a write is offered to, with their triggers, in key order, read
 * off the element and attachment indexes (`candidateKeys`) without a pass over the open items, and each kept only if its
 * filters pass the write, its home scope lies in the subtree of the write's scope occurrence and the variable is no item of
 * its host (`hostItem`; `Laws.Subscriptions.offered_eq`).
 */
function writeCandidates(ctx: Ctx, state: State, write: WriteEvent): Array<readonly [OpenItem, ConditionTrigger]> {
  return candidateKeys(ctx, state, write).flatMap((key): Array<readonly [OpenItem, ConditionTrigger]> => {
    const item = orderedGet(state.openItems, key, compareItemKey);
    const condition = item === undefined ? null : conditionOf(ctx, item);
    return item !== undefined && condition !== null && passes(condition, write) &&
      inSubtree(state, write.scope, homeScope(state, item)) && !hostItem(ctx, state, write, item)
      ? [[item, condition]]
      : [];
  });
}

/**
 * Offer each write, in order, to the open Conditional items in the subtree of the scope that owns the
 * variable whose filters it passes, outermost first and then in opening order, CIB's top-down walk
 * (`ExecutionEntity.java:1731-1755`), and fire what each write's contests resolve to. All writes of a micro-step land
 * before they are offered, so a later write can find true again an item whose interrupting firing an earlier one
 * enqueued: that firing runs first and decides the later write's contest, as the explicit write order makes it do. Every
 * open item is offered but those `skip` names, and the items fired come back with the state.
 */
export function offerBeside(
  skip: (item: OpenItem) => boolean, ctx: Ctx, writes: readonly WriteEvent[], state: State,
): Result<readonly [State, readonly OpenItem[]]> {
  let current = state;
  const earlier: OpenItem[] = [];
  for (const write of writes) {
    const at = current;
    const positionLe = ctxPositionLe(ctx, at);
    const ordered = writeCandidates(ctx, at, write).filter(([item]) => !skip(item)).sort(([left], [right]) => depth(at, left) - depth(at, right) ||
      (positionLe(left.position, right.position) ? (positionLe(right.position, left.position) ? 0 : -1) : 1));
    const fired: OpenItem[] = [];
    for (const [item, condition] of ordered) {
      const next = evaluateItem(ctx, item, condition, current);
      if (!next.ok) return failedWith(next.failure);
      [current] = next.value;
      if (next.value[1]) fired.push(item);
    }
    const resolved = resolveContests(ctx, current, earlier, fired);
    if (!resolved.ok) return failedWith(resolved.failure);
    const [firings, dropped] = resolved.value;
    current = fireAll(write, firings, recordDropped(current, dropped));
    earlier.push(...firings);
  }
  return committed([current, earlier] as const);
}

/** `Hooks.written`: `offerBeside` skipping no item. */
export function offerWrites(ctx: Ctx, writes: readonly WriteEvent[], state: State): Outcome {
  const offered = offerBeside(() => false, ctx, writes, state);
  return offered.ok ? committed(offered.value[0]) : failedWith(offered.failure);
}

/** The start Event of an Event Sub-Process. */
export function startEvent(ctx: Ctx, eventSubProcess: ElementId): ElementId | null {
  for (const child of programChildren(ctx.program, eventSubProcess)) {
    const start = elementStart(child);
    if (start !== null) return start[0].id;
  }
  return null;
}

/**
 * Whether firing `item` interrupts the begun occurrence `host`: an interrupting boundary of it, or a withdrawal whose
 * region holds its scope occurrence or the scope occurrence `opened` its entry entered (`PvmExecutionImpl.java:2108`:
 * the behaviour runs only while the execution is still on the same activity instance).
 */
function interrupts(ctx: Ctx, state: State, host: Occurrence, opened: ScopeOccurrenceId | null, item: OpenItem): boolean {
  const withdraw = withdrawal(ctx, item);
  if (withdraw === null) return false;
  const removed = region(state, withdraw);
  return withdrawalRemoves(host.id, withdraw) || removed.includes(host.scope) || (opened !== null && removed.includes(opened));
}

/**
 * The items standing on the Event Sub-Process starts of the scope occurrence `scope`, in the starts' order. An interrupting
 * start that fired while the root's start stood as a job withdrew that job (`fireEventStart`), so at the job's run each
 * start still has its one item.
 */
export function standingStarts(ctx: Ctx, state: State, scope: ScopeOccurrenceId): readonly OpenItem[] {
  return childrenOf(state, ctx.program, scope).flatMap((child) => {
    const declared = elementScope(child);
    if (declared === null || ctx.eventStart(declared[1]) === null) return [];
    const start = startEvent(ctx, declared[0].id);
    const standing = start === null ? undefined : itemsIn(state.elements, state.openItems, itemByElement, start, compareStrings)
      .find((item) => item.scope === scope && openItemPassive(item));
    return standing === undefined ? [] : [standing];
  });
}

/** Whether `item` is one the begin of `host` opens: hung on it, its own, or a start in the scope occurrence it entered. */
export function opensItem(host: Occurrence, opened: ScopeOccurrenceId | null, item: OpenItem): boolean {
  return item.id.occurrence === host.id || openItemAttachedTo(item) === host.id || (opened !== null && item.scope === opened);
}

/**
 * Lean's `calledStartWrites`: the refusal of a called start whose first evaluation's `firings`, at the called root
 * `scope` that no firing `interrupted`, fire a non-interrupting Event Sub-Process start of that root that CIB fires once
 * more for a write the kernel does not offer, under `ConditionalRetrigger.EachWrite`. CIB delays a called instance's
 * input and initiator variable events and dispatches them at its start Event's activity start (CIB-INT-0100); the kernel
 * installs them without a write event (`enterCalled`). The writes are the called root's own variables, each a `create`;
 * the called process's initiator's name is read as an `update` too, as an input of that name overwrites it. Admission
 * refuses a called process's initiator and every process listener.
 */
function calledStartWrites(
  ctx: Ctx, state: State, scope: ScopeOccurrenceId, interrupted: boolean, firings: readonly OpenItem[],
): Result<null> {
  const repeats = (): boolean => {
    const process = calledProcessAt(state, ctx.program, scope);
    const initiator = process === null ? null : programInitiatorOf(ctx.program, process);
    const writes: WriteEvent[] = ownVariables(state, scope).flatMap(([name]) => [
      { scope, name, kind: VariableEvent.Create },
      ...(initiator === name ? [{ scope, name, kind: VariableEvent.Update }] : []),
    ]);
    return calledRoot(state, scope) && firings.some((item) => {
      const condition = item.scope === scope && withdrawal(ctx, item) === null ? conditionOf(ctx, item) : null;
      return condition !== null && writes.some((write) => passes(condition, write));
    });
  };
  if (ctx.program.options.conditionalRetrigger === ConditionalRetrigger.EachWrite && !interrupted && repeats()) {
    // dynamic-only(mechanism CIB-LIM-0200): which Conditions hold at a called start and which inputs it gets are the run's
    return failed(FailureTag.Unsupported, "call-start-conditional-writes");
  }
  return committed(null);
}

/**
 * `Hooks.evaluateBegun`: R-69's outer dispatch and stage 4b of the begin of `host`. The `writes` it has not offered (a
 * caught raise's carried writes, the entry's and the start listeners') are offered first to every open item but those the
 * begin opened (`offerBeside`, `opensItem`), which CIB skips as starting (`ExecutionEntity.java:1741-1756`); a firing of
 * that offer that interrupts `host` (`interrupts`) ends it there, as CIB runs no `ACTIVITY_EXECUTE`, and so no evaluation
 * of the scope's own subscriptions, for an execution the dispatch cancelled (`PvmExecutionImpl.java:2093-2111`). Otherwise
 * the first evaluation of the Conditionals the begin opened follows: its boundaries or arms when `boundaries` asks and the
 * Event Sub-Process starts of the scope occurrence `opened`, which read the writes instead, so no item is evaluated twice
 * for one write; the answer is whether a firing interrupts `host`. The host's items and those starts are enabled together
 * (BPMN 2.0.2 §13.5.3, §13.5.4), so it is one evaluation, whose contests join (SUBSCRIPTIONS-SPEC "Conditions",
 * CIB-LIM-0053). An instance root's starts are not among them: its Call or its root start opens them, and the
 * instance-start unit evaluates them first (`evaluateRoot`); nor does a Multi-Instance body open any, whose instances'
 * scopes open as they begin. The items are read off the state (`attachedItems`, DC21) and ordered as they were opened. A
 * completion's end listeners' writes come here with nothing to open or evaluate (`step/begin.ts#listenEnd`), so they
 * reach every open item.
 */
export function evaluateBegun(
  ctx: Ctx, host: Occurrence, boundaries: boolean, opened: ScopeOccurrenceId | null, writes: readonly WriteEvent[],
  entered: State,
): Result<readonly [State, boolean]> {
  const beside = offerBeside((item) => opensItem(host, opened, item), ctx, writes, entered);
  if (!beside.ok) return failedWith(beside.failure);
  const [state, wrote] = beside.value;
  if (wrote.some((item) => interrupts(ctx, state, host, opened, item))) return committed([state, true] as const);
  const attached = boundaries ? inOpenOrder(ctxPositionLe(ctx, state), attachedItems(state, host.id)) : [];
  const evaluated = evaluateItems(ctx, [...attached, ...(opened === null ? [] : standingStarts(ctx, state, opened))], state);
  if (!evaluated.ok) return failedWith(evaluated.failure);
  const [current, fired] = evaluated.value;
  const resolved = resolveContests(ctx, current, [], fired);
  if (!resolved.ok) return failedWith(resolved.failure);
  const [firings, dropped] = resolved.value;
  const after = fireAll(null, firings, recordDropped(current, dropped));
  return committed([after, [...wrote, ...firings].some((item) => interrupts(ctx, after, host, opened, item))]);
}

/** Whether firing `item` withdraws a region that holds the scope occurrence `scope` (Lean's `withdrawal … region`). */
function withdrawsAround(ctx: Ctx, state: State, scope: ScopeOccurrenceId, item: OpenItem): boolean {
  const withdraw = withdrawal(ctx, item);
  return withdraw !== null && region(state, withdraw).includes(scope);
}

/**
 * Lean's `evaluateRoot`: `evaluateBegun` for the Event Sub-Process starts of the instance root `at`, the root's or a called
 * root's, before its start Event begins and with no write offered, as CIB's `dispatchEvent(null)` evaluates them; the
 * start Event's begin offers the instance's delayed writes (`step/begin.ts#offerDelayed`, CIB-INT-0100). A called start
 * whose firing CIB repeats for an input the kernel does not offer is `unsupported` (`calledStartWrites`, CIB-LIM-0200).
 */
export function evaluateRoot(ctx: Ctx, at: ScopeOccurrenceId, state: State): Result<readonly [State, boolean]> {
  const evaluated = evaluateItems(ctx, standingStarts(ctx, state, at), state);
  if (!evaluated.ok) return failedWith(evaluated.failure);
  const [current, fired] = evaluated.value;
  const resolved = resolveContests(ctx, current, [], fired);
  if (!resolved.ok) return failedWith(resolved.failure);
  const [firings, dropped] = resolved.value;
  const after = fireAll(null, firings, recordDropped(current, dropped));
  const interrupted = firings.some((item) => withdrawsAround(ctx, after, at, item));
  const refused = calledStartWrites(ctx, after, at, interrupted, firings);
  return refused.ok ? committed([after, interrupted]) : failedWith(refused.failure);
}

/**
 * Lean's `evaluateTaken`: `Hooks.evaluateTaken`, a take's listener writes offered to every open item, the answer whether
 * a firing removes the scope occurrence `scope` the flow lies in, whose target then does not begin.
 */
export function evaluateTaken(
  ctx: Ctx, scope: ScopeOccurrenceId, writes: readonly WriteEvent[], state: State,
): Result<readonly [State, boolean]> {
  const beside = offerBeside(() => false, ctx, writes, state);
  if (!beside.ok) return failedWith(beside.failure);
  const [after, wrote] = beside.value;
  return committed([after, wrote.some((item) => withdrawsAround(ctx, after, scope, item))]);
}
