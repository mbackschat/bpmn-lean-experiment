/**
 * Correlation, transcribed from `Kernel/Feature/Correlation.lean`: whether a Message delivery or publication reaches a
 * waiting item. A sub-feature of its own, which `feature/subscriptions.ts` and `feature/work.ts` reach through their
 * hooks records and `population.ts` through `Hooks.correlates`: the modeled key under `MessageCorrelation.ModeledKey`,
 * the API criteria under `ApiCriteria`.
 *
 * Message key correlation as the specification bounds it: a criterion names one correlation key and the expression its
 * single property's value is bound to in the subscription's scope; the delivered value is the Message payload's. Both
 * must be non-empty Strings, compared by exact equality, and the criterion is evaluated when a delivery is matched, so
 * the current Property value decides. A commit evaluates it too, for every wait it leaves open, and refuses a step that
 * would leave one without a usable key (`usableKeys` in `step/commit.ts`).
 *
 * An API criterion (CIB-EXT-0025, PC-MESSAGE-08) holds for a waiting item over the waiting instance's own state;
 * `criterionReads` alone decides which scopes' variables it reads.
 */
import {
  MessageCorrelation,
  ValueTag,
  assertNever,
  compareStrings,
  elementActivity,
  programElement,
  triggerMessage,
  workReceive,
  type CorrelationCriterion,
  type Trigger,
  type Value,
} from "../il/types.js";
import {
  compareScopeOccurrenceId,
  CriterionTargetTag,
  FailureTag,
  SemanticCause,
  committed,
  failed,
  failedWith,
  instanceOf, instanceText,
  instanceRoot,
  localScope,
  messageChannelEquals,
  openItemAttachedTo,
  openItemPassive,
  openKindView,
  orderedAny,
  semanticFailure,
  type CorrelationMatch,
  type EvalContext,
  type MessageChannel,
  type OpenItem,
  type Result,
  type ScopeOccurrenceId,
  type State, orderedGet,
  requested,
} from "../state.js";
import { EvaluationTag, evalContext, subscriptionOf, type Ctx } from "../hooks.js";
import { criteriaRefusal } from "../state/criteria.js";

/**
 * Exact equality of kind and value of a queryable criterion value: `41` never equals `"41"`, and a held value of another
 * kind matches nothing. Every kind is named on both sides, so a new kind decides whether it matches (KD7,
 * `docs/REWRITE-2-PROPOSAL.md`).
 */
function sameKindAndValue(left: Value, right: Value): boolean {
  switch (left.tag) {
    case ValueTag.Null:
      switch (right.tag) {
        case ValueTag.Null:
          return true;
        case ValueTag.Bool:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Double:
        case ValueTag.Date:
        case ValueTag.String:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return false;
      }
      return assertNever(right);
    case ValueTag.Bool:
      switch (right.tag) {
        case ValueTag.Bool:
          return left.value === right.value;
        case ValueTag.Null:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Double:
        case ValueTag.Date:
        case ValueTag.String:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return false;
      }
      return assertNever(right);
    case ValueTag.Int:
      switch (right.tag) {
        case ValueTag.Int:
          return left.value === right.value;
        case ValueTag.Null:
        case ValueTag.Bool:
        case ValueTag.Decimal:
        case ValueTag.Double:
        case ValueTag.Date:
        case ValueTag.String:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return false;
      }
      return assertNever(right);
    case ValueTag.String:
      switch (right.tag) {
        case ValueTag.String:
          return left.value === right.value;
        case ValueTag.Null:
        case ValueTag.Bool:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Double:
        case ValueTag.Date:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return false;
      }
      return assertNever(right);
    case ValueTag.Decimal:
    case ValueTag.Double:
    case ValueTag.Date:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return false;
  }
  return assertNever(left);
}

/**
 * The scope occurrence whose variables are the waiting `item`'s own (CIB-EXT-0025): the scope an Event Sub-Process start
 * waits in, and for every other wait the one its holder owns, which is a boundary's host, a gateway arm's gateway and
 * otherwise the waiting occurrence itself. A holder without a scope of its own has none, never the enclosing one.
 */
function waitScope(state: State, item: OpenItem): ScopeOccurrenceId | null {
  return openItemPassive(item) ? item.scope : localScope(state, openItemAttachedTo(item) ?? item.id.occurrence);
}

/**
 * Whether a criterion naming `target` reads the variables of the scope occurrence `owner` for the waiting `item`
 * (CIB-EXT-0025): a Process variable those of every scope of the item's process instance, never a called or calling
 * instance's, and a local one those of the item's own scope alone (`waitScope`).
 */
function criterionReads(state: State, item: OpenItem, target: CorrelationMatch["target"], owner: ScopeOccurrenceId): boolean {
  switch (target.tag) {
    case CriterionTargetTag.ProcessVariable:
      return instanceRoot(state, owner) === instanceRoot(state, item.scope);
    case CriterionTargetTag.LocalVariable:
      return waitScope(state, item) === owner;
    case CriterionTargetTag.BusinessKey:
    case CriterionTargetTag.ProcessInstance:
      return false;
  }
  return assertNever(target);
}

/**
 * Whether `criterion` holds for the waiting `item`: `processVariable` and `localVariable` when some scope occurrence the
 * criterion reads (`criterionReads`) holds the name itself with an equal value (`sameKindAndValue`), so one name held in
 * two scopes matches with either value; `businessKey` the instance's own key, a called instance's own; `processInstance`
 * its public identifier. A null matches a present null, and an absent name nothing. The value is compared before the
 * scope, whose instance costs a climb.
 */
function criterionHolds(state: State, item: OpenItem, criterion: CorrelationMatch): boolean {
  const holds = (name: string): boolean => orderedAny(state.variables, (owner, own) => {
    const held = orderedGet(own, name, compareStrings);
    return held !== undefined && sameKindAndValue(held, criterion.expected) && criterionReads(state, item, criterion.target, owner);
  });
  const names = (actual: string | null): boolean => {
    const expected = criterion.expected;
    switch (expected.tag) {
      case ValueTag.String:
        return actual !== null && expected.value === actual;
      case ValueTag.Null:
      case ValueTag.Bool:
      case ValueTag.Int:
      case ValueTag.Decimal:
      case ValueTag.Double:
      case ValueTag.Date:
      case ValueTag.StringList:
      case ValueTag.List:
      case ValueTag.Map:
      case ValueTag.Opaque:
        return false;
    }
    return assertNever(expected);
  };
  const target = criterion.target;
  switch (target.tag) {
    case CriterionTargetTag.ProcessVariable:
    case CriterionTargetTag.LocalVariable:
      return holds(target.name);
    case CriterionTargetTag.BusinessKey:
      return names(orderedGet(state.slots.instances, instanceRoot(state, item.scope), compareScopeOccurrenceId)?.businessKey ?? null);
    case CriterionTargetTag.ProcessInstance:
      return names(instanceText(instanceOf(state, item.scope)));
  }
  return assertNever(target);
}

/**
 * Whether every one of a delivery's API `criteria` holds for the waiting `item` (`criterionHolds`), each on its own, the
 * empty list included, unless `criteriaRefusal` refuses the criteria under `ApiCriteria`.
 */
export function criteriaHold(state: State, item: OpenItem, criteria: readonly CorrelationMatch[]): Result<boolean> {
  const refusal = criteriaRefusal([MessageCorrelation.ApiCriteria], false, criteria);
  if (refusal !== null) return failedWith(refusal);
  return committed(criteria.every((entry) => criterionHolds(state, item, entry)));
}

function criteria(trigger: Trigger): readonly CorrelationCriterion[] {
  return triggerMessage(trigger)?.correlation ?? [];
}

/**
 * The key a criterion binds, evaluated in `variables`. An unbound key lies outside the key domain, so it is refused like
 * an empty or non-String one, never read as a mismatch, nor as the key BPMN calls not yet initialized, which the first
 * Message would set (§8.4.2): the state does not tell a key never set from one whose variable was removed.
 */
function keyValue(ctx: Ctx, context: EvalContext, criterion: CorrelationCriterion): Result<string> {
  const evaluation = ctx.evaluate(context, criterion.value);
  switch (evaluation.tag) {
    case EvaluationTag.Value: {
      const result = evaluation.result;
      switch (result.tag) {
        case ValueTag.String:
          if (result.value === "") {
            return failed(FailureTag.Unsupported, "correlation-key-empty"); // dynamic-only(capacity): a key's value is the run's data
          }
          return committed(result.value);
        case ValueTag.Null:
        case ValueTag.Bool:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Double:
        case ValueTag.Date:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return failed(FailureTag.Unsupported, "correlation-key-type"); // dynamic-only(capacity): a key's value type is the run's data
      }
      return assertNever(result);
    }
    case EvaluationTag.Failure:
      if (evaluation.code === "unknown-variable") {
        return failed(FailureTag.Unsupported, "correlation-key-unbound"); // dynamic-only(capacity): whether a key's variable is bound is the run's data
      }
      // Unreachable: `message.correlation.value` admits only a variable read, which fails only as `unknown-variable`.
      return failed(FailureTag.RolledBack, evaluation.code);
    case EvaluationTag.Unsupported:
      return failed(FailureTag.Unsupported, evaluation.code);
    case EvaluationTag.Request:
      return requested(evaluation.request);
  }
  return assertNever(evaluation);
}

/**
 * Whether the delivered `correlation` names exactly the criteria's keys, in order, each with the String its criterion
 * binds, under `MessageCorrelation.ModeledKey`, where a modeled key matches as `processVariable`. Criteria delivered to a
 * wait that models no key, and criteria `criteriaRefusal` refuses under that reading, are `unsupported` or `rejected`,
 * never a mismatch. Every bound key is evaluated before the delivered criteria are compared, so a key outside the key
 * domain refuses whatever number of criteria the delivery carries.
 */
function correlationMatches(
  ctx: Ctx,
  context: EvalContext,
  bound: readonly CorrelationCriterion[],
  correlation: readonly CorrelationMatch[],
): Result<boolean> {
  if (bound.length === 0 && correlation.length > 0) {
    return failed(FailureTag.Unsupported, "profile-message-correlation-api-criteria"); // dynamic-only(capacity): a delivery's criteria are its caller's
  }
  const refusal = criteriaRefusal([MessageCorrelation.ModeledKey], false, correlation);
  if (refusal !== null) return failedWith(refusal);
  const keys: string[] = [];
  for (const criterion of bound) {
    const expected = keyValue(ctx, context, criterion);
    if (!expected.ok) return failedWith(expected.failure);
    keys.push(expected.value);
  }
  if (bound.length !== correlation.length) return committed(false);
  for (const [index, criterion] of bound.entries()) {
    const matched = criterionMatches(criterion, correlation[index] as CorrelationMatch, keys[index] as string);
    if (!matched.ok || !matched.value) return matched;
  }
  return committed(true);
}

function criterionMatches(criterion: CorrelationCriterion, delivered: CorrelationMatch, expected: string): Result<boolean> {
  const target = delivered.target;
  switch (target.tag) {
    case CriterionTargetTag.ProcessVariable: {
      const value = delivered.expected;
      switch (value.tag) {
        case ValueTag.String:
          return committed(criterion.key === target.name && value.value === expected);
        case ValueTag.Null:
        case ValueTag.Bool:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Double:
        case ValueTag.Date:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return committed(false);
      }
      return assertNever(value);
    }
    // `criteriaRefusal` refused every other target before; the cases keep the switch total.
    case CriterionTargetTag.LocalVariable:
    case CriterionTargetTag.BusinessKey:
    case CriterionTargetTag.ProcessInstance:
      return committed(false);
  }
  return assertNever(target);
}

/**
 * Whether `correlation` accepts the waiting `item` whose subscription's `trigger` models the keys it binds:
 * under `ModeledKey` as `correlationMatches` says; under `ApiCriteria` as `criteriaHold` says, where admission leaves the
 * trigger without keys (`message.correlation.modeled`). `feature/subscriptions.ts` rechecks a firing with it.
 */
export function correlationAccepts(
  ctx: Ctx,
  state: State,
  item: OpenItem,
  trigger: Trigger,
  correlation: readonly CorrelationMatch[],
): Result<boolean> {
  switch (ctx.program.options.messageCorrelation) {
    case MessageCorrelation.ModeledKey:
      return correlationMatches(ctx, evalContext(state, ctx.program, item.scope), criteria(trigger), correlation);
    case MessageCorrelation.ApiCriteria:
      return criteriaHold(state, item, correlation);
  }
  return assertNever(ctx.program.options.messageCorrelation);
}

/**
 * `Hooks.correlates`. Under `ModeledKey` a publication reaches only a subscription that models a key. A Message wait
 * whose element declares no subscription (`subscriptionOf`) is a Receive Task's: it models no key
 * (`work.receive.correlation`), so a publication reaches it only under `ApiCriteria`, whose criteria the delivery that
 * follows reads alike (`feature/work.ts#triggerActivity`). On the unspecified channel it is
 * no event subscription of CIB's, and only a delivery addressed to its occurrence resumes it (CIB-INT-0004). No other
 * element opens such a wait, so a kind added later fails here instead of being delivered to under a Receive Task's rules.
 */
export function correlates(
  ctx: Ctx,
  item: OpenItem,
  channel: MessageChannel,
  correlation: readonly CorrelationMatch[],
  state: State,
): Result<boolean> {
  const waiting = openKindView(item.kind).channel;
  const subscription = subscriptionOf(ctx, item.element);
  if (waiting === null || !messageChannelEquals(waiting, channel)) return committed(false);
  if (subscription === null) {
    const element = programElement(ctx.program, item.element);
    const activity = element === null ? null : elementActivity(element);
    if (activity === null || workReceive(activity[1].work) === null) {
      return semanticFailure(SemanticCause.Invariant, "message-wait-without-subscription");
    }
    if (channel.messageId === null) return committed(false);
    switch (ctx.program.options.messageCorrelation) {
      case MessageCorrelation.ModeledKey:
        return committed(false);
      case MessageCorrelation.ApiCriteria:
        return criteriaHold(state, item, correlation);
    }
    return assertNever(ctx.program.options.messageCorrelation);
  }
  if (criteria(subscription.trigger).length === 0 && ctx.program.options.messageCorrelation === MessageCorrelation.ModeledKey) {
    return committed(false);
  }
  return correlationAccepts(ctx, state, item, subscription.trigger, correlation);
}
