/**
 * Work: a User Task's published detail and its completion's submission, transcribed from
 * `Kernel/Feature/Work/UserTask.lean`: the fields an open User Task publishes (`userTaskDetail`) and what an update makes
 * of them (`updatedTask`), then the scope-chain submission rule.
 *
 * `ProfileOptions.scopeChainSubmissionBytes` selects `NSD-TASK-01` of the nested embedded scope data specification
 * (CIB-EXT-0020): a User Task completion may name only variables a scope occurrence on the task's chain, its own frame
 * included (UTL-TASK-01), declares, below the root of its process instance, or, inside a called instance, the names its
 * Call copies across (`submissionNames`, CVM-TASK-01), each at most once, and the canonical JSON of the submission may
 * take at most the selected number of UTF-8 bytes. The name restriction is a profile admission restriction, not CIB
 * behaviour, which would create a root binding for an undeclared name. Anything else is `rejected` and changes nothing.
 */
import {
  ValueSourceTag, ValueTag, TaskDescription, TaskOperations, assertNever, candidateSplit, distinctCount, isAscii, parseJavaInt, taskPriority,
  valueSourceLiteral, withinJavaInt, type UserWork, type Value, type ValueSource,
} from "../../il/types.js";
import { instantText, resolveTaskDate, taskDate } from "../../il/moment.js";
import {
  scopeOccurrenceParent,
  FailureTag,
  committed,
  failed,
  instanceRoot,
  type Binding,
  type Result,
  type ScopeOccurrenceId,
  type State, ownVariables,
  scopeOf,
  orderedSize,
  Delegation,
  UserTaskUpdateTag,
  failedWith,
  requested,
  type EvalContext,
  type UserTaskDetail,
  type UserTaskUpdate,
} from "../../state.js";
import {
  EvaluationTag, MomentViewTag, NumberViewTag, TextViewTag, admitValues, arrayBytes, asMoment, asNumber, asText, collectionItems, ctxIdentifier, decimalOfDouble, entriesBytes, type Ctx,
} from "../../hooks.js";
import { submissionNames } from "./call.js";

/** The names the scope occurrences from `scope` up to, but not including, the root of its process instance declare. */
function declared(state: State, scope: ScopeOccurrenceId): readonly string[] {
  const top = instanceRoot(state, scope);
  const names: string[] = [];
  let current: ScopeOccurrenceId | null = scope;
  for (let fuel = orderedSize(state.scopes); fuel > 0 && current !== null && current !== top; fuel -= 1) {
    const at: ScopeOccurrenceId = current;
    names.push(...ownVariables(state, at).map(([name]) => name));
    current = scopeOccurrenceParent(scopeOf(state, at));
  }
  return names;
}

/** Check a submission to the User Task whose item runs in `scope` against `NSD-TASK-01` with the byte limit `limit`. */
export function check(ctx: Ctx, state: State, scope: ScopeOccurrenceId, limit: number, values: readonly Binding[]): Result<null> {
  const names = values.map(([name]) => name);
  const known = [...declared(state, scope), ...submissionNames(ctx, state, scope)];
  if (distinctCount(names) !== names.length) return failed(FailureTag.Rejected, "submission-duplicate-name");
  if (names.some((name) => !known.includes(name))) return failed(FailureTag.Rejected, "submission-undeclared-name");
  const sizes = entriesBytes(values);
  if (sizes === null) return failed(FailureTag.Rejected, "submission-value-domain");
  return arrayBytes(sizes) <= limit ? committed(null) : failed(FailureTag.Rejected, "submission-too-large");
}

/**
 * A User Task field's value when the task opens: a literal's text, or an expression's value read from the task's own
 * scope after its input mappings (`UserTaskActivityBehavior.java:54-63`, `TaskDecorator#decorate`). A failing evaluation
 * throws in CIB, which rolls back the input that opened the task.
 */
function fieldValue(ctx: Ctx, context: EvalContext, source: ValueSource): Result<Value> {
  switch (source.tag) {
    case ValueSourceTag.Literal:
      return committed({ tag: ValueTag.String, value: source.value });
    case ValueSourceTag.Expression: {
      const evaluation = ctx.evaluate(context, source.body);
      switch (evaluation.tag) {
        case EvaluationTag.Value:
          return committed(evaluation.result);
        case EvaluationTag.Failure:
          return failed(FailureTag.RolledBack, evaluation.code);
        case EvaluationTag.Unsupported:
          return failed(FailureTag.Unsupported, evaluation.code);
        case EvaluationTag.Request:
          return requested(evaluation.request);
      }
      return assertNever(evaluation);
    }
  }
  return assertNever(source);
}

/** An optional field read by `field`; an absent one is unset. */
function declaredField<T>(ctx: Ctx, context: EvalContext, field: (value: Value) => Result<T | null>,
  source: ValueSource | null): Result<T | null> {
  if (source === null) return committed(null);
  const value = fieldValue(ctx, context, source);
  return value.ok ? field(value.value) : value;
}

/**
 * The name or the assignee, which CIB casts to a String (`TaskDecorator.java:66-72`, `:154-158`): `null` leaves it
 * unset, and another type throws a `ClassCastException`, which rolls back the input that opened the task.
 */
function textField(code: string): (value: Value) => Result<string | null> {
  return (value) => {
    const text = asText(value);
    if (!text.ok) return text;
    switch (text.value.tag) {
      case TextViewTag.Text:
        return committed(text.value.value);
      case TextViewTag.Null:
        return committed(null);
      case TextViewTag.Other:
        return failed(FailureTag.RolledBack, code);
    }
    return assertNever(text.value);
  };
}

/** The assignee: the text its field gives (`textField`), an identifier (`ctxIdentifier`). */
function assigneeField(ctx: Ctx): (value: Value) => Result<string | null> {
  return (value) => {
    const user = textField("task-assignee-type")(value);
    return user.ok && user.value !== null ? ctxIdentifier(ctx, user.value) : user;
  };
}

/**
 * A due or follow-up date of a task that opens at `nowMs` (`TaskDecorator.java:82-119`), published as its UTC instant: CIB
 * takes a `Date` as it is and resolves a String through `DueDateBusinessCalendar`, of whose texts the kernel reads those of
 * `taskDate`; `null` leaves the date unset, and any other value throws, which rolls back the input that opened the task.
 */
function dateField(nowMs: number, code: string): (value: Value) => Result<string | null> {
  return (value) => {
    const moment = asMoment(value);
    if (!moment.ok) return moment;
    switch (moment.value.tag) {
      case MomentViewTag.Text: {
        const date = taskDate(moment.value.value);
        const instant = date === null ? null : resolveTaskDate(BigInt(nowMs), date);
        // dynamic-only(extension CIB-LIM-0092): a text CIB may read and the kernel does not, which a literal date states statically
        // (`work.user.dueDate`, `work.user.followUpDate`), or a period that leaves the years 1 to 9999
        return instant === null ? failed(FailureTag.Unsupported, "task-date-text") : committed(instantText(instant));
      }
      case MomentViewTag.Instant:
        return committed(instantText(moment.value.epochMs));
      case MomentViewTag.Null:
        return committed(null);
      case MomentViewTag.Other:
        return failed(FailureTag.RolledBack, code);
    }
    return assertNever(moment.value);
  };
}

/** A Number's priority, which CIB reads through `intValue`. */
function withinPriority(n: bigint): Result<number | null> {
  // dynamic-only(extension CIB-LIM-0093): CIB's `intValue` keeps the low 32 bits, a wrapped priority the kernel does not publish
  return withinJavaInt(n) ? committed(Number(n)) : failed(FailureTag.Unsupported, "task-priority-range");
}

/** An exact Decimal's priority. */
function fixedPriority(coefficient: bigint, scale: number): Result<number | null> {
  const unit = 10n ** BigInt(scale);
  // dynamic-only(extension CIB-LIM-0093): CIB's `BigDecimal.intValue` and `Double.intValue` truncate a fraction
  if (coefficient % unit !== 0n) return failed(FailureTag.Unsupported, "task-priority-fraction");
  return withinPriority(coefficient / unit);
}

/**
 * The priority (`TaskDecorator.java:121-143`): CIB reads a String through `Integer.parseInt` (`taskPriority`) and a
 * Number through `intValue`, which truncates and wraps outside `int`; a failing parse and a value neither a String nor
 * a Number throw, which rolls back the input that opened the task.
 */
function priorityField(value: Value): Result<number | null> {
  const number = asNumber(value);
  if (!number.ok) return number;
  const view = number.value;
  switch (view.tag) {
    case NumberViewTag.Text: {
      // dynamic-only(extension CIB-LIM-0093): `Integer.parseInt` reads Unicode digits the kernel does not decide
      if (!isAscii(view.value)) return failed(FailureTag.Unsupported, "task-priority-text");
      const parsed = taskPriority(view.value);
      if (parsed !== null) return committed(Number(parsed));
      // dynamic-only(extension CIB-LIM-0093): a `+` sign Java reads and the kernel refuses, as for a literal (`work.user.priority`)
      if (parseJavaInt(view.value) !== null) return failed(FailureTag.Unsupported, "task-priority-sign");
      return failed(FailureTag.RolledBack, "task-priority-text");
    }
    case NumberViewTag.Integer:
      return withinPriority(view.value);
    case NumberViewTag.Fixed:
      return fixedPriority(view.coefficient, view.scale);
    case NumberViewTag.Double: {
      const exact = decimalOfDouble(view.bits);
      // dynamic-only(extension CIB-LIM-0093): CIB's `Double.intValue` makes 0 of a NaN and an `int`'s bound of an infinity
      return exact === null ? failed(FailureTag.Unsupported, "task-priority-range") : fixedPriority(exact[0], Number(exact[1]));
    }
    case NumberViewTag.Null:
      // dynamic-only(extension CIB-LIM-0093): CIB keeps its own default priority, which the kernel does not publish
      return failed(FailureTag.Unsupported, "task-priority-default");
    case NumberViewTag.Other:
      return failed(FailureTag.RolledBack, "task-priority-type");
  }
  return assertNever(view);
}

/** One member of a candidate Collection, which CIB casts to a String as it adds it (`TaskEntity.java:797-813`). */
function candidateMember(value: Value): Result<string> {
  const text = asText(value);
  if (!text.ok) return text;
  switch (text.value.tag) {
    case TextViewTag.Text:
      return committed(text.value.value);
    case TextViewTag.Null:
      // dynamic-only(interpretation CIB-LIM-0094): the cast passes `null`, which CIB adds as an identity link naming neither a user nor a group
      return failed(FailureTag.Unsupported, "task-candidate-null");
    case TextViewTag.Other:
      return failed(FailureTag.RolledBack, "task-candidate-type");
  }
  return assertNever(text.value);
}

/**
 * One candidate entry's identifiers (`TaskDecorator.java:162-200`): a String split by `candidateSplit`, a Collection
 * taken member by member; `null` and any other value throw, which rolls back the input that opened the task.
 */
function candidateField(value: Value): Result<readonly string[]> {
  const members = collectionItems(value);
  if (members !== null) {
    const names: string[] = [];
    for (const item of members) {
      const member = candidateMember(item);
      if (!member.ok) return member;
      names.push(member.value);
    }
    return committed(names);
  }
  const text = asText(value);
  if (!text.ok) return text;
  switch (text.value.tag) {
    case TextViewTag.Text:
      return committed(candidateSplit(text.value.value));
    case TextViewTag.Null:
    case TextViewTag.Other:
      return failed(FailureTag.RolledBack, "task-candidate-type");
  }
  return assertNever(text.value);
}

/**
 * Every candidate entry's identifiers, in entry order, each held to its own bound (`ctxIdentifier`): the text or List that
 * names several is a value, bounded as one.
 */
function candidates(ctx: Ctx, context: EvalContext, entries: readonly ValueSource[]): Result<readonly string[]> {
  const found: string[] = [];
  for (const entry of entries) {
    const value = fieldValue(ctx, context, entry);
    if (!value.ok) return value;
    const names = candidateField(value.value);
    if (!names.ok) return names;
    found.push(...names.value);
  }
  // dynamic-only(interpretation CIB-LIM-0094): CIB publishes an empty entry as a candidate with the empty ID, which the canonical result cannot
  // hold, as for a literal (`work.user.emptyCandidate`, CIB-EXT-0011)
  if (found.some((name) => name.length === 0)) return failed(FailureTag.Unsupported, "task-candidate-empty");
  for (const name of found) {
    const identifier = ctxIdentifier(ctx, name);
    if (!identifier.ok) return identifier;
  }
  return committed(found);
}

/**
 * What an open User Task publishes, with the inputs it was given: each field read in CIB's order
 * (`TaskDecorator.java:48-64`, `:145-152`), from `context`, the task's own scope. The description is read only where the
 * profile publishes it (`TaskDescription.Published`, CIB-EXT-0050); an informational one is never evaluated.
 */
export function userTaskDetail(ctx: Ctx, context: EvalContext, task: UserWork, inputs: readonly Binding[]): Result<UserTaskDetail> {
  const name = declaredField(ctx, context, textField("task-name-type"), task.name);
  if (!name.ok) return name;
  const description = ctx.program.options.taskDescription === TaskDescription.Published
    ? declaredField(ctx, context, textField("task-description-type"), task.description)
    : committed(null);
  if (!description.ok) return description;
  const dueDate = declaredField(ctx, context, dateField(context.nowMs, "task-date-type"), task.dueDate);
  if (!dueDate.ok) return dueDate;
  const followUpDate = declaredField(ctx, context, dateField(context.nowMs, "task-date-type"), task.followUpDate);
  if (!followUpDate.ok) return followUpDate;
  const priority = declaredField(ctx, context, priorityField, task.priority);
  if (!priority.ok) return priority;
  const assignee = declaredField(ctx, context, assigneeField(ctx), task.assignee);
  if (!assignee.ok) return assignee;
  const candidateUsers = candidates(ctx, context, task.candidateUsers);
  if (!candidateUsers.ok) return candidateUsers;
  const candidateGroups = candidates(ctx, context, task.candidateGroups);
  if (!candidateGroups.ok) return candidateGroups;
  return committed({
    name: name.value,
    assignee: assignee.value,
    candidateUsers: candidateUsers.value,
    candidateGroups: candidateGroups.value,
    formKey: task.form.key === null ? null : valueSourceLiteral(task.form.key),
    formFields: task.form.fields,
    dueDate: dueDate.value,
    followUpDate: followUpDate.value,
    priority: priority.value,
    inputs,
    description: description.value,
    owner: null,
    delegation: null,
    locals: [],
  });
}

/**
 * Lean's `updatedTask`: what an update makes of a task's detail, as CIB's `TaskService` call of its name changes the
 * task. Refused under a profile without `TaskOperations.TaskService` (`task-operations`). A task of a suspended instance
 * rejects every update that sets its assignee or owner (`ensureTaskActive`, `TaskEntity.java:898-947`); a claim by the
 * user who holds the task sets nothing and passes (`ClaimTaskCmd.java:55-61`). A claim of a task another user holds is
 * rejected (`task-claimed`), and so is an owner of `null` (`task-owner-null`, `AbstractAddIdentityLinkCmd.java:74-82`). A
 * delegation makes the assignee the owner when there is none and assigns the delegate; a resolution assigns the owner
 * back (`TaskEntity.java:393-404`). A resolution's variables are refused (`task-resolve-variables`). The task's own
 * variables fire no Conditional Event (`TaskEntity.java:565-569`).
 */
export function updatedTask(ctx: Ctx, task: UserTaskDetail, update: UserTaskUpdate, suspended: boolean): Result<UserTaskDetail> {
  const active = (next: UserTaskDetail): Result<UserTaskDetail> =>
    suspended ? failed(FailureTag.Rejected, "task-suspended") : committed(next);
  switch (ctx.program.options.taskOperations) {
    case TaskOperations.Refused:
      // dynamic-only(extension CIB-EXT-0065): an input, which no admission sees; the standards profile has no task operation
      return failed(FailureTag.Unsupported, "task-operations");
    case TaskOperations.TaskService:
      switch (update.tag) {
        case UserTaskUpdateTag.Assign: return active({ ...task, assignee: update.user });
        case UserTaskUpdateTag.Claim:
          if (update.user === null) return active({ ...task, assignee: null });
          if (task.assignee === update.user) return committed(task);
          if (task.assignee !== null) return failed(FailureTag.Rejected, "task-claimed");
          return active({ ...task, assignee: update.user });
        case UserTaskUpdateTag.SetOwner:
          if (update.user === null) return failed(FailureTag.Rejected, "task-owner-null");
          return active({ ...task, owner: update.user });
        case UserTaskUpdateTag.Delegate:
          return active({ ...task, delegation: Delegation.Pending, owner: task.owner ?? task.assignee, assignee: update.user });
        case UserTaskUpdateTag.Resolve:
          // dynamic-only(extension CIB-EXT-0065): an input, which no admission sees; a resolution writes no variable yet
          if (update.variables.length > 0) return failed(FailureTag.Unsupported, "task-resolve-variables");
          return active({ ...task, delegation: Delegation.Resolved, assignee: task.owner });
        case UserTaskUpdateTag.SetLocals: {
          const admitted = admitValues(ctx.program.options.bounds, update.values.map(([, value]) => value));
          if (!admitted.ok) return failedWith(admitted.failure);
          const kept = task.locals.filter(([name]) => !update.values.some(([written]) => written === name));
          return committed({ ...task, locals: [...kept, ...update.values] });
        }
        case UserTaskUpdateTag.RemoveLocals:
          return committed({ ...task, locals: task.locals.filter(([name]) => !update.names.includes(name)) });
      }
      return assertNever(update);
  }
  return assertNever(ctx.program.options.taskOperations);
}
