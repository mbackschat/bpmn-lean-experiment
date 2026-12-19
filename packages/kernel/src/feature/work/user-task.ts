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
  utcInstant, valueSourceLiteral, withinJavaInt, type UserWork, type Value, type ValueSource,
} from "../../il/types.js";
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
import { EvaluationTag, admitValues, arrayBytes, entriesBytes, type Ctx } from "../../hooks.js";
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
    switch (value.tag) {
      case ValueTag.String:
        return committed(value.value);
      case ValueTag.Null:
        return committed(null);
      case ValueTag.Double:
      case ValueTag.Date:
        // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
        return failed(FailureTag.Unsupported, "value-kind");
      case ValueTag.Bool:
      case ValueTag.Int:
      case ValueTag.Decimal:
      case ValueTag.StringList:
      case ValueTag.List:
      case ValueTag.Map:
      case ValueTag.Opaque:
        return failed(FailureTag.RolledBack, code);
    }
    return assertNever(value);
  };
}

/**
 * A due or follow-up date (`TaskDecorator.java:82-119`): CIB resolves a String through `DueDateBusinessCalendar`, of
 * which the kernel publishes only the `utcInstant` form, which CIB reads as that same instant; `null` leaves the date
 * unset, and a value neither a String nor a `Date` throws, which rolls back the input that opened the task.
 */
function dateField(code: string): (value: Value) => Result<string | null> {
  return (value) => {
    switch (value.tag) {
      case ValueTag.String:
        // dynamic-only(extension CIB-LIM-0092): a duration from now or a zoned form, resolved against CIB's clock and zone, which a literal date
        // states statically (`work.user.dueDate`, `work.user.followUpDate`)
        return utcInstant(value.value) ? committed(value.value) : failed(FailureTag.Unsupported, "task-date-text");
      case ValueTag.Null:
        return committed(null);
      case ValueTag.Double:
      case ValueTag.Date:
        // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
        return failed(FailureTag.Unsupported, "value-kind");
      case ValueTag.Bool:
      case ValueTag.Int:
      case ValueTag.Decimal:
      case ValueTag.StringList:
      case ValueTag.List:
      case ValueTag.Map:
      case ValueTag.Opaque:
        return failed(FailureTag.RolledBack, code);
    }
    return assertNever(value);
  };
}

/** A Number's priority, which CIB reads through `intValue`. */
function withinPriority(n: bigint): Result<number | null> {
  // dynamic-only(extension CIB-LIM-0093): CIB's `intValue` keeps the low 32 bits, a wrapped priority the kernel does not publish
  return withinJavaInt(n) ? committed(Number(n)) : failed(FailureTag.Unsupported, "task-priority-range");
}

/**
 * The priority (`TaskDecorator.java:121-143`): CIB reads a String through `Integer.parseInt` (`taskPriority`) and a
 * Number through `intValue`, which truncates and wraps outside `int`; a failing parse and a value neither a String nor
 * a Number throw, which rolls back the input that opened the task.
 */
function priorityField(value: Value): Result<number | null> {
  switch (value.tag) {
    case ValueTag.String: {
      // dynamic-only(extension CIB-LIM-0093): `Integer.parseInt` reads Unicode digits the kernel does not decide
      if (!isAscii(value.value)) return failed(FailureTag.Unsupported, "task-priority-text");
      const parsed = taskPriority(value.value);
      if (parsed !== null) return committed(Number(parsed));
      // dynamic-only(extension CIB-LIM-0093): a `+` sign Java reads and the kernel refuses, as for a literal (`work.user.priority`)
      if (parseJavaInt(value.value) !== null) return failed(FailureTag.Unsupported, "task-priority-sign");
      return failed(FailureTag.RolledBack, "task-priority-text");
    }
    case ValueTag.Int:
      return withinPriority(BigInt(value.value));
    case ValueTag.Decimal: {
      const unit = 10n ** BigInt(value.scale);
      // dynamic-only(extension CIB-LIM-0093): CIB's `BigDecimal.intValue` truncates a fraction
      if (value.coefficient % unit !== 0n) return failed(FailureTag.Unsupported, "task-priority-fraction");
      return withinPriority(value.coefficient / unit);
    }
    case ValueTag.Null:
      // dynamic-only(extension CIB-LIM-0093): CIB keeps its own default priority, which the kernel does not publish
      return failed(FailureTag.Unsupported, "task-priority-default");
    case ValueTag.Double:
    case ValueTag.Date:
      // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
      return failed(FailureTag.Unsupported, "value-kind");
    case ValueTag.Bool:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return failed(FailureTag.RolledBack, "task-priority-type");
  }
  return assertNever(value);
}

/** One member of a candidate Collection, which CIB casts to a String as it adds it (`TaskEntity.java:797-813`). */
function candidateMember(value: Value): Result<string> {
  switch (value.tag) {
    case ValueTag.String:
      return committed(value.value);
    case ValueTag.Null:
      // dynamic-only(interpretation CIB-LIM-0094): the cast passes `null`, which CIB adds as an identity link naming neither a user nor a group
      return failed(FailureTag.Unsupported, "task-candidate-null");
    case ValueTag.Double:
    case ValueTag.Date:
      // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
      return failed(FailureTag.Unsupported, "value-kind");
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return failed(FailureTag.RolledBack, "task-candidate-type");
  }
  return assertNever(value);
}

/**
 * One candidate entry's identifiers (`TaskDecorator.java:162-200`): a String split by `candidateSplit`, a Collection
 * taken member by member; `null` and any other value throw, which rolls back the input that opened the task.
 */
function candidateField(value: Value): Result<readonly string[]> {
  switch (value.tag) {
    case ValueTag.String:
      return committed(candidateSplit(value.value));
    case ValueTag.StringList:
      return committed(value.items);
    case ValueTag.List: {
      const names: string[] = [];
      for (const item of value.items) {
        const member = candidateMember(item);
        if (!member.ok) return member;
        names.push(member.value);
      }
      return committed(names);
    }
    case ValueTag.Double:
    case ValueTag.Date:
      // dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
      return failed(FailureTag.Unsupported, "value-kind");
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return failed(FailureTag.RolledBack, "task-candidate-type");
  }
  return assertNever(value);
}

/** Every candidate entry's identifiers, in entry order. */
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
  return found.some((name) => name.length === 0) ? failed(FailureTag.Unsupported, "task-candidate-empty") : committed(found);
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
  const dueDate = declaredField(ctx, context, dateField("task-date-type"), task.dueDate);
  if (!dueDate.ok) return dueDate;
  const followUpDate = declaredField(ctx, context, dateField("task-date-type"), task.followUpDate);
  if (!followUpDate.ok) return followUpDate;
  const priority = declaredField(ctx, context, priorityField, task.priority);
  if (!priority.ok) return priority;
  const assignee = declaredField(ctx, context, textField("task-assignee-type"), task.assignee);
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
