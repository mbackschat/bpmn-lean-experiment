/**
 * What an element reads, transcribed from `Kernel/IL/Reads.lean`: the names an expression, a mapping list or an element
 * reads, over-approximated where the text cannot show it: a JUEL or foreign expression reads every name, a
 * Multi-Instance definition reads every name when its element begins, and so does a Script Task, whose effect opens with
 * every visible variable. `il/footprint.ts` builds branch footprints from these reads, and `step/release.ts` releases a
 * held occurrence on a write of a name its InputSet's availability reads (`releaseReads`), which is narrower than what it
 * reads as it begins (`beginReads`).
 */
import {
  allVariables,
  copiedMappings,
  InstanceCountTag,
  MappingDialect,
  MultiInstanceBinding,
  MultiInstanceInputFailure,
  type MultiInstance,
  MappingSourceTag,
  ParameterNodeTag,
  type MappingSource,
  type ParameterNode,
  ExpressionTag,
  SimpleBooleanTag,
  TaskDescription,
  ValueSourceTag,
  assertNever,
  elementActivity,
  elementEnvelope,
  elementEvent,
  elementGateway,
  elementStart,
  eventPayloadThrow,
  elementHeader,
  programCaller,
  programDecisionSelected,
  throwView,
  triggerView,
  workCall,
  userPropertyWrites,
  workUser,
  valueSourceLiteral,
  type CallWork,
  type Element,
  type Expression,
  type Mapping,
  type ProfileOptions,
  type Program,
  type RuleWork,
  type CallerRef,
  type Trigger,
  type UserWork,
  type ValueSource,
  type VariableCopy,
} from "./types.js";
import { type Decision, DecisionLogicTag, InputExpressionTag, type InputExpression } from "./types/decision.js";
import { workReader } from "./types/work.js";

/** The node table of a JUEL text. */
type JuelText = Extract<Expression, { readonly tag: ExpressionTag.Juel }>["nodes"];

/**
 * A set of variable names, or every name. `texts` carries the node tables of the JUEL texts among the reads: a text counts
 * as every name, and what its identifiers name only its admission reads (`admission/data.ts` `juelNames`), so nothing that
 * compares name sets looks at them.
 */
export type NameSet = Readonly<{ names: readonly string[]; all: boolean; texts?: readonly JuelText[] }>;

export const noNames: NameSet = { names: [], all: false };

export const union = (left: NameSet, right: NameSet): NameSet => ({
  names: [...left.names, ...right.names], all: left.all || right.all, texts: [...(left.texts ?? []), ...(right.texts ?? [])],
});

export const meets = (left: NameSet, right: NameSet): boolean =>
  (left.all && (right.all || right.names.length > 0)) || (right.all && left.names.length > 0) ||
  left.names.some((name) => right.names.includes(name));

/**
 * The names an expression reads. A JUEL or foreign text counts as reading every name: a JUEL method or the `execution`
 * object can read a variable no identifier names.
 */
export function expressionReads(expression: Expression): NameSet {
  switch (expression.tag) {
    case ExpressionTag.Literal:
      return noNames;
    case ExpressionTag.Variable:
      return { names: [expression.name], all: false };
    case ExpressionTag.SimpleBoolean:
      return expression.body.tag === SimpleBooleanTag.Literal ? noNames : { names: [expression.body.name], all: false };
    case ExpressionTag.Juel:
      return { names: [], all: true, texts: [expression.nodes] };
    case ExpressionTag.Foreign:
    case ExpressionTag.Unread:
      return { names: [], all: true };
    case ExpressionTag.Script:
      return { names: [], all: true };
  }
  return assertNever(expression);
}

/**
 * What a mapping's source reads: an expression's reads (`expressionReads`), and a structured value's, its leaves and its
 * map keys, every name under a `camunda:script` node, which may read any variable.
 */
export function sourceReads(source: MappingSource): NameSet {
  switch (source.tag) {
    case MappingSourceTag.Expression:
      return expressionReads(source.body);
    case MappingSourceTag.Structured:
      return source.nodes.reduce((found, node) => union(found, parameterNodeReads(node)), noNames);
  }
  return assertNever(source);
}

/** A container's children are nodes of their own, so it reads nothing itself. */
function parameterNodeReads(node: ParameterNode): NameSet {
  switch (node.tag) {
    case ParameterNodeTag.Value:
      return expressionReads(node.body);
    case ParameterNodeTag.List:
    case ParameterNodeTag.Several:
      return noNames;
    case ParameterNodeTag.Map:
      return node.entries.reduce((found, entry) => union(found, expressionReads(entry.keyValue)), noNames);
    case ParameterNodeTag.Script:
      return { names: [], all: true };
  }
  return assertNever(node);
}

export const mappingReads = (mappings: readonly Mapping[]): NameSet =>
  mappings.reduce((found, mapping) => union(found, sourceReads(mapping.source)), noNames);

/** What a list of configuration values reads: nothing given literally, else what each expression reads. */
export const valuesRead = (values: readonly (ValueSource | null)[]): NameSet =>
  values.reduce<NameSet>((found, value) =>
    value === null || value.tag === ValueSourceTag.Literal ? found : union(found, expressionReads(value.body)), noNames);

/**
 * Lean's `retryReads`: what a failed job of `element` evaluates for its retry cycle (`hooks.ts#retryCycleOf`, R-44):
 * every cycle the element, its loop's inner instances and its boundaries carry, over the first one the failing job's
 * site picks. The failed job's run is a unit of the closure, so a branch writing a name a cycle reads races it. Admission
 * refuses an expression cycle under every profile, the order-invariant one included (`job.retryCycleExpression`), so no
 * admitted program reads one here; the account names the read all the same, as the evaluation is the kernel's.
 */
export function retryReads(element: Element): NameSet {
  const envelope = elementEnvelope(element);
  const own = envelope === null ? [] : [...envelope.retryCycles, ...(envelope.multiInstance?.retryCycles ?? []),
    ...envelope.boundaries.flatMap((boundary) => boundary.envelope.retryCycles)];
  const payload = elementEvent(element)?.[1] ?? elementGateway(element)?.[1] ?? elementStart(element)?.[1] ?? null;
  return valuesRead([...own, ...(payload?.envelope.retryCycles ?? [])]);
}

/** What a copy list reads: its mappings' sources, and every name for a `variables="all"` entry. */
export const copyReads = (copies: readonly VariableCopy[]): NameSet =>
  union(mappingReads(copiedMappings(copies)), { names: [], all: allVariables(copies).length > 0 });

/** Lean's `tableInputs?`: the variable inputs of `decision`'s own table, or `null` for no table or an input that is no variable. */
export function tableInputs(decision: Decision): readonly string[] | null {
  switch (decision.logic.tag) {
    case DecisionLogicTag.Table: {
      const names = decision.logic.value.inputs.map((input) => inputVariable(input.expression));
      return names.every((name) => name !== null) ? names : null;
    }
    case DecisionLogicTag.LiteralExpression: return null;
    case DecisionLogicTag.Foreign: return null;
  }
  return assertNever(decision.logic);
}

/**
 * Lean's `requiredInputs`: the variable inputs of `decision` and, transitively, of each decision it requires, which CIB
 * evaluates first over the same variables (`DefaultDmnDecisionContext.java:70-90` in the pinned engine-dmn); a requirement
 * is the `#id` reference of another decision of the same resource. `null` as `tableInputs` says, for a reference to no
 * decision of the resource (a required input included), or for a chain longer than `fuel`, which a cycle reaches.
 */
export function requiredInputs(decisions: readonly Decision[], fuel: number, decision: Decision): readonly string[] | null {
  if (fuel === 0) return null;
  const own = tableInputs(decision);
  if (own === null) return null;
  const required: string[] = [];
  for (const href of decision.requires) {
    const next = decisions.find((each) => `#${each.id}` === href);
    const inner = next === undefined ? null : requiredInputs(decisions, fuel - 1, next);
    if (inner === null) return null;
    required.push(...inner);
  }
  return [...own, ...required];
}

/**
 * Lean's `decisionInputs`: the variables a Business Rule Task's decision reads, its required decisions' included
 * (`requiredInputs`), or `null` where a name cannot be told: a decision key that is an expression or names no decision, or
 * as `requiredInputs` says. Admission refuses each (`work.rule.decisionExpression`, `work.rule.decisionMissing`,
 * `decision.logic`, `decision.literalExpression`, `decision.inputExpression`, `decision.requirements`), so `workReads`
 * counts every name for them only to stay an over-approximation (R-47).
 */
export function decisionInputs(program: Program, caller: CallerRef, work: RuleWork): readonly string[] | null {
  const selected = programDecisionSelected(program, caller, work);
  return selected === null ? null : requiredInputs(selected[0].decisions, selected[0].decisions.length + 1, selected[1]);
}

/** The variable a decision input reads, `null` for an expression. */
function inputVariable(expression: InputExpression): string | null {
  switch (expression.tag) {
    case InputExpressionTag.Variable: return expression.name;
    case InputExpressionTag.Foreign: return null;
  }
  return assertNever(expression);
}

/**
 * What a User Task reads as it opens: every field it publishes (`feature/work.ts#userTaskDetail`), its description only
 * where the profile publishes one (`TaskDescription.Published`), the schedule of every task listener's Timer and its
 * properties' sources (R-51): its begin evaluates them all, and a timeout is no subscription for `armingReads`. The Timers
 * are those of the timeouts it opens (`feature/work.ts#openTimers`) on every model CIB deploys, where only a `timeout`
 * listener carries one and must name an identifier (`BpmnParse.java:3098-3104`), and otherwise more.
 */
const userReads = (options: ProfileOptions, task: UserWork): NameSet =>
  union(valuesRead([task.name, task.assignee, task.dueDate, task.followUpDate, task.priority,
    options.taskDescription === TaskDescription.Published ? task.description : null, ...task.candidateUsers, ...task.candidateGroups,
    ...task.taskListeners.flatMap((listener) => listener.timer === null ? [] : [listener.timer.schedule.value])]),
    mappingReads(userPropertyWrites(task)));

/**
 * What a Call reads as it starts its called instance: the copies it maps in, every name for a `variables="all"` entry,
 * and the business key it gives (`invoke`).
 */
const callReads = (work: CallWork): NameSet =>
  work.businessKeys.reduce((found, key) => union(found, expressionReads(key)), copyReads(work.inputs));

/**
 * What `element`'s work reads beside its envelope's mappings: every name for a Script Task, whose effect opens with
 * every visible variable (`feature/work.ts#scriptSnapshot`), a Business Rule Task's decision table's variable inputs
 * (`decisionInputs`, `feature/decision.ts#readInput`), a User Task's fields (`userReads`) and a Call's copies and
 * business key (`callReads`).
 */
export function workReads(program: Program, element: Element): NameSet {
  const activity = elementActivity(element);
  if (activity === null) return noNames;
  const work = activity[1].work;
  const reader = workReader(work);
  const user = workUser(work);
  const call = workCall(work);
  const names = reader === null ? [] : reader.rule === null ? null
    : decisionInputs(program, programCaller(program, elementHeader(element)), reader.rule);
  return union(names === null ? { names: [], all: true } : { names, all: false },
    union(user === null ? noNames : userReads(program.options, user), call === null ? noNames : callReads(call)));
}

/**
 * What a throw reads as it runs: a Signal's name, payload and business key (`feature/propagation/throws.ts`). Every
 * other throw evaluates nothing.
 */
export function throwReads(element: Element): NameSet {
  const event = elementEvent(element);
  const thrown = event === null ? null : eventPayloadThrow(event[1]);
  const record = thrown === null ? null : throwView(thrown).broadcast;
  return record === null ? noNames : union(valuesRead([record.name]),
    union(copyReads(record.payload), record.businessKey === null ? noNames : expressionReads(record.businessKey)));
}

/**
 * What opening a subscription evaluates once besides a condition: a Timer's value and a Message's or Signal's name
 * (`feature/subscriptions.ts#waitKind`). A write ordered against the opening changes what the subscription waits for
 * until it ends.
 */
export function armingReads(trigger: Trigger): NameSet {
  const view = triggerView(trigger);
  return valuesRead([view.timer?.schedule.value ?? null, view.message?.name ?? null, view.signal?.name ?? null]);
}

/** Lean's `eventInputReads`: what an Event's input mappings read, which its frame's entry evaluates (`enterEvent`). */
function eventInputReads(element: Element): NameSet {
  const event = elementEvent(element);
  return event === null ? noNames : mappingReads(event[1].envelope.inputs);
}

/**
 * What `element` reads when it begins: its input mappings (an Event's `eventInputReads`), every name for a Multi-Instance
 * definition, whose count, collection and condition it evaluates then or later in the closure, what its work reads
 * (`workReads`) and what its throw reads (`throwReads`). What the subscriptions its begin opens evaluate is `armingReads`'s.
 */
export function beginReads(program: Program, element: Element): NameSet {
  const envelope = elementEnvelope(element);
  const own = envelope === null ? noNames : union(mappingReads(envelope.inputs), { names: [], all: envelope.multiInstance !== null });
  return union(own, union(workReads(program, element), union(throwReads(element), eventInputReads(element))));
}

/**
 * The value copies a Call maps into its called instance, none for other work: the extraction admission, `releaseReads`
 * and the laws share; `invoke` maps the same set, `copiedMappings(work.inputs)`.
 */
export function callInputs(element: Element): readonly Mapping[] {
  const activity = elementActivity(element);
  const call = activity === null ? null : workCall(activity[1].work);
  return call === null ? [] : copiedMappings(call.inputs);
}

/**
 * What the sources of `mappings`' Data Associations read: the only mappings whose failed source leaves an InputSet
 * unavailable (`evaluateMappingsWith`), where an input parameter's rolls the command back and a `callVariable` copy reads
 * null.
 */
export const associationReads = (mappings: readonly Mapping[]): NameSet =>
  mappingReads(mappings.filter((mapping) => mapping.dialect === MappingDialect.DataAssociation));

/**
 * The local each instance of a loop holds its item in under `binding`: the Data Input the item's association feeds, or
 * the `inputDataItem`'s `name`, none when it has no name, else `camunda:elementVariable`, which admission admits only
 * without an `inputDataItem` (CIB-INT-0014, `BpmnParse.java:1863-1873`).
 */
export function multiInstanceItemUnder(loop: MultiInstance, binding: MultiInstanceBinding): string | null {
  switch (binding) {
    case MultiInstanceBinding.DataAssociations:
      return loop.inputDataItem;
    case MultiInstanceBinding.LoopReferences:
      return loop.inputDataItemName ?? loop.elementVariable;
  }
  return assertNever(binding);
}

/**
 * The expression a loop's collection is read from under `binding`: the Data Association reading the reader folds into
 * the count, or the variable `loopDataInputRef` names (CIB-INT-0014, `BpmnParse#parseMultiInstanceLoopCharacteristics`),
 * which a loop given by `camunda:collection` does not have.
 */
export function multiInstanceCollectionUnder(loop: MultiInstance, binding: MultiInstanceBinding, items: Expression): Expression {
  switch (binding) {
    case MultiInstanceBinding.LoopReferences:
      return loop.loopDataInputRef === null ? items : { tag: ExpressionTag.Variable, name: loop.loopDataInputRef };
    case MultiInstanceBinding.DataAssociations:
      return items;
  }
  return assertNever(binding);
}

/**
 * What a Multi-Instance body reads as its entry reads the count or the collection (`feature/multi-instance.ts#entryRead`);
 * nothing for a loop with both or neither, whose entry is `unsupported` whatever the variables hold.
 */
export function loopEntryReads(binding: MultiInstanceBinding, loop: MultiInstance): NameSet {
  const count = loop.count;
  switch (count.tag) {
    case InstanceCountTag.Collection:
      return expressionReads(multiInstanceCollectionUnder(loop, binding, count.items));
    case InstanceCountTag.Cardinality:
      return expressionReads(count.count);
    case InstanceCountTag.CountAndCollection:
    case InstanceCountTag.Absent:
      return noNames;
  }
  return assertNever(count);
}

/**
 * What a Multi-Instance body of `element` reads on entry where an unavailable read holds it
 * (`MultiInstanceInputFailure.Hold`); nothing under `Rollback`, where it never holds, or without a loop.
 */
export function heldLoopReads(program: Program, element: Element): NameSet {
  if (program.options.multiInstanceInputFailure !== MultiInstanceInputFailure.Hold) return noNames;
  const loop = elementEnvelope(element)?.multiInstance ?? null;
  return loop === null ? noNames : loopEntryReads(program.options.multiInstanceBinding, loop);
}

/**
 * The names a held occurrence of `element`'s InputSet availability reads when it is evaluated again at its release
 * (`step/release.ts`), exactly those whose value can turn an unavailable read available: the sources of its Data Input
 * Associations, its envelope's (`feature/work.ts#enterActivity`, `feature/scopes.ts#enter`) and a Call's copies
 * (`feature/work/call.ts#invoke`), and for a Multi-Instance body under `Hold` its count or collection (`heldLoopReads`).
 * No input parameter, whose failure rolls back rather than holds, no work's own reads (a Script Task's snapshot, a
 * decision's inputs) and no completion condition is among them, though `beginReads` counts them for the walk.
 */
export function releaseReads(program: Program, element: Element): NameSet {
  return union(associationReads([...(elementEnvelope(element)?.inputs ?? []), ...callInputs(element)]), heldLoopReads(program, element));
}
