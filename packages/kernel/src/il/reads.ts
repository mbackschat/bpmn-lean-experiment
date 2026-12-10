/**
 * What an element reads, transcribed from `Kernel/IL/Reads.lean`: the names an expression, a mapping list or an element
 * reads, over-approximated where the text cannot show it: a JUEL or foreign expression reads every name, a
 * Multi-Instance definition reads every name when its element begins, and so does a Script Task, whose effect opens with
 * every visible variable. `il/footprint.ts` builds branch footprints from these reads, and `step/release.ts` releases a
 * held occurrence on a write of a name its InputSet's availability reads (`releaseReads`), which is narrower than what it
 * reads as it begins (`beginReads`).
 */
import {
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
  assertNever,
  elementActivity,
  elementEnvelope,
  programDecision,
  workCall,
  valueSourceLiteral,
  type Element,
  type Expression,
  type Mapping,
  type Program,
  type RuleWork,
} from "./types.js";
import { DecisionLogicTag, InputExpressionTag, type InputExpression } from "./types/decision.js";
import { workReader } from "./types/work.js";

/** A set of variable names, or every name. */
export type NameSet = Readonly<{ names: readonly string[]; all: boolean }>;

export const noNames: NameSet = { names: [], all: false };

export const union = (left: NameSet, right: NameSet): NameSet => ({ names: [...left.names, ...right.names], all: left.all || right.all });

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

/**
 * The variable inputs of the decision table a Business Rule Task's work names, or `null` where a name cannot be told: a
 * decision key that is an expression or names no decision, a decision without a table, an input that is no variable.
 * Admission refuses each (`work.rule.decisionExpression`, `work.rule.decisionMissing`, `decision.logic`,
 * `decision.literalExpression`, `decision.inputExpression`), so `workReads` counts every name for them only to stay an over-approximation.
 */
export function decisionInputs(program: Program, work: RuleWork): readonly string[] | null {
  const key = valueSourceLiteral(work.decision);
  const decision = key === null ? null : programDecision(program, key);
  if (decision === null) return null;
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

/** The variable a decision input reads, `null` for an expression. */
function inputVariable(expression: InputExpression): string | null {
  switch (expression.tag) {
    case InputExpressionTag.Variable: return expression.name;
    case InputExpressionTag.Foreign: return null;
  }
  return assertNever(expression);
}

/**
 * What `element`'s work reads beside its mappings (`workReader`): every name for a Script Task, whose effect opens with
 * every visible variable (`feature/work.ts#scriptSnapshot`), and a Business Rule Task's decision table's variable inputs
 * (`decisionInputs`, `feature/decision.ts#readInput`).
 */
export function workReads(program: Program, element: Element): NameSet {
  const activity = elementActivity(element);
  const reader = activity === null ? null : workReader(activity[1].work);
  if (reader === null) return noNames;
  if (reader.rule === null) return { names: [], all: true };
  const names = decisionInputs(program, reader.rule);
  return names === null ? { names: [], all: true } : { names, all: false };
}

/**
 * What `element` reads when it begins: its input mappings, every name for a Multi-Instance definition, whose count,
 * collection and condition it evaluates then or later in the closure, and what its work reads (`workReads`), which a
 * Script Task's effect and a Business Rule Task's decision read as it begins.
 */
export function beginReads(program: Program, element: Element): NameSet {
  const envelope = elementEnvelope(element);
  const own = envelope === null ? noNames : union(mappingReads(envelope.inputs), { names: [], all: envelope.multiInstance !== null });
  return union(own, workReads(program, element));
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
 * Associations, its envelope's (`feature/work.ts#arriveActivity`, `feature/scopes.ts#enter`) and a Call's copies
 * (`feature/work/call.ts#invoke`), and for a Multi-Instance body under `Hold` its count or collection (`heldLoopReads`).
 * No input parameter, whose failure rolls back rather than holds, no work's own reads (a Script Task's snapshot, a
 * decision's inputs) and no completion condition is among them, though `beginReads` counts them for the walk.
 */
export function releaseReads(program: Program, element: Element): NameSet {
  return union(associationReads([...(elementEnvelope(element)?.inputs ?? []), ...callInputs(element)]), heldLoopReads(program, element));
}
