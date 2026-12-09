/**
 * What an element reads, transcribed from `Kernel/IL/Reads.lean`: the names an expression, a mapping list or an element
 * reads, over-approximated where the text cannot show it: a JUEL or foreign expression reads every name, a
 * Multi-Instance definition reads every name when its element begins, and so does a Script Task, whose effect opens with
 * every visible variable. `il/footprint.ts` builds branch footprints from these reads, and `step/release.ts` releases a
 * held occurrence on a write of a name its element reads when it begins (`beginReads`).
 */
import {
  copiedMappings,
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
 * `decision.inputExpression`), so `workReads` counts every name for them only to stay an over-approximation.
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
 * What a held occurrence of `element` reads when its InputSet is evaluated again at its release (`step/release.ts`):
 * what it reads when it begins (`beginReads`) and a Call's copied inputs, whose Data Input Association sources it maps
 * into the called instance as it begins (`feature/work/call.ts#invoke`). A write of a name outside it cannot make a held
 * occurrence's InputSet available.
 */
export function releaseReads(program: Program, element: Element): NameSet {
  const activity = elementActivity(element);
  const call = activity === null ? null : workCall(activity[1].work);
  return union(beginReads(program, element), call === null ? noNames : mappingReads(copiedMappings(call.inputs)));
}
