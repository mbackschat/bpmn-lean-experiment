/**
 * Data: expression evaluation and variable writes, transcribed from `Kernel/Feature/Data.lean`.
 *
 * The kernel evaluates the Simple Boolean subset, plain variable references and, under `Evaluator.juel`, the Core JUEL
 * level (`data/juel.ts`); admission refuses every other expression. Variables are looked up innermost scope first. This feature is the only writer of variables (guard 17):
 * writes reach it through the completion pipeline and `Signal.write`.
 */
import {
  ExpressionTag,
  ParameterNodeTag,
  ScriptSourceTag,
  SimpleBooleanTag,
  UndeclaredWrite,
  ValueTag,
  assertNever,
  compareStrings,
  mergeSort,
  programDeclares,
  programItemScope,
  type Expression,
  type ParameterEntry,
  type ParameterNode,
  type ScriptSource,
  type SimpleBoolean,
  type Value,
  unreadExpressionRefusal,
} from "../il/types.js";
import { evaluateJuel } from "./data/juel.js";
import {
  compareScopeOccurrenceId,
  orderedGet,
  HostAnswerTag,
  HostRequestTag,
  SemanticCause,
  WriteRule,
  type WriteSource,
  type Writer,
  answerTo,
  scriptAnswers,
  committed,
  instanceRoot,
  semanticFailure,
  type Binding,
  type EvalContext,
  type Outcome,
  type Result,
  type ScriptRequest,
  type ScopeOccurrenceId,
  type State,
  recordWrite,
  failed,
  FailureTag,
  stands,
  type VariableOp,
  VariableOpTag,
} from "../state.js";
import { admitValues, EvaluationTag, inValueDomain, type Ctx, type Evaluation } from "../hooks.js";
import { bindsOwn, declaring, holdTransient, holdsTransient, owner, removeVariable, setVariableAs } from "../state/variables.js";

export function lookup(variables: readonly Binding[], name: string): Value | null {
  return variables.find(([key]) => key === name)?.[1] ?? null;
}

/** Decision table: presence includes an explicit null; `stringEquals` is false for absence and null. */
export function simpleBoolean(variables: readonly Binding[], body: SimpleBoolean): boolean {
  switch (body.tag) {
    case SimpleBooleanTag.Literal:
      return body.value;
    case SimpleBooleanTag.IsPresent:
      return lookup(variables, body.name) !== null;
    case SimpleBooleanTag.IsNull: {
      const actual = lookup(variables, body.name);
      if (actual === null) return false;
      switch (actual.tag) {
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
      return assertNever(actual);
    }
    case SimpleBooleanTag.StringEquals: {
      const actual = lookup(variables, body.name);
      if (actual === null) return false;
      switch (actual.tag) {
        case ValueTag.String:
          return actual.value === body.value;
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
      return assertNever(actual);
    }
  }
  return assertNever(body);
}

/**
 * The bindings a script sees: each name of the site's context once, its nearest owner's, in name order, so a request's
 * key never depends on how the scope chain listed them.
 */
export function scriptBindings(variables: readonly Binding[]): readonly Binding[] {
  const kept: Binding[] = [];
  for (const binding of variables) if (!kept.some(([name]) => name === binding[0])) kept.push(binding);
  return mergeSort(kept, (left, right) => compareStrings(left[0], right[0]) <= 0);
}

/**
 * A script's value from its host's answer, or the request for it when the input carries none (Lean's `scriptValue`). A
 * thrown script fails `script-thrown`, which every site rolls back, as CIB's `ScriptEvaluationException` rolls the
 * reaching command back; an answer's `unsupported` ends the input `unsupported`. A run that needs an answer beyond
 * `Bounds.scriptAnswers` ends `unsupported` instead of requesting it, so the host's reruns stay bounded.
 */
function scriptValue(context: EvalContext, format: string, source: string): Evaluation {
  const request: ScriptRequest = { format, source, bindings: scriptBindings(context.variables) };
  const answers = context.answers ?? [];
  const answer = answerTo(answers, request);
  if (answer === null) {
    return scriptAnswers(answers).length < context.bounds.scriptAnswers
      ? { tag: EvaluationTag.Request, request: { tag: HostRequestTag.Script, payload: request } }
      // dynamic-only(capacity): how many scripts a closure evaluates is the run's data; admission refuses every script site
      : { tag: EvaluationTag.Unsupported, code: "script-answer-bound" };
  }
  switch (answer.tag) {
    case HostAnswerTag.Value:
      return { tag: EvaluationTag.Value, result: answer.result };
    case HostAnswerTag.Thrown:
      return { tag: EvaluationTag.Failure, code: "script-thrown" };
    case HostAnswerTag.Unsupported:
      return { tag: EvaluationTag.Unsupported, code: answer.code };
  }
  return assertNever(answer);
}

export function evaluate(context: EvalContext, expression: Expression): Evaluation {
  switch (expression.tag) {
    case ExpressionTag.Literal:
      return { tag: EvaluationTag.Value, result: expression.value };
    case ExpressionTag.SimpleBoolean:
      return { tag: EvaluationTag.Value, result: { tag: ValueTag.Bool, value: simpleBoolean(context.variables, expression.body) } };
    case ExpressionTag.Variable: {
      const value = lookup(context.variables, expression.name);
      return value === null ? { tag: EvaluationTag.Failure, code: "unknown-variable" } : { tag: EvaluationTag.Value, result: value };
    }
    case ExpressionTag.Juel:
      return evaluateJuel(context, expression.nodes);
    case ExpressionTag.Foreign:
      // Admission refuses it (`expression.outsideSimpleBoolean`, `mapping.expression`, `flow.condition.foreign`), so it
      // is `unsupported` like every refused shape (guard 20).
      return { tag: EvaluationTag.Unsupported, code: "expression.outsideSimpleBoolean" };
    case ExpressionTag.Unread:
      // dynamic-only(via unreadExpressionRefusal): an unread form's code is the refusal admission gives it, raised again at run time
      return { tag: EvaluationTag.Unsupported, code: unreadExpressionRefusal(expression.form) };
    case ExpressionTag.Script:
      return scriptExpression(context, expression.format, expression.source);
  }
  return assertNever(expression);
}

/**
 * A script expression's value (Lean's `evaluate` at `script`): no profile reads a resource, which admission refuses
 * alike.
 */
function scriptExpression(context: EvalContext, format: string, source: ScriptSource): Evaluation {
  switch (source.tag) {
    case ScriptSourceTag.Inline:
      return scriptValue(context, format, source.text);
    case ScriptSourceTag.Resource:
      return { tag: EvaluationTag.Unsupported, code: "expression.resource" };
  }
  return assertNever(source);
}

/**
 * A member of a built List or Map: a String List is the `ArrayList` of Strings CIB nests, a `list`, as the value domain
 * has no String List below the root (DATA-SEMANTICS-SPEC "Values").
 */
function memberValue(value: Value): Value {
  switch (value.tag) {
    case ValueTag.StringList:
      return { tag: ValueTag.List, items: value.items.map((item) => ({ tag: ValueTag.String, value: item })) };
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Double:
    case ValueTag.Date:
    case ValueTag.String:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return value;
  }
  return assertNever(value);
}

/**
 * A map's entries as CIB's parse keeps them in its `TreeMap` (`BpmnParseUtil.java:182-190`): one per key text, the last
 * in document order, since `put` replaces an equal key's value, ordered by Java's `String.compareTo` of the key texts
 * (`ElValueProvider.java:51-54`), UTF-16 code-unit order, which JavaScript's `<` on strings is.
 */
export function evaluationOrder(entries: readonly ParameterEntry[]): readonly ParameterEntry[] {
  const kept = entries.filter((entry, index) => !entries.slice(index + 1).some((later) => later.key === entry.key));
  return mergeSort(kept, (left, right) => !(right.key < left.key));
}

/** `TreeMap.put` on String keys: an equal key's value is replaced in place, another key is added. */
function putEntry(entries: readonly (readonly [string, Value])[], key: string, value: Value): readonly (readonly [string, Value])[] {
  return entries.some(([name]) => name === key)
    ? entries.map((entry) => (entry[0] === key ? [key, value] as const : entry))
    : [...entries, [key, value] as const];
}

type Built = { readonly ok: true; readonly value: Value } | { readonly ok: false; readonly stop: Evaluation };

const malformedTable: Built = { ok: false, stop: { tag: EvaluationTag.Unsupported, code: "mapping.structuredParameter.malformed" } };

/** An evaluation as a construction step: a failure, `unsupported` or a request ends the construction with it. */
function fromEvaluation(evaluation: Evaluation): Built {
  switch (evaluation.tag) {
    case EvaluationTag.Value:
      return { ok: true, value: evaluation.result };
    case EvaluationTag.Failure:
    case EvaluationTag.Unsupported:
    case EvaluationTag.Request:
      return { ok: false, stop: evaluation };
  }
  return assertNever(evaluation);
}

/** A built Map's key: a String; admission admits a literal String key alone (`mapping.structuredParameter.keyExpression`). */
function mapKey(key: Value): string | null {
  switch (key.tag) {
    case ValueTag.String:
      return key.value;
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
      return null;
  }
  return assertNever(key);
}

/**
 * Node `position` of a structured value's table, built as CIB's providers build it: a leaf by the evaluator, a List's
 * items in document order (`ListValueProvider.java:36-42`), a Map's entries in `evaluationOrder`, each key before its
 * value (`MapValueProvider.java:37-43`), so an earlier duplicate's value is never evaluated. The first failure ends the
 * construction. Every child is an earlier node, so the recursion ends.
 */
function parameterNode(evaluate: Ctx["evaluate"], context: EvalContext, nodes: readonly ParameterNode[], position: number): Built {
  const node = nodes[position];
  if (node === undefined) return malformedTable;
  const child = (index: number): Built => (index < position ? parameterNode(evaluate, context, nodes, index) : malformedTable);
  switch (node.tag) {
    case ParameterNodeTag.Value:
      return fromEvaluation(evaluate(context, node.body));
    case ParameterNodeTag.List: {
      const items: Value[] = [];
      for (const index of node.items) {
        const item = child(index);
        if (!item.ok) return item;
        items.push(memberValue(item.value));
      }
      return { ok: true, value: { tag: ValueTag.List, items } };
    }
    case ParameterNodeTag.Map: {
      let built: readonly (readonly [string, Value])[] = [];
      for (const entry of evaluationOrder(node.entries)) {
        const key = fromEvaluation(evaluate(context, entry.keyValue));
        if (!key.ok) return key;
        const value = child(entry.value);
        if (!value.ok) return value;
        const name = mapKey(key.value);
        // admission admits a literal String key alone (`mapping.structuredParameter.keyExpression`).
        if (name === null) return { ok: false, stop: { tag: EvaluationTag.Unsupported, code: "mapping.structuredParameter.keyExpression" } };
        built = putEntry(built, name, memberValue(value.value));
      }
      return { ok: true, value: { tag: ValueTag.Map, entries: mergeSort(built, (left, right) => compareStrings(left[0], right[0]) <= 0) } };
    }
    case ParameterNodeTag.Script:
      return node.payload.source === null
        ? { ok: false, stop: { tag: EvaluationTag.Unsupported, code: "mapping.parameter.script" } }
        : fromEvaluation(scriptValue(context, node.payload.format, node.payload.source));
    case ParameterNodeTag.Several:
      return { ok: false, stop: { tag: EvaluationTag.Unsupported, code: "mapping.structuredParameter.severalValues" } };
  }
  return assertNever(node);
}

/**
 * `Hooks.construct`: the value a structured mapping source builds (CIB-EXT-0063), its root the table's last node,
 * which must lie in the value domain under the program's bounds as every variable value does.
 */
export function construct(evaluate: Ctx["evaluate"], context: EvalContext, nodes: readonly ParameterNode[]): Evaluation {
  if (nodes.length === 0) return { tag: EvaluationTag.Unsupported, code: "mapping.structuredParameter.malformed" };
  const built = parameterNode(evaluate, context, nodes, nodes.length - 1);
  if (!built.ok) return built.stop;
  return inValueDomain(context.bounds, built.value)
    ? { tag: EvaluationTag.Value, result: built.value }
    // dynamic-only(capacity CIB-LIM-0084): a leaf embedding a context List or Map can carry the built value past the bounds (CIB-LIM-0084).
    : { tag: EvaluationTag.Unsupported, code: "mapping.valueOutsideDomain" };
}

/**
 * The scope occurrence a write or removal of `name` from `scope` outward finds the name in, `null` where none does. An item
 * a Scope declares is found by element identity, in the nearest occurrence of that Scope (`declaring`), set or unset, never
 * as another frame's binding of the identifier (BPMN 2.0.2 §10.4.1). Where no occurrence of that Scope encloses `scope`, the
 * name reaches nothing there, and acting on another variable of it would lose the value without a word, since no frame
 * shows such a binding (`shows`); it is `unsupported`.
 */
function nameHolder(ctx: Ctx, state: State, scope: ScopeOccurrenceId, name: string): Result<ScopeOccurrenceId | null> {
  const element = programItemScope(ctx.program, name);
  if (element === null) return committed(owner(state, scope, name));
  const found = declaring(state, scope, element);
  // dynamic-only(mechanism CIB-LIM-0213): which names a caller, a script or a copy of all variables writes is the run's
  return found === null ? failed(FailureTag.Unsupported, "item-outside-its-scope") : committed(found);
}

/**
 * The scope occurrence one write seen from `scope` lands in. Outward, a name found (`nameHolder`) goes where it is, an item a
 * Scope declares so to its declaring occurrence; a name no scope binds goes to the instance root when the instance's process declares it, since a
 * target is a declared item (BPMN 2.0.2 §10.4.1); any other name is the profile's choice: refused, or created at the instance
 * root as CIB does (`UndeclaredWrite`, `AbstractVariableScope.setVariable`).
 */
function landing(ctx: Ctx, rule: WriteRule, scope: ScopeOccurrenceId, state: State, name: string): Result<ScopeOccurrenceId> {
  switch (rule) {
    case WriteRule.Own:
      return committed(scope);
    case WriteRule.Outward: {
      const found = nameHolder(ctx, state, scope, name);
      if (!found.ok) return found;
      if (found.value !== null) return committed(found.value);
      const root = instanceRoot(state, scope);
      const definition = orderedGet(state.slots.instances, root, compareScopeOccurrenceId)?.definition ?? null;
      if (programDeclares(ctx.program, definition, name)) return committed(root);
      switch (ctx.program.options.undeclaredWrite) {
        case UndeclaredWrite.Refused:
          return semanticFailure(SemanticCause.Model, "undeclared-write");
        case UndeclaredWrite.AtInstanceRoot:
          return committed(root);
      }
      return assertNever(ctx.program.options.undeclaredWrite);
    }
  }
  return assertNever(rule);
}

/**
 * One write, in the scope occurrence it lands in (`landing`). The journal names that scope and the writer (`recordWrite`),
 * but holds no write of a variable the writer sets for its transaction alone (`Writer.transients`), for which CIB writes no
 * history (`VariableInstanceHistoryListener.java:38,50,62`). A variable keeps its transience for the whole transaction,
 * removed or not: a write that changes it fails, as CIB's does (`AbstractVariableScope.java:370-372,383-385`), except that a
 * durable variable removed earlier in the transaction is no longer known here. A value outside the value domain under the
 * program's bounds is never written: every value a write carries lies there because its source checked it, an input at
 * ingress and an evaluation, a built value or a decision's result where it is made, except a value the kernel gathers or
 * takes from a host's text, a Multi-Instance output collection or a caught Error's code and message, which this check
 * bounds as it bounds any later source.
 */
function write(ctx: Ctx, writer: Writer, scope: ScopeOccurrenceId, state: State, [name, value]: Binding): Outcome {
  // dynamic-only(capacity CIB-LIM-0198): how many instances an output collection gathers, and what a host's Error says, is the run's data.
  if (!inValueDomain(ctx.program.options.bounds, value)) return failed(FailureTag.Unsupported, "write.valueOutsideDomain");
  const lands = landing(ctx, writer.rule, scope, state, name);
  if (!lands.ok) return lands;
  const target = lands.value;
  const transient = (writer.transients ?? []).includes(name);
  const held = holdsTransient(state, target, name);
  if (transient !== held && (held || bindsOwn(state, target, name))) {
    return semanticFailure(SemanticCause.Model, "variable-transience-changed");
  }
  const noted = transient ? holdTransient(state, target, name) : recordWrite(state, target, name, value, writer.source);
  return committed(setVariableAs(noted, writer.offered ?? true, target, name, value));
}

/** `Hooks.writeOutputs`: apply writes from a scope occurrence, under the writing feature's rule. */
export function writeOutputs(ctx: Ctx, scope: ScopeOccurrenceId, writes: readonly Binding[], writer: Writer, state: State): Outcome {
  let current = state;
  for (const binding of writes) {
    const next = write(ctx, writer, scope, current, binding);
    if (!next.ok) return next;
    current = next.value;
  }
  return committed(current);
}

/**
 * `Hooks.removeVariables`: delete each name where it is found (`nameHolder`), a Scope's item from its declaring occurrence and
 * any other from the innermost scope that declares it; an undeclared name is nothing to delete, and a transient one's removal is no
 * journal fact, as its write is none (`write`).
 */
export function removeVariables(ctx: Ctx, scope: ScopeOccurrenceId, names: readonly string[], source: WriteSource, state: State): Outcome {
  let current = state;
  for (const name of names) {
    const found = nameHolder(ctx, current, scope, name);
    if (!found.ok) return found;
    current = removeAt(source, current, name, found.value);
  }
  return committed(current);
}

/** Lean's `removeAt`: `name` deleted from `target`, `null` deleting nothing; a transient one's removal is no journal fact. */
function removeAt(source: WriteSource, state: State, name: string, target: ScopeOccurrenceId | null): State {
  if (target === null) return state;
  const noted = holdsTransient(state, target, name) ? state : recordWrite(state, target, name, null, source);
  return removeVariable(noted, target, name);
}

/**
 * Lean's `applyOp`: one variable operation of `applyOps`, on the frames `held` carries and the state the earlier ones
 * left. `set` and `remove` act outward from `start`, each first offered to `held`, which takes it when a frame it
 * carries holds the name and returns `null` otherwise; `setLocal` and `removeLocal` act on the site's own scope
 * occurrence, which `own` computes when one asks: `null` where it no longer stands, so the operation is lost, or a
 * refusal.
 */
function applyOp<A>(
  held: (carried: A, name: string, value: Value | null) => A | null, ctx: Ctx, start: ScopeOccurrenceId,
  own: () => Result<ScopeOccurrenceId | null>, source: WriteSource, carried: A, state: State, op: VariableOp,
): Result<readonly [A, State]> {
  switch (op.tag) {
    case VariableOpTag.Set: {
      const admitted = admitValues(ctx.program.options.bounds, [op.value]);
      if (!admitted.ok) return admitted;
      const kept = held(carried, op.name, op.value);
      if (kept !== null) return committed([kept, state] as const);
      const wrote = write(ctx, { rule: WriteRule.Outward, source }, start, state, [op.name, op.value]);
      return wrote.ok ? committed([carried, wrote.value] as const) : wrote;
    }
    case VariableOpTag.SetLocal: {
      const admitted = admitValues(ctx.program.options.bounds, [op.value]);
      if (!admitted.ok) return admitted;
      const target = own();
      if (!target.ok) return target;
      if (target.value === null) return committed([carried, state] as const);
      // A scope occurrence that no longer stands kept nothing of its variables (R-49), as `own` answering `null` says.
      if (!stands(state, target.value)) return committed([carried, state] as const);
      const wrote = write(ctx, { rule: WriteRule.Own, source }, target.value, state, [op.name, op.value]);
      return wrote.ok ? committed([carried, wrote.value] as const) : wrote;
    }
    case VariableOpTag.Remove: {
      const kept = held(carried, op.name, null);
      if (kept !== null) return committed([kept, state] as const);
      const found = nameHolder(ctx, state, start, op.name);
      if (!found.ok) return found;
      return committed([carried, removeAt(source, state, op.name, found.value)] as const);
    }
    case VariableOpTag.RemoveLocal: {
      const target = own();
      if (!target.ok) return target;
      if (target.value === null) return committed([carried, state] as const);
      return committed([
        carried, removeAt(source, state, op.name, bindsOwn(state, target.value, op.name) ? target.value : null),
      ] as const);
    }
    // dynamic-only(extension CIB-LIM-0195): which execution an activity id names is the run's tree, which the kernel does
    // not resolve
    case VariableOpTag.SetIn: return failed(FailureTag.Unsupported, "script-write-target-activity");
  }
  return assertNever(op);
}

/**
 * Lean's `applyOps`: the variable operations a host-run script or listener made (R-48, R-67), applied at once and in
 * order, as CIB's `execution` applies each call when it is made (`AbstractVariableScope.java:327-490`), so a later one
 * sees an earlier one's effect (`applyOp`). A list longer than `Bounds.scriptOperations` ends `unsupported` before any
 * applies.
 */
export function applyOps<A>(
  held: (carried: A, name: string, value: Value | null) => A | null, ctx: Ctx, start: ScopeOccurrenceId,
  own: () => Result<ScopeOccurrenceId | null>, source: WriteSource, operations: readonly VariableOp[], carried: A,
  state: State,
): Result<readonly [A, State]> {
  // dynamic-only(capacity): how many operations a script or a listener makes is the run's data
  if (operations.length > ctx.program.options.bounds.scriptOperations) return failed(FailureTag.Unsupported, "script-operation-bound");
  let current: readonly [A, State] = [carried, state];
  for (const op of operations) {
    const next = applyOp(held, ctx, start, own, source, current[0], current[1], op);
    if (!next.ok) return next;
    current = next.value;
  }
  return committed(current);
}

/** Lean's `applyOpsAt`: `applyOps` at a site that carries no removed frame, a Script Task's result (`work.ts`'s `effectResult`). */
export function applyOpsAt(
  ctx: Ctx, start: ScopeOccurrenceId, own: () => Result<ScopeOccurrenceId | null>, source: WriteSource,
  operations: readonly VariableOp[], state: State,
): Outcome {
  const applied = applyOps<null>(() => null, ctx, start, own, source, operations, null, state);
  return applied.ok ? committed(applied.value[1]) : applied;
}
