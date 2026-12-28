/**
 * Admission of Business Rule Tasks and the DMN decision tables they name, transcribed from
 * `Kernel/Admission/Work/Decision.lean`: the admitted subset of
 * [decision semantics](../../../../../docs/kernel/semantics/DECISION-SEMANTICS-SPEC.md) items 1 to 4. A Business Rule
 * Task names a carried decision literally with the binding latest or deployment, no tenant and a result variable other
 * than CIB's transient `decisionResult`; DMN 1.3 resources in FEEL are admitted whole, as CIB deploys and validates
 * every resource in its deployment; each decision is one table with a selected hit policy, typed bare-name inputs,
 * outputs that are named where there are several or a map shows the name, and entries in the FEEL unary-test subset
 * whose kinds agree with their `typeRef`s. A refusal carries a stable code.
 */
import {
  BusinessRuleTask, CallBindingTag, DecisionResultMapping, MappingDialect, ValueSourceTag, assertNever, firstOf, programCaller, programDecisionFor, utf8ByteSize,
  isAscii, keptDouble, parseJavaLong, withinJavaInt, type Bounds, type Envelope, type Header, type Program, type RuleWork,
} from "../../il/types.js";
import {
  DecisionLogicTag,
  FeelLiteralTag,
  HitPolicy,
  InputEntryTag,
  InputExpressionTag,
  OutputEntryTag,
  TypeRefTag,
  UnaryTestTag,
  significantDigits,
  type Decision,
  type DecisionInput,
  type DecisionLogic,
  type DecisionOutput,
  type DecisionResource,
  type DecisionRule,
  type DecisionTable,
  type FeelLiteral,
  type InputEntry,
  type OutputEntry,
  type TypeRef,
  type UnaryTest,
} from "../../il/types/decision.js";
import { decimalBound, digitCount, doubleNumeral, nearestDouble } from "../../il/double.js";
import { localDateTime, portableInteger, zonedDateTime } from "../../il/values.js";

/**
 * The DMN 1.3 model namespace (`DmnModelConstants.java:22-37`) and its FEEL namespace, the `expressionLanguage` CIB
 * reads as FEEL (`DmnExpressionTransformHelper.java:58-78`).
 */
const dmn13 = "https://www.omg.org/spec/DMN/20191111/MODEL/";
const feel13 = "https://www.omg.org/spec/DMN/20191111/FEEL/";

/** Item 4: a number in the portable domain, exact both as a Decimal128 and as a binary64. */
function portableNumber(coefficient: bigint, scale: number): boolean {
  return significantDigits(coefficient) <= 15 && scale <= 9;
}

function typeRef(ref: TypeRef): string | null {
  switch (ref.tag) {
    case TypeRefTag.String:
    case TypeRefTag.Integer:
    case TypeRefTag.Boolean:
    case TypeRefTag.Double:
    case TypeRefTag.Long:
    case TypeRefTag.Date:
      return null;
    case TypeRefTag.Foreign:
      return "decision.typeRef";
  }
  return assertNever(ref);
}

/**
 * A literal a test of an input with `ref` may name (item 3): numbers under `integer`, `long` and `double`, Strings under
 * `string`, `true` and `false` under `boolean`, a date without a zone under `date`, `null` under every one. A date with a zone
 * never meets an input in CIB, whose FEEL compares the two kinds to null (`ValComparator.scala`).
 */
function testLiteral(ref: TypeRef, literal: FeelLiteral): string | null {
  const kindOf = (...admitted: readonly TypeRefTag[]): string | null => {
    switch (ref.tag) {
      case TypeRefTag.Foreign:
        return "decision.typeRef";
      case TypeRefTag.String:
      case TypeRefTag.Integer:
      case TypeRefTag.Boolean:
      case TypeRefTag.Double:
      case TypeRefTag.Long:
      case TypeRefTag.Date:
        return admitted.includes(ref.tag) ? null : "decision.testKind";
    }
    return assertNever(ref);
  };
  switch (literal.tag) {
    case FeelLiteralTag.Null:
      return null;
    case FeelLiteralTag.Number:
      return kindOf(TypeRefTag.Integer, TypeRefTag.Long, TypeRefTag.Double) ??
        (portableNumber(literal.coefficient, literal.scale) ? null : "decision.number");
    case FeelLiteralTag.String:
      return kindOf(TypeRefTag.String);
    case FeelLiteralTag.DateTime:
      return kindOf(TypeRefTag.Date) ?? (localDateTime(literal.text) === null ? "decision.date" : null);
    case FeelLiteralTag.Bool:
      return kindOf(TypeRefTag.Boolean);
  }
  return assertNever(literal);
}

/** A bound of a comparison or an interval, a number or a date in the grammar, each under its own type only. */
function bound(ref: TypeRef, literal: FeelLiteral): string | null {
  switch (literal.tag) {
    case FeelLiteralTag.Number:
    case FeelLiteralTag.DateTime:
      return testLiteral(ref, literal);
    case FeelLiteralTag.Null:
    case FeelLiteralTag.String:
    case FeelLiteralTag.Bool:
      return "decision.testKind";
  }
  return assertNever(literal);
}

function unaryTest(ref: TypeRef, test: UnaryTest): string | null {
  switch (test.tag) {
    case UnaryTestTag.Literal:
      return testLiteral(ref, test.value);
    case UnaryTestTag.Compare:
      return bound(ref, test.bound);
    case UnaryTestTag.Interval:
      return bound(ref, test.value.low) ?? bound(ref, test.value.high);
  }
  return assertNever(test);
}

function inputEntry(ref: TypeRef, entry: InputEntry): string | null {
  switch (entry.tag) {
    case InputEntryTag.Any:
      return null;
    case InputEntryTag.Tests:
      return firstOf([entry.value.first, ...entry.value.rest], (test) => unaryTest(ref, test));
    case InputEntryTag.Foreign:
      return "decision.feel";
  }
  return assertNever(entry);
}

/**
 * A number output (item 3): an `int` under `integer` or `string`, a whole number a value may hold under `long`, any in the
 * portable domain under `double`, none under `date`.
 */
function numberOutput(ref: TypeRef | null, coefficient: bigint, scale: number): string | null {
  if (ref === null) return "decision.number";
  switch (ref.tag) {
    case TypeRefTag.Integer:
    case TypeRefTag.String:
      return scale === 0 && withinJavaInt(coefficient) ? null : "decision.number";
    case TypeRefTag.Long:
      return scale === 0 && portableInteger(coefficient) ? null : "decision.number";
    case TypeRefTag.Double:
      return portableNumber(coefficient, scale) ? null : "decision.number";
    case TypeRefTag.Boolean:
      return "decision.number";
    case TypeRefTag.Date:
      return "decision.date";
    case TypeRefTag.Foreign:
      return "decision.typeRef";
  }
  return assertNever(ref);
}

/**
 * An output entry is a non-blank literal; a number only under a number type or `string`, since CIB holds an untyped number
 * as a `Long` or `Double` and `boolean` refuses every number (item 3).
 */
function outputEntry(bounds: Bounds, ref: TypeRef | null, entry: OutputEntry): string | null {
  switch (entry.tag) {
    case OutputEntryTag.Blank:
      return "decision.blankOutput";
    case OutputEntryTag.Foreign:
      return "decision.feel";
    case OutputEntryTag.Literal:
      return literalOutput(bounds, ref, entry.value);
  }
  return assertNever(entry);
}

/**
 * A date output names its zone, as a literal due date does (CIB-LIM-0092), so that it is the same instant on every server;
 * only a `date` column gives a Date, and nothing but one and `null` fits it.
 */
function dateOutput(ref: TypeRef | null, text: string): string | null {
  return ref?.tag === TypeRefTag.Date && zonedDateTime(text) !== null ? null : "decision.date";
}

function literalOutput(bounds: Bounds, ref: TypeRef | null, literal: FeelLiteral): string | null {
  switch (literal.tag) {
    case FeelLiteralTag.Number:
      return numberOutput(ref, literal.coefficient, literal.scale);
    case FeelLiteralTag.String:
      return textOutput(bounds, ref, literal.value);
    case FeelLiteralTag.DateTime:
      return dateOutput(ref, literal.text);
    case FeelLiteralTag.Bool:
      return ref?.tag === TypeRefTag.Date ? "decision.date" : null;
    case FeelLiteralTag.Null:
      return null;
  }
  return assertNever(literal);
}

/**
 * A literal written as text is at most `textBytes` long, so the written String lies in the value domain (CIB-LIM-0140); one
 * read as a number names a number a value may hold, and as a Double has at most `decimalBound` digits (CIB-LIM-0209). Java
 * reads Unicode digits under `integer` and `long` and folds letters beyond ASCII under `boolean`, which the kernel does not
 * decide, so such a text is refused. So is every text under `date`, whose zone CIB does not read
 * (`DateDataTypeTransformer.java`). Any other text the type does not read fails when its rule matches, as in CIB.
 */
function textOutput(bounds: Bounds, ref: TypeRef | null, text: string): string | null {
  if (ref === null) return utf8ByteSize(text) > bounds.textBytes ? "decision.textTooLong" : null;
  switch (ref.tag) {
    case TypeRefTag.String:
      return utf8ByteSize(text) > bounds.textBytes ? "decision.textTooLong" : null;
    case TypeRefTag.Integer:
      return isAscii(text) ? null : "decision.number";
    case TypeRefTag.Boolean:
      return isAscii(text) ? null : "decision.outputText";
    case TypeRefTag.Long: {
      if (!isAscii(text)) return "decision.number";
      const parsed = parseJavaLong(text);
      return parsed === null || portableInteger(parsed) ? null : "decision.number";
    }
    case TypeRefTag.Double: {
      const numeral = doubleNumeral(text);
      if (numeral === null) return null;
      if (digitCount(numeral) > decimalBound) return "decision.textTooLong";
      return keptDouble(nearestDouble(numeral)) === null ? "decision.number" : null;
    }
    case TypeRefTag.Date:
      return "decision.date";
    case TypeRefTag.Foreign:
      return null;
  }
  return assertNever(ref);
}

function input(entry: DecisionInput): string | null {
  switch (entry.expression.tag) {
    case InputExpressionTag.Foreign:
      return "decision.inputExpression";
    case InputExpressionTag.Variable:
      return entry.typeRef === null ? "decision.inputType" : typeRef(entry.typeRef);
  }
  return assertNever(entry.expression);
}

/**
 * Two or more outputs each need a unique name (`DefaultDmnTransform.java:300-315`); a single one may have none, and the
 * task that maps it says whether that will do (`resultKeys`).
 */
function declaredOutputs(declared: readonly DecisionOutput[]): string | null {
  const names = declared.flatMap((output) => (output.name === null ? [] : [output.name]));
  if (declared.length > 1 && (names.length !== declared.length || new Set(names).size !== names.length)) return "decision.outputName";
  return firstOf(declared, (output) => (output.typeRef === null ? null : typeRef(output.typeRef)));
}

/**
 * CIB refuses a rule whose entries do not match the table's inputs and outputs one to one at deployment
 * (`DefaultDmnTransform`), as the DMN 1.3 XSD's cardinalities do within the declared types.
 */
function rule(bounds: Bounds, table: DecisionTable, entry: DecisionRule): string | null {
  if (entry.inputs.length !== table.inputs.length || entry.outputs.length !== table.outputs.length) return "decision.schema";
  return firstOf(table.inputs.map((declared, index) => [declared, entry.inputs[index]!] as const),
    ([declared, test]) => (declared.typeRef === null ? null : inputEntry(declared.typeRef, test))) ??
    firstOf(table.outputs.map((declared, index) => [declared, entry.outputs[index]!] as const),
      ([declared, value]) => outputEntry(bounds, declared.typeRef, value));
}

/** PRIORITY and OUTPUT ORDER have no CIB handler and an aggregator is not selected (`DefaultHitPolicyHandlerRegistry.java:34-42`). */
function hitPolicy(table: DecisionTable): string | null {
  if (table.aggregation !== null) return "decision.hitPolicy";
  switch (table.hitPolicy) {
    case HitPolicy.Unique:
    case HitPolicy.First:
    case HitPolicy.Any:
    case HitPolicy.RuleOrder:
    case HitPolicy.Collect:
      return null;
    case HitPolicy.Priority:
    case HitPolicy.OutputOrder:
      return "decision.hitPolicy";
  }
  return assertNever(table.hitPolicy);
}

function decision(bounds: Bounds, entry: Decision): string | null {
  if (entry.requires.length > 0) return "decision.requirements";
  switch (entry.logic.tag) {
    case DecisionLogicTag.Foreign:
      return "decision.logic";
    case DecisionLogicTag.LiteralExpression:
      return "decision.literalExpression";
    case DecisionLogicTag.Table: {
      const table = entry.logic.value;
      return hitPolicy(table) ?? firstOf(table.inputs, input) ?? declaredOutputs(table.outputs) ?? firstOf(table.rules, (each) => rule(bounds, table, each));
    }
  }
  return assertNever(entry.logic);
}

/**
 * Lean's `resource`. A resource's tenant is refused as a process definition's is (`definitionBinding`): the population
 * has one tenant, and a Business Rule Task selects within its caller's (`CallerRef`, CIB-LIM-0033, R-N2).
 */
export function resource(bounds: Bounds, entry: DecisionResource): string | null {
  if (entry.tenant !== null) return "process.definition.binding";
  if (entry.namespace !== dmn13) return "decision.namespace";
  if (entry.expressionLanguage !== null && entry.expressionLanguage !== feel13) return "decision.expressionLanguage";
  return firstOf(entry.decisions, (each) => decision(bounds, each));
}

/** Every resource the program carries, whole, and decision ids unique across them. */
export function resources(program: Program): string | null {
  const ids = program.decisionResources.flatMap((entry) => entry.decisions).map((entry) => entry.id);
  return firstOf(program.decisionResources, (each) => resource(program.options.bounds, each)) ?? (new Set(ids).size !== ids.length ? "decision.duplicateId" : null);
}

/**
 * `singleResult` and `resultList` give maps from the outputs' names, and CIB gives a nameless output the key `null`
 * (`DmnDecisionRuleResultImpl.getEntryMap`), which no Map value has. Without a result variable CIB applies no mapper
 * (`DecisionEvaluationUtil.java:84-87`).
 */
function resultKeys(work: RuleWork, entry: Decision): string | null {
  return makesMaps(work.resultMapping) && hasNamelessOutput(entry.logic) && work.resultVariable !== null ? "work.rule.outputName" : null;
}

function makesMaps(mapping: DecisionResultMapping): boolean {
  switch (mapping) {
    case DecisionResultMapping.SingleResult:
    case DecisionResultMapping.ResultList:
      return true;
    case DecisionResultMapping.SingleEntry:
    case DecisionResultMapping.CollectEntries:
      return false;
  }
  return assertNever(mapping);
}

function hasNamelessOutput(logic: DecisionLogic): boolean {
  switch (logic.tag) {
    case DecisionLogicTag.Table:
      return logic.value.outputs.length === 1 && logic.value.outputs.some((output) => output.name === null);
    case DecisionLogicTag.LiteralExpression:
    case DecisionLogicTag.Foreign:
      return false;
  }
  return assertNever(logic);
}

/**
 * Item 1: a profile that selects decision tables (CIB-EXT-0032), since BPMN 2.0.2 §10.3.3 leaves a Business Rule Task's
 * rule engine open; inputs and outputs only as `camunda:inputOutput` parameters, since CIB runs no Data Association
 * on a decision task and the decision semantics give a DataOutput no source; a literal `decisionRef` the program
 * carries, the binding latest or deployment, which both mean the one decision of that key deployed with the process
 * (CIB-LIM-0015), no tenant, and a result variable CIB does not write onto the task's transient `decisionResult` local
 * (`DecisionEvaluationUtil.java:79-87`).
 */
export function task(program: Program, header: Header, work: RuleWork, envelope: Envelope): string | null {
  if (program.options.businessRuleTask === BusinessRuleTask.Refused) return "work.rule";
  if ([...envelope.inputs, ...envelope.outputs].some((mapping) => mapping.dialect === MappingDialect.DataAssociation)) {
    return "work.rule.dataAssociation";
  }
  switch (work.decision.tag) {
    case ValueSourceTag.Expression:
      return "work.rule.decisionExpression";
    case ValueSourceTag.Literal: {
      const refused = binding(work) ?? (work.tenant !== null ? "work.rule.tenant"
        : work.resultVariable === "decisionResult" ? "work.rule.resultVariable" : null);
      if (refused !== null) return refused;
      const selected = programDecisionFor(program, programCaller(program, header), work);
      return selected === null ? "work.rule.decisionMissing" : resultKeys(work, selected);
    }
  }
  return assertNever(work.decision);
}

function binding(work: RuleWork): string | null {
  switch (work.binding.tag) {
    case CallBindingTag.Latest:
    case CallBindingTag.Deployment:
      return null;
    case CallBindingTag.Version:
    case CallBindingTag.VersionTag:
      return "work.rule.binding";
  }
  return assertNever(work.binding);
}
