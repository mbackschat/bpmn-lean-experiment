/**
 * Decision: DMN decision tables, a sub-feature of Work, transcribed from `Kernel/Feature/Decision.lean`.
 *
 * `feature/work.ts` reaches it only through its own hooks record (`WorkHooks.runDecision`), which `registry.ts` fills, since
 * features never import each other (ARCHITECTURE-SPEC "Modules and build shape"). A Business Rule Task whose `camunda:decisionRef` names a decision the program carries evaluates that decision table
 * when its occurrence begins and completes in the same step
 * ([decision semantics](../../../../docs/kernel/semantics/DECISION-SEMANTICS-SPEC.md#5-evaluation)), in CIB's three
 * passes (`DecisionTableEvaluationHandler.java:101-161`): every input is read and converted, every rule is tested,
 * every matching rule's outputs are converted, and only then does the hit policy select. The mapped result is written
 * by the nearest-owner rule from the task's scope occurrence, before the task leaves, so its outgoing conditions read it
 * (`DecisionEvaluationUtil.java:79-87`). Every refusal of `admission/work/decision.ts` reaches a site here only as an
 * `unsupported` code of the same name.
 */
import {
  IntClass, untypedNull,
  DecisionResultMapping,
  ValueSourceTag,
  ValueTag,
  assertNever,
  compareStrings,
  isAscii,
  keptDouble,
  parseJavaInt,
  parseJavaLong,
  programDecisionFor,
  withinJavaInt,
  type Program,
  type RuleWork,
  type CallerRef,
  type Value,
  intValue,
} from "../il/types.js";
import {
  Comparison,
  DecisionLogicTag,
  FeelLiteralTag,
  HitPolicy,
  InputEntryTag,
  InputExpressionTag,
  OutputEntryTag,
  TypeRefTag,
  UnaryTestTag,
  significantDigits,
  type DecisionInput,
  type DecisionOutput,
  type DecisionRule,
  type DecisionTable,
  type FeelLiteral,
  type InputEntry,
  type OutputEntry,
  type TypeRef,
  type UnaryTest,
} from "../il/types/decision.js";
import {
  decimalBound, decimalOfDouble, digitCount, doubleNumeral, doubleOfDecimal, finiteDouble, inValueDomain, nearestDouble, portableInteger, writtenDecimal,
  columnDateTime, localDateTime, zonedDateTime,
} from "../hooks.js";
import { FailureTag, committed, failed, type Binding, type DecisionEvaluation, type Result } from "../state.js";

type Entries = readonly Binding[];

/**
 * Item 8: every decision failure takes the stimulus' evaluation-failure outcome, which `step.ts` derives from a
 * rollback (EXPRESSION-SEMANTICS-SPEC, failure outcomes per stimulus).
 */
const decisionFailed = <T>(): Result<T> => failed(FailureTag.RolledBack, "decision-failed");

/** A whole number as a Java `Long`, within the range a value may hold (CIB-LIM-0014). */
const longValue = (whole: bigint): Result<Value> =>
  portableInteger(whole)
    ? committed(intValue(Number(whole), IntClass.Long))
    // dynamic-only(extension CIB-EXT-0032): CIB goes on with a `Long` no value holds
    : failed(FailureTag.Unsupported, "decision-conversion-range");

/** A Java `Double`, which may be any but a negative zero (CIB-LIM-0014). */
function doubleValue(bits: bigint): Result<Value> {
  const kept = keptDouble(bits);
  // dynamic-only(extension CIB-EXT-0032): only a text names a negative zero, which CIB goes on with
  return kept === null ? failed(FailureTag.Unsupported, "decision-conversion-range") : committed({ tag: ValueTag.Double, bits: kept });
}

/**
 * CIB's `typeRef` transformers for the values the kernel holds (item 7, `DmnTypeDefinitionImpl.java:41-58`): null is
 * never converted; a value whose Java form the kernel does not decide is `unsupported`.
 */
function convert(ref: TypeRef, value: Value): Result<Value> {
  switch (value.tag) {
    case ValueTag.Null:
      return committed(value);
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.StringList:
      // dynamic-only(extension CIB-EXT-0032): a collection is the run's data
      return failed(FailureTag.Unsupported, "decision-input-kind");
    case ValueTag.Double:
      // FEEL reads the input expression before any conversion, and gives null for a NaN and an infinity (`DefaultValueMapper.scala:69`).
      return finiteDouble(value.bits) ? convertScalar(ref, value) : committed(untypedNull);
    case ValueTag.Date:
      // dynamic-only(extension CIB-EXT-0032): no retained CIB answer shows a Date under another type
      return ref.tag === TypeRefTag.Date ? committed(value) : failed(FailureTag.Unsupported, "decision-input-kind");
    case ValueTag.Opaque:
      // dynamic-only(mechanism CIB-LIM-0196): the kernel never holds an opaque value's content, which a transformer reads
      return failed(FailureTag.Unsupported, "value-opaque");
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.String:
      return convertScalar(ref, value);
  }
  return assertNever(value);
}

function convertScalar(ref: TypeRef, value: Value): Result<Value> {
  switch (ref.tag) {
    case TypeRefTag.Integer:
      return toInteger(value);
    case TypeRefTag.Boolean:
      return toBoolean(value);
    case TypeRefTag.String:
      return toTextValue(value);
    case TypeRefTag.Long:
      return convertToLong(value);
    case TypeRefTag.Double:
      return convertToDouble(value);
    case TypeRefTag.Date:
      return convertToDate(value);
    case TypeRefTag.Foreign:
      return underUnreadType(value);
  }
  return assertNever(ref);
}

/** A value under a type no level reads yet: a Double is refused by its kind, as Lean's arms do, any other by the type. */
function underUnreadType(value: Value): Result<Value> {
  switch (value.tag) {
    case ValueTag.Double:
      // dynamic-only(extension CIB-EXT-0032): a Double is the run's data
      return failed(FailureTag.Unsupported, "decision-input-kind");
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.String:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Date:
    case ValueTag.Opaque:
      return failed(FailureTag.Unsupported, "decision-type-ref");
  }
  return assertNever(value);
}

/** Every converted value is a `java.util.Date`; `convert` hands a Date itself on. */
function convertToDate(value: Value): Result<Value> {
  switch (value.tag) {
    case ValueTag.String: {
      const epochMs = columnDateTime(value.value);
      // dynamic-only(extension CIB-EXT-0032): `SimpleDateFormat` reads far more, and drops an offset and a fraction without a word
      return epochMs === null ? failed(FailureTag.Unsupported, "decision-conversion-text") : committed({ tag: ValueTag.Date, epochMs });
    }
    case ValueTag.Bool:
    case ValueTag.Int:
    case ValueTag.Decimal:
    case ValueTag.Double:
      return decisionFailed();
    case ValueTag.Date:
    case ValueTag.Null:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.StringList:
    case ValueTag.Opaque:
      return committed(value);
  }
  return assertNever(value);
}

/** Every converted value is a Java `Integer`: `IntegerDataTypeTransformer` gives `Variables.integerValue` (`:32-39`). */
function toInteger(value: Value): Result<Value> {
  switch (value.tag) {
    case ValueTag.Int:
      return withinJavaInt(value.value) ? committed(intValue(value.value, IntClass.Integer)) : decisionFailed();
    case ValueTag.Decimal: {
      // dynamic-only(extension CIB-EXT-0032): CIB reads a Number through `doubleValue`, exact only up to 15 significant digits
      if (significantDigits(value.coefficient) > 15) return failed(FailureTag.Unsupported, "decision-conversion-range");
      const unit = 10n ** BigInt(value.scale);
      if (value.coefficient % unit !== 0n) return decisionFailed();
      const whole = value.coefficient / unit;
      return withinJavaInt(whole) ? committed(intValue(Number(whole), IntClass.Integer)) : decisionFailed();
    }
    case ValueTag.String: {
      // dynamic-only(extension CIB-EXT-0032): `Integer.parseInt` reads Unicode decimal digits the kernel does not decide
      if (!isAscii(value.value)) return failed(FailureTag.Unsupported, "decision-conversion-text");
      // `Integer.parseInt` (`IntegerDataTypeTransformer.java:60`)
      const parsed = parseJavaInt(value.value);
      return parsed === null ? decisionFailed() : committed(intValue(Number(parsed), IntClass.Integer));
    }
    case ValueTag.Double: {
      const exact = decimalOfDouble(value.bits);
      if (exact === null) return committed(untypedNull);
      // At its least scale a fraction alone has one; `(int) doubleValue` equals no number beyond `int` (`:54-57`).
      const [coefficient, scale] = exact;
      return scale === 0n && withinJavaInt(coefficient) ? committed(intValue(Number(coefficient), IntClass.Integer)) : decisionFailed();
    }
    case ValueTag.Bool:
      return decisionFailed();
    case ValueTag.Date:
      // dynamic-only(extension CIB-EXT-0032): `convert` hands no Date here
      return failed(FailureTag.Unsupported, "decision-input-kind");
    case ValueTag.Null:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.StringList:
    case ValueTag.Opaque:
      return committed(value);
  }
  return assertNever(value);
}

/** Every converted value is a Java `Long`: `LongDataTypeTransformer` gives `Variables.longValue` (`:32-39`). */
function convertToLong(value: Value): Result<Value> {
  switch (value.tag) {
    case ValueTag.Int:
      return longValue(BigInt(value.value));
    case ValueTag.Decimal: {
      const unit = 10n ** BigInt(value.scale);
      if (value.coefficient % unit === 0n) return longValue(value.coefficient / unit);
      // dynamic-only(extension CIB-EXT-0032): CIB looks for a fraction through `doubleValue` (`:55-58`), which rounds one away beyond 15 digits
      return significantDigits(value.coefficient) > 15 ? failed(FailureTag.Unsupported, "decision-conversion-range") : decisionFailed();
    }
    case ValueTag.String: {
      // dynamic-only(extension CIB-EXT-0032): `Long.parseLong` reads Unicode decimal digits the kernel does not decide
      if (!isAscii(value.value)) return failed(FailureTag.Unsupported, "decision-conversion-text");
      const parsed = parseJavaLong(value.value);
      return parsed === null ? decisionFailed() : longValue(parsed);
    }
    case ValueTag.Double: {
      const exact = decimalOfDouble(value.bits);
      if (exact === null) return committed(untypedNull);
      const [coefficient, scale] = exact;
      return scale === 0n ? longValue(coefficient) : decisionFailed();
    }
    case ValueTag.Bool:
      return decisionFailed();
    case ValueTag.Date:
      // dynamic-only(extension CIB-EXT-0032): `convert` hands no Date here
      return failed(FailureTag.Unsupported, "decision-input-kind");
    case ValueTag.Null:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.StringList:
    case ValueTag.Opaque:
      return committed(value);
  }
  return assertNever(value);
}

/** Every converted value is a Java `Double`: a number's `doubleValue` and a text's `Double.parseDouble` (`DoubleDataTypeTransformer.java:31-52`). */
function convertToDouble(value: Value): Result<Value> {
  switch (value.tag) {
    case ValueTag.Int:
      return doubleValue(doubleOfDecimal(BigInt(value.value), 0n));
    case ValueTag.Decimal:
      return doubleValue(doubleOfDecimal(value.coefficient, BigInt(value.scale)));
    case ValueTag.String: {
      const numeral = doubleNumeral(value.value);
      if (numeral === null) return decisionFailed();
      // dynamic-only(capacity CIB-LIM-0209): counted as written, before the conversion, whose work grows with them
      return digitCount(numeral) > decimalBound ? failed(FailureTag.Unsupported, "decision-conversion-digits") : doubleValue(nearestDouble(numeral));
    }
    case ValueTag.Bool:
      return decisionFailed();
    case ValueTag.Date:
      // dynamic-only(extension CIB-EXT-0032): `convert` hands no Date here
      return failed(FailureTag.Unsupported, "decision-input-kind");
    case ValueTag.Double:
    case ValueTag.Null:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.StringList:
    case ValueTag.Opaque:
      return committed(value);
  }
  return assertNever(value);
}

function toBoolean(value: Value): Result<Value> {
  switch (value.tag) {
    case ValueTag.Bool:
      return committed(value);
    case ValueTag.String: {
      // dynamic-only(extension CIB-EXT-0032): `equalsIgnoreCase` folds non-ASCII letters (`ſ` as `s`), which the kernel does not decide
      if (!isAscii(value.value)) return failed(FailureTag.Unsupported, "decision-conversion-text");
      const folded = value.value.toLowerCase();
      if (folded === "true") return committed({ tag: ValueTag.Bool, value: true });
      return folded === "false" ? committed({ tag: ValueTag.Bool, value: false }) : decisionFailed();
    }
    case ValueTag.Int:
    case ValueTag.Decimal:
      return decisionFailed();
    case ValueTag.Double:
    case ValueTag.Date:
      // dynamic-only(extension CIB-EXT-0032): a Double is the run's data, whose failure no retained CIB answer shows; `convert` hands no Date here
      return failed(FailureTag.Unsupported, "decision-input-kind");
    case ValueTag.Null:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.StringList:
    case ValueTag.Opaque:
      return committed(value);
  }
  return assertNever(value);
}

function toTextValue(value: Value): Result<Value> {
  switch (value.tag) {
    case ValueTag.String:
      return committed(value);
    case ValueTag.Bool:
      return committed({ tag: ValueTag.String, value: value.value ? "true" : "false" });
    case ValueTag.Int:
      return committed({ tag: ValueTag.String, value: String(value.value) });
    case ValueTag.Decimal:
      // dynamic-only(extension CIB-EXT-0032): `String.valueOf` of a BigDecimal is a Java text form the kernel does not decide
      return failed(FailureTag.Unsupported, "decision-conversion-kind");
    case ValueTag.Double:
    case ValueTag.Date:
      // dynamic-only(extension CIB-EXT-0032): a Double is the run's data, whose text no retained CIB answer shows; `convert` hands no Date here
      return failed(FailureTag.Unsupported, "decision-input-kind");
    case ValueTag.Null:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.StringList:
    case ValueTag.Opaque:
      return committed(value);
  }
  return assertNever(value);
}

/**
 * An input's value: the visible binding nearest its scope occurrence, converted by its `typeRef`. An absent variable
 * reads as null, as `feel-scala` resolves an unknown name to null (`NO_VARIABLE_FOUND` is a suppressed failure since
 * 1.17, pinned `1.19.3`).
 */
function readInput(variables: Entries, input: DecisionInput): Result<Value> {
  switch (input.expression.tag) {
    case InputExpressionTag.Variable: {
      if (input.typeRef === null) return failed(FailureTag.Unsupported, "decision-input-type");
      const name = input.expression.name;
      return convert(input.typeRef, variables.find(([key]) => key === name)?.[1] ?? untypedNull);
    }
    case InputExpressionTag.Foreign:
      return failed(FailureTag.Unsupported, "decision-input-expression");
  }
  return assertNever(input.expression);
}

/**
 * A literal as the value FEEL yields: a whole number a value may hold is a Java integral number, any other a Decimal. Its
 * class stays unknown, since admission lets a number output through only under a `typeRef`, whose conversion decides its
 * Java type; feel-scala's `JavaValueMapper` yields a `Long` for it, which an untyped number output would keep.
 */
function literalValue(literal: FeelLiteral): Result<Value> {
  switch (literal.tag) {
    case FeelLiteralTag.Null:
      return committed(untypedNull);
    case FeelLiteralTag.Bool:
      return committed({ tag: ValueTag.Bool, value: literal.value });
    case FeelLiteralTag.String:
      return committed({ tag: ValueTag.String, value: literal.value });
    case FeelLiteralTag.DateTime: {
      const epochMs = zonedDateTime(literal.text);
      return epochMs === null ? failed(FailureTag.Unsupported, "decision-date") : committed({ tag: ValueTag.Date, epochMs });
    }
    case FeelLiteralTag.Number:
      if (literal.scale === 0 && portableInteger(literal.coefficient)) return committed(intValue(Number(literal.coefficient), IntClass.Unknown));
      return significantDigits(literal.coefficient) <= 15
        ? committed({ tag: ValueTag.Decimal, coefficient: literal.coefficient, scale: literal.scale })
        : failed(FailureTag.Unsupported, "decision-number");
  }
  return assertNever(literal);
}

/** `count × 10^exponent` against `coefficient × 10^-scale`: the sign of the difference. */
function compareNumber(count: bigint, exponent: number, coefficient: bigint, scale: number): number {
  const shift = exponent + scale;
  const difference = count * 10n ** BigInt(Math.max(shift, 0)) - coefficient * 10n ** BigInt(Math.max(-shift, 0));
  return difference < 0n ? -1 : difference > 0n ? 1 : 0;
}

/**
 * Three-valued FEEL comparison of a converted input with a number or a date: `null` is FEEL's null, which a NaN and an
 * infinity are too. FEEL's numbers are decimals, and it reads a Double by the decimal Java writes for it, so 0.1 equals `0.1`.
 * It takes a Date as a date and time without a zone, in the server's, which is UTC here (`DefaultValueMapper.scala`,
 * CIB-CFG-0013).
 */
function ordering(value: Value, bound: FeelLiteral): number | null {
  switch (value.tag) {
    case ValueTag.Date: {
      const limit = bound.tag === FeelLiteralTag.DateTime ? localDateTime(bound.text) : null;
      return limit === null ? null : value.epochMs < limit ? -1 : value.epochMs > limit ? 1 : 0;
    }
    case ValueTag.Int:
      return bound.tag === FeelLiteralTag.Number ? compareNumber(BigInt(value.value), 0, bound.coefficient, bound.scale) : null;
    case ValueTag.Double: {
      if (bound.tag !== FeelLiteralTag.Number) return null;
      const written = writtenDecimal(value.bits);
      return written === null ? null : compareNumber(...written, bound.coefficient, bound.scale);
    }
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.Decimal:
    case ValueTag.String:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return null;
  }
  return assertNever(value);
}

function satisfies(operator: Comparison, order: number): boolean {
  switch (operator) {
    case Comparison.Lt:
      return order < 0;
    case Comparison.Le:
      return order <= 0;
    case Comparison.Gt:
      return order > 0;
    case Comparison.Ge:
      return order >= 0;
  }
  return assertNever(operator);
}

/** Equality of a non-null literal with an input of its kind, which admission makes the only kind (`decision.testKind`). */
function equalsLiteral(value: Value, literal: FeelLiteral): boolean {
  switch (literal.tag) {
    case FeelLiteralTag.Null:
      switch (value.tag) {
        case ValueTag.Null:
          return true;
        case ValueTag.Double:
          return !finiteDouble(value.bits);
        case ValueTag.Bool:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Date:
        case ValueTag.String:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return false;
      }
      return assertNever(value);
    case FeelLiteralTag.Number:
    case FeelLiteralTag.DateTime:
      return ordering(value, literal) === 0;
    case FeelLiteralTag.String:
      switch (value.tag) {
        case ValueTag.String:
          return value.value === literal.value;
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
      return assertNever(value);
    case FeelLiteralTag.Bool:
      switch (value.tag) {
        case ValueTag.Bool:
          return value.value === literal.value;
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
      return assertNever(value);
  }
  return assertNever(literal);
}

/**
 * Item 5: equality against null is two-valued (`null` matches only null), a comparison or interval against null is
 * null, and a literal compares by value with an input of its kind.
 */
function test(value: Value, unary: UnaryTest): boolean | null {
  switch (unary.tag) {
    case UnaryTestTag.Literal:
      return equalsLiteral(value, unary.value);
    case UnaryTestTag.Compare: {
      const order = ordering(value, unary.bound);
      return order === null ? null : satisfies(unary.operator, order);
    }
    case UnaryTestTag.Interval: {
      const range = unary.value;
      const low = ordering(value, range.low);
      const high = ordering(value, range.high);
      if (low === null || high === null) return null;
      return (range.lowClosed ? low >= 0 : low > 0) && (range.highClosed ? high <= 0 : high < 0);
    }
  }
  return assertNever(unary);
}

/** A date limit the kernel does not read, one with a zone included: FEEL would test it as null, or never meet it. */
function unreadLimit(literal: FeelLiteral): boolean {
  switch (literal.tag) {
    case FeelLiteralTag.DateTime:
      return localDateTime(literal.text) === null;
    case FeelLiteralTag.Null:
    case FeelLiteralTag.Bool:
    case FeelLiteralTag.Number:
    case FeelLiteralTag.String:
      return false;
  }
  return assertNever(literal);
}

function unreadTest(unary: UnaryTest): boolean {
  switch (unary.tag) {
    case UnaryTestTag.Literal:
      return unreadLimit(unary.value);
    case UnaryTestTag.Compare:
      return unreadLimit(unary.bound);
    case UnaryTestTag.Interval:
      return unreadLimit(unary.value.low) || unreadLimit(unary.value.high);
  }
  return assertNever(unary);
}

/**
 * A test list is the three-valued disjunction of its tests; `not` swaps true and false and keeps null. A date the kernel
 * does not read stops the decision, so that no other rule is chosen in its place.
 */
function entryHolds(value: Value, entry: InputEntry): Result<boolean> {
  switch (entry.tag) {
    case InputEntryTag.Any:
      return committed(true);
    case InputEntryTag.Foreign:
      return failed(FailureTag.Unsupported, "decision-feel");
    case InputEntryTag.Tests: {
      const list = [entry.value.first, ...entry.value.rest];
      if (list.some(unreadTest)) return failed(FailureTag.Unsupported, "decision-date");
      const results = list.map((unary) => test(value, unary));
      const disjunction = results.includes(true) ? true : results.includes(null) ? null : false;
      return committed(entry.value.negated ? disjunction === false : disjunction === true);
    }
  }
  return assertNever(entry);
}

/** A rule matches only when every input entry is true. */
function ruleMatches(values: readonly Value[], rule: DecisionRule): Result<boolean> {
  let all = true;
  for (const [index, value] of values.entries()) {
    const entry = rule.inputs[index];
    if (entry === undefined) continue;
    const held = entryHolds(value, entry);
    if (!held.ok) return held;
    all &&= held.value;
  }
  return committed(all);
}

function outputLiteral(entry: OutputEntry): Result<Value> {
  switch (entry.tag) {
    case OutputEntryTag.Literal:
      return literalValue(entry.value);
    case OutputEntryTag.Blank:
      return failed(FailureTag.Unsupported, "decision-blank-output");
    case OutputEntryTag.Foreign:
      return failed(FailureTag.Unsupported, "decision-feel");
  }
  return assertNever(entry);
}

/**
 * One matching rule's entry map, each output entry converted by its output's `typeRef`, in output order. An output
 * without a name is the only one and gets the empty name, which no value shows: admission refuses the mappings that would
 * make a map of it (`work.rule.outputName`).
 */
function ruleEntries(outputs: readonly DecisionOutput[], rule: DecisionRule): Result<Entries> {
  const entries: Binding[] = [];
  for (const [index, output] of outputs.entries()) {
    const entry = rule.outputs[index];
    if (entry === undefined) continue;
    const literal = outputLiteral(entry);
    if (!literal.ok) return literal;
    const value = output.typeRef === null ? literal : convert(output.typeRef, literal.value);
    if (!value.ok) return value;
    entries.push([output.name ?? "", value.value]);
  }
  return committed(entries);
}

/** Value equality as CIB's typed values compare (`DmnEvaluatedOutputImpl.java:69-80`), over the kinds an output holds. */
function sameValue(left: Value, right: Value): boolean {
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
          return right.value === left.value;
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
          return right.value === left.value && right.carrier === left.carrier;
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
          return right.value === left.value;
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
    case ValueTag.Double:
      switch (right.tag) {
        case ValueTag.Double:
          return right.bits === left.bits;
        case ValueTag.Null:
        case ValueTag.Bool:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Date:
        case ValueTag.String:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return false;
      }
      return assertNever(right);
    case ValueTag.Date:
      switch (right.tag) {
        case ValueTag.Date:
          return right.epochMs === left.epochMs;
        case ValueTag.Null:
        case ValueTag.Bool:
        case ValueTag.Int:
        case ValueTag.Decimal:
        case ValueTag.Double:
        case ValueTag.String:
        case ValueTag.StringList:
        case ValueTag.List:
        case ValueTag.Map:
        case ValueTag.Opaque:
          return false;
      }
      return assertNever(right);
    case ValueTag.Decimal:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return false;
  }
  return assertNever(left);
}

const sameEntries = (left: Entries, right: Entries): boolean =>
  left.length === right.length && left.every(([name, value], index) => {
    const other = right[index];
    return other !== undefined && other[0] === name && sameValue(value, other[1]);
  });

/** A matching rule's id and its entry map. */
type Matched = readonly [string, Entries];

/** Item 5: the hit policy over every matching rule's entry map, in rule order, each beside its rule's id. */
function applyHitPolicy(table: DecisionTable, results: readonly Matched[]): Result<readonly Matched[]> {
  if (table.aggregation !== null) return failed(FailureTag.Unsupported, "decision-hit-policy");
  const [first, ...rest] = results;
  switch (table.hitPolicy) {
    case HitPolicy.Unique:
      return results.length > 1 ? decisionFailed() : committed(results);
    case HitPolicy.First:
      return committed(first === undefined ? [] : [first]);
    case HitPolicy.Any:
      if (first === undefined) return committed([]);
      return rest.every((other) => sameEntries(first[1], other[1])) ? committed([first]) : decisionFailed();
    case HitPolicy.RuleOrder:
    case HitPolicy.Collect:
      return committed(results);
    case HitPolicy.Priority:
    case HitPolicy.OutputOrder:
      return failed(FailureTag.Unsupported, "decision-hit-policy");
  }
  return assertNever(table.hitPolicy);
}

/**
 * The evaluation of `table` against the variables visible from the task's scope occurrence: its converted input values, and
 * the entry maps of the selected rules, each beside its rule's id.
 */
function tableResults(table: DecisionTable, variables: Entries): Result<readonly [readonly Value[], readonly Matched[]]> {
  const values: Value[] = [];
  for (const input of table.inputs) {
    const value = readInput(variables, input);
    if (!value.ok) return value;
    values.push(value.value);
  }
  const matching: DecisionRule[] = [];
  for (const rule of table.rules) {
    const matched = ruleMatches(values, rule);
    if (!matched.ok) return matched;
    if (matched.value) matching.push(rule);
  }
  const results: Matched[] = [];
  for (const rule of matching) {
    const entries = ruleEntries(table.outputs, rule);
    if (!entries.ok) return entries;
    results.push([rule.id, entries.value]);
  }
  const selected = applyHitPolicy(table, results);
  return selected.ok ? committed([values, selected.value] as const) : selected;
}

/** A Map value in the Data semantics' key order; CIB's entry maps are `HashMap`s, whose order is no fact. */
const entryMap = (entries: Entries): Value =>
  ({ tag: ValueTag.Map, entries: [...entries].sort((left, right) => compareStrings(left[0], right[0])) });

/**
 * The mapper CIB applies to the result (`SingleEntryDecisionResultMapper`, `SingleResultDecisionResultMapper`,
 * `CollectEntriesDecisionResultMapper`, `ResultListDecisionTableResultMapper`, `DmnDecisionResultImpl.java:51-105`).
 */
function mapResult(mapping: DecisionResultMapping, results: readonly Entries[]): Result<Value> {
  const [only, ...others] = results;
  switch (mapping) {
    case DecisionResultMapping.SingleEntry: {
      if (only === undefined) return committed(untypedNull);
      const [entry, ...more] = only;
      return others.length === 0 && entry !== undefined && more.length === 0 ? committed(entry[1]) : decisionFailed();
    }
    case DecisionResultMapping.SingleResult:
      if (only === undefined) return committed(untypedNull);
      return others.length === 0 ? committed(entryMap(only)) : decisionFailed();
    case DecisionResultMapping.CollectEntries:
      if (new Set(results.flatMap((entries) => entries.map(([name]) => name))).size > 1) return decisionFailed();
      return committed({ tag: ValueTag.List, items: results.flatMap((entries) => entries.map(([, value]) => value)) });
    case DecisionResultMapping.ResultList:
      return committed({ tag: ValueTag.List, items: results.map(entryMap) });
  }
  return assertNever(mapping);
}

/**
 * The writes a Business Rule Task's decision makes: `(resultVariable, mapped value)`, or none without a result
 * variable, since CIB applies no mapper then and its `decisionResult` is transient (`DecisionEvaluationUtil.java:79-87`);
 * and the evaluation itself, which CIB records in its history either way.
 * The mapped value lies in the value domain as every variable value does; CIB stores one of any size (CIB-LIM-0140).
 */
export function runDecision(program: Program, caller: CallerRef, work: RuleWork, variables: Entries):
  Result<readonly [Entries, DecisionEvaluation]> {
  if (work.decision.tag !== ValueSourceTag.Literal) return failed(FailureTag.Unsupported, "work-rule-decision-expression");
  const decision = programDecisionFor(program, caller, work);
  if (decision === null) return failed(FailureTag.Unsupported, "work-rule-decision-missing");
  if (decision.logic.tag !== DecisionLogicTag.Table) return failed(FailureTag.Unsupported, "decision-logic");
  const results = tableResults(decision.logic.value, variables);
  if (!results.ok) return results;
  const [inputs, selected] = results.value;
  const evaluation: DecisionEvaluation = {
    decision: decision.id, inputs, matched: selected.map(([ruleId, entries]) => ({ ruleId, outputs: entries.map(([, value]) => value) })),
  };
  if (work.resultVariable === null) return committed([[], evaluation] as const);
  const mapped = mapResult(work.resultMapping, selected.map(([, entries]) => entries));
  if (!mapped.ok) return mapped;
  return inValueDomain(program.options.bounds, mapped.value)
    ? committed([[[work.resultVariable, mapped.value]], evaluation] as const)
    // dynamic-only(capacity CIB-LIM-0140): how many rules match, and so the mapped result's size, depends on the run's data.
    : failed(FailureTag.Unsupported, "decision-result-outside-domain");
}
