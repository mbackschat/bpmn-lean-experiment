/**
 * Data: the Core JUEL evaluator, transcribed from `Kernel/Feature/Data/Juel.lean`.
 *
 * One parsed JUEL text evaluates over the portable value domain and Java's carriers for it, as the pinned
 * `cibseven-juel` does ([expression semantics](../../../../../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#evaluation)).
 * Integers are 64-bit `bigint`s carrying their Java class, and a Double is its IEEE 754 bits; a rule that reaches a Java
 * surface the kernel does not represent ends as `unsupported`. Strings are indexed and ordered in UTF-16 code units, as Java does.
 */
import { IntClass, assertNever, integerLexeme, isAscii, javaTrim, parseJavaInt, untypedNull, ValueTag, withinJavaInt, type Value } from "../../il/types.js";
import { MomentUnit, stepMoment, withinYears } from "../../il/moment.js";
import {
  JuelBinary, JuelCallTag, JuelDateMethod, JuelMethod, JuelNodeTag, JuelUnary, juelClock, juelDateArguments, juelMethodCounts, type JuelCallNode, type JuelNode,
} from "../../il/types/juel.js";
import {
  EvaluationTag, MomentViewTag, addDoubles, asMoment, decimalBound, digitCount, divideDoubles, doubleNumeral, multiplyDoubles, nearestDouble, negateDouble, orderDoubles, remainderDoubles,
  subtractDoubles, type Evaluation,
} from "../../hooks.js";
import type { EvalContext } from "../../state.js";
import {
  EqualClassTag, JValTag, NumberClass, OrderClassTag, bool, computedText, date, deciding, dotEe, double, elError, equalClass,
  equalRank, fail, firstIndex, fromValue, integer, isList, isMap, isNull, joinText, lastIndex, long, matchCount, nullValue,
  intOfDouble, numberClass, numberRank, ok, orderClass, orderRank, portable, replaceUnits, siteValue, stopped, text, toBool, toDecimal, toDouble, toLong, toText,
  unsupported,
  type Decimal, type Eval, type JVal,
} from "./juel/coercion.js";

/** Evaluate a JUEL node table against the context's variables, innermost binding first. */
export function evaluateJuel(context: EvalContext, nodes: readonly JuelNode[]): Evaluation {
  if (nodes.length === 0) return { tag: EvaluationTag.Unsupported, code: "expression.juel.malformed" };
  const result = node(context, nodes, nodes.length - 1);
  if (!result.ok) {
    return result.stop.unsupported
      ? { tag: EvaluationTag.Unsupported, code: result.stop.code }
      : { tag: EvaluationTag.Failure, code: result.stop.code };
  }
  const value = context.domainChecked === false ? siteValue(result.value) : portable(context.bounds, result.value);
  return value === null
    // dynamic-only(capacity CIB-LIM-0010): whether a result is portable depends on the run's data.
    ? { tag: EvaluationTag.Unsupported, code: "juel.resultOutsideDomain" }
    : { tag: EvaluationTag.Value, result: value };
}

function child(nodes: readonly JuelNode[], parent: number, index: number): boolean {
  return Number.isInteger(index) && index >= 0 && index < parent && index < nodes.length;
}

/** The first number of more digits than a Decimal computed here may have. */
const decimalDigitsEnd = 10n ** decimalBound;

/**
 * A node's value, refused where it is a Decimal of more digits or of a scale further from 0 than `decimalBound`. Every
 * operand is a node's value, so each operation over Decimals, one a later change adds included, starts from numbers within
 * the bound and owes no check of its own. A text has none here: what can lengthen one asks `computedText`.
 */
function boundedDecimal(value: JVal): Eval<JVal> {
  const decider = orderClass(value);
  switch (decider.tag) {
    case OrderClassTag.BigDecimal: {
      const parts = toDecimal(value);
      if (!parts.ok) return stopped(parts);
      const [coefficient, scale] = parts.value;
      return -decimalDigitsEnd < coefficient && coefficient < decimalDigitsEnd && -decimalBound <= scale && scale <= decimalBound
        ? ok(value)
        // dynamic-only(capacity CIB-LIM-0209): the digits and the scale depend on the run's data.
        : unsupported("juel.decimalRange");
    }
    case OrderClassTag.Incomparable:
    case OrderClassTag.Boolean:
    case OrderClassTag.Date:
    case OrderClassTag.Text:
    case OrderClassTag.Long:
    case OrderClassTag.Double:
      return ok(value);
  }
  return assertNever(decider);
}

/** Node `at`, its value bounded once here; every child is an earlier node, so the recursion ends. */
function node(context: EvalContext, nodes: readonly JuelNode[], at: number): Eval<JVal> {
  const current = nodes[at];
  if (current === undefined) return unsupported("expression.juel.malformed");
  const value = visit(context, (index) =>
    child(nodes, at, index) ? node(context, nodes, index) : unsupported("expression.juel.malformed"), current);
  return value.ok ? boundedDecimal(value.value) : value;
}

/** One node, given `sub`, the evaluation of an earlier node: the one dispatch over `JuelNode`. */
function visit(context: EvalContext, sub: (index: number) => Eval<JVal>, current: JuelNode): Eval<JVal> {
  switch (current.tag) {
    case JuelNodeTag.Text:
      return ok(text(current.value));
    case JuelNodeTag.Composite: {
      let out = "";
      for (const part of current.parts) {
        const value = sub(part);
        if (!value.ok) return stopped(value);
        const rendered = toText(value.value);
        if (!rendered.ok) return stopped(rendered);
        const joined = joinText(out, rendered.value);
        if (!joined.ok) return stopped(joined);
        out = joined.value;
      }
      return ok(text(out));
    }
    case JuelNodeTag.Null:
      return ok(nullValue);
    case JuelNodeTag.Bool:
      return ok(bool(current.value));
    case JuelNodeTag.Integer: {
      const value = integerLexeme(current.digits);
      return value === null ? unsupported("expression.juel.malformed") : ok(long(value));
    }
    case JuelNodeTag.Float:
      return floatLiteral(current.lexeme);
    case JuelNodeTag.StringLiteral:
      return ok(text(current.value));
    case JuelNodeTag.Identifier: {
      const found = context.variables.find(([name]) => name === current.name);
      return found === undefined ? fail("unknown-variable") : fromValue(found[1]);
    }
    case JuelNodeTag.Function: {
      const clock = juelClock(current.payload);
      if (clock === null) return unsupported("expression.juel.function");
      const now = BigInt(context.nowMs);
      return dateResult(withinYears(now) ? now : null);
    }
    case JuelNodeTag.Dot: {
      const base = sub(current.base);
      if (!base.ok) return base;
      return isNull(base.value) ? ok(nullValue) : property(base.value, text(current.property));
    }
    case JuelNodeTag.Bracket: {
      const base = sub(current.base);
      if (!base.ok) return base;
      if (isNull(base.value)) return ok(nullValue);
      const name = sub(current.property);
      if (!name.ok) return name;
      return isNull(name.value) ? ok(nullValue) : property(base.value, name.value);
    }
    case JuelNodeTag.Call:
      return methodCall(current.payload, sub);
    case JuelNodeTag.ComputedCall:
      return unsupported("expression.juel.computedMethod");
    case JuelNodeTag.Unary: {
      const operand = sub(current.operand);
      if (!operand.ok) return operand;
      return unary(current.op, operand.value);
    }
    case JuelNodeTag.Binary:
      return binary(current.payload.op, sub, current.payload.left, current.payload.right);
    case JuelNodeTag.Choice: {
      const { condition: conditionIndex, whenTrue, whenFalse } = current.payload;
      const condition = sub(conditionIndex);
      if (!condition.ok) return condition;
      const holds = toBool(condition.value);
      if (!holds.ok) return stopped(holds);
      return sub(holds.value ? whenTrue : whenFalse);
    }
  }
  return assertNever(current);
}

/** `Double.valueOf` of a floating literal. */
function floatLiteral(lexeme: string): Eval<JVal> {
  const numeral = doubleNumeral(lexeme);
  if (numeral === null) return unsupported("expression.juel.malformed");
  return digitCount(numeral) > decimalBound ? unsupported("expression.juel.floatLiteral") : ok(double(nearestDouble(numeral)));
}

// Operators (NumberOperations, BooleanOperations; EL §1.7 to §1.11)

function aligned(left: Decimal, right: Decimal): readonly [bigint, bigint, bigint] {
  const scale = left[1] > right[1] ? left[1] : right[1];
  return [left[0] * 10n ** (scale - left[1]), right[0] * 10n ** (scale - right[1]), scale];
}

function decimalCompare(left: Decimal, right: Decimal): number {
  const [a, b] = aligned(left, right);
  return a < b ? -1 : a > b ? 1 : 0;
}

function addDecimal(left: Decimal, right: Decimal): Decimal {
  const [x, y, scale] = aligned(left, right);
  return [x + y, scale];
}

function subtractDecimal(left: Decimal, right: Decimal): Decimal {
  const [x, y, scale] = aligned(left, right);
  return [x - y, scale];
}

const multiplyDecimal = (left: Decimal, right: Decimal): Decimal => [left[0] * right[0], left[1] + right[1]];

type OnDoubles = (left: bigint, right: bigint) => bigint;

/** `rule` over both operands as Doubles, the left one converted first. */
function onDoubles(rule: OnDoubles, left: JVal, right: JVal): Eval<JVal> {
  const a = toDouble(left);
  if (!a.ok) return stopped(a);
  const b = toDouble(right);
  return b.ok ? ok(double(rule(a.value, b.value))) : stopped(b);
}

/** `NumberOperations.add`, `sub` or `mul`, given its rule over BigDecimals, over Doubles and over longs. */
function arithmetic(
  onDecimal: (left: Decimal, right: Decimal) => Decimal, onDouble: OnDoubles, onLong: (left: bigint, right: bigint) => bigint, left: JVal, right: JVal,
): Eval<JVal> {
  const decider = deciding(numberRank, numberClass(left), numberClass(right));
  switch (decider) {
    case NumberClass.Absent:
      return ok(long(0n));
    case NumberClass.BigDecimal: {
      const a = toDecimal(left);
      if (!a.ok) return stopped(a);
      const b = toDecimal(right);
      if (!b.ok) return stopped(b);
      const [coefficient, scale] = onDecimal(a.value, b.value);
      return ok({ tag: JValTag.Decimal, coefficient, scale });
    }
    case NumberClass.Double:
      return onDoubles(onDouble, left, right);
    case NumberClass.Long: {
      const a = toLong(left);
      if (!a.ok) return stopped(a);
      const b = toLong(right);
      if (!b.ok) return stopped(b);
      return ok(long(onLong(a.value, b.value)));
    }
  }
  return assertNever(decider);
}

/** `BigDecimal.divide(divisor, HALF_UP)` by a divisor that is not zero: at the dividend's scale, a half away from zero. */
function divideDecimal(left: Decimal, right: Decimal): Decimal {
  const magnitude = (value: bigint): bigint => (value < 0n ? -value : value);
  const power = (scale: bigint): bigint => (scale > 0n ? 10n ** scale : 1n);
  const dividend = magnitude(left[0]) * power(right[1]);
  const divisor = magnitude(right[0]) * power(-right[1]);
  const quotient = (2n * dividend + divisor) / (2n * divisor);
  return [(left[0] < 0n) === (right[0] < 0n) ? quotient : -quotient, left[1]];
}

/** `NumberOperations.div`: over Doubles unless an operand is a BigDecimal, two Longs included. */
function quotient(left: JVal, right: JVal): Eval<JVal> {
  const decider = deciding(numberRank, numberClass(left), numberClass(right));
  switch (decider) {
    case NumberClass.Absent:
      return ok(long(0n));
    case NumberClass.BigDecimal: {
      const a = toDecimal(left);
      if (!a.ok) return stopped(a);
      const b = toDecimal(right);
      if (!b.ok) return stopped(b);
      // `ArithmeticException`, which no EL resolver wraps, as for `%` (`NumberOperations.java:127`).
      if (b.value[0] === 0n) return fail("juel.arithmetic");
      const [coefficient, scale] = divideDecimal(a.value, b.value);
      return ok({ tag: JValTag.Decimal, coefficient, scale });
    }
    case NumberClass.Double:
    case NumberClass.Long:
      return onDoubles(divideDoubles, left, right);
  }
  return assertNever(decider);
}

function remainder(left: JVal, right: JVal): Eval<JVal> {
  const decider = deciding(numberRank, numberClass(left), numberClass(right));
  switch (decider) {
    case NumberClass.Absent:
      return ok(long(0n));
    case NumberClass.BigDecimal:
    case NumberClass.Double:
      return onDoubles(remainderDoubles, left, right);
    case NumberClass.Long: {
      const a = toLong(left);
      if (!a.ok) return stopped(a);
      const b = toLong(right);
      if (!b.ok) return stopped(b);
      // `ArithmeticException`, which no EL resolver wraps (`NumberOperations.java:141`).
      return b.value === 0n ? fail("juel.arithmetic") : ok(long(a.value % b.value));
    }
  }
  return assertNever(decider);
}

function negate(value: JVal): Eval<JVal> {
  switch (value.tag) {
    case JValTag.Null:
      return ok(long(0n));
    case JValTag.Decimal:
      return ok({ tag: JValTag.Decimal, coefficient: -value.coefficient, scale: value.scale });
    case JValTag.Double:
      return ok(double(negateDouble(value.bits)));
    case JValTag.String: {
      if (dotEe(value)) {
        const read = toDouble(value);
        return read.ok ? ok(double(negateDouble(read.value))) : stopped(read);
      }
      const parsed = toLong(value);
      return parsed.ok ? ok(long(-parsed.value)) : stopped(parsed);
    }
    case JValTag.Int:
      return negateInt(value.value, value.carrier);
    case JValTag.Bool:
    case JValTag.Date:
    case JValTag.List:
    case JValTag.Map:
      return fail(elError);
  }
  return assertNever(value);
}

function isEmpty(value: JVal): boolean {
  switch (value.tag) {
    case JValTag.Null:
      return true;
    case JValTag.String:
      return value.value === "";
    case JValTag.List:
      return value.items.length === 0;
    case JValTag.Map:
      return value.entries.length === 0;
    case JValTag.Bool:
    case JValTag.Int:
    case JValTag.Decimal:
    case JValTag.Double:
    case JValTag.Date:
      return false;
  }
  return assertNever(value);
}

function unary(op: JuelUnary, value: JVal): Eval<JVal> {
  switch (op) {
    case JuelUnary.Not: {
      const holds = toBool(value);
      return holds.ok ? ok(bool(!holds.value)) : stopped(holds);
    }
    case JuelUnary.Neg:
      return negate(value);
    case JuelUnary.Empty:
      return ok(bool(isEmpty(value)));
  }
  return assertNever(op);
}

/** `BooleanOperations.lt0`'s order of `left` against `right` (−1, 0, 1), both non-null; `null` for a NaN on either side. */
function order(left: JVal, right: JVal): Eval<number | null> {
  const [leftClass, rightClass] = [orderClass(left), orderClass(right)];
  const decider = deciding(orderRank, leftClass, rightClass);
  switch (decider.tag) {
    case OrderClassTag.BigDecimal: {
      const a = toDecimal(left);
      if (!a.ok) return stopped(a);
      const b = toDecimal(right);
      return b.ok ? ok(decimalCompare(a.value, b.value)) : stopped(b);
    }
    case OrderClassTag.Double: {
      const a = toDouble(left);
      if (!a.ok) return stopped(a);
      const b = toDouble(right);
      return b.ok ? ok(orderDoubles(a.value, b.value)) : stopped(b);
    }
    case OrderClassTag.Long: {
      const a = toLong(left);
      if (!a.ok) return stopped(a);
      const b = toLong(right);
      return b.ok ? ok(a.value < b.value ? -1 : a.value > b.value ? 1 : 0) : stopped(b);
    }
    case OrderClassTag.Text: {
      const a = toText(left);
      if (!a.ok) return stopped(a);
      const b = toText(right);
      // JavaScript compares strings by UTF-16 code unit, as `String.compareTo` does.
      return b.ok ? ok(a.value < b.value ? -1 : a.value > b.value ? 1 : 0) : stopped(b);
    }
    case OrderClassTag.Boolean:
    case OrderClassTag.Date:
    case OrderClassTag.Incomparable:
      if (leftClass.tag === OrderClassTag.Boolean && rightClass.tag === OrderClassTag.Boolean) {
        return ok(Number(leftClass.value) - Number(rightClass.value));
      }
      if (leftClass.tag === OrderClassTag.Date && rightClass.tag === OrderClassTag.Date) {
        return ok(leftClass.epochMs < rightClass.epochMs ? -1 : leftClass.epochMs > rightClass.epochMs ? 1 : 0);
      }
      // A Boolean or a Date against another class is a `ClassCastException`; two collections are no `Comparable`.
      return fail(elError);
  }
  return assertNever(decider);
}

/** `<`, `>`, `<=` or `>=`: `inclusive` answers two nulls, `holds` reads the order of two non-null operands. `<=` is
 * “not greater” and `>=` “not less”, as in Java, so both hold for a NaN. */
function relational(inclusive: boolean, holds: (sign: number | null) => boolean, left: JVal, right: JVal): Eval<JVal> {
  // dynamic-only(capacity CIB-LIM-0010): Java answers two collections by reference identity first, which values do not have.
  if ((isList(left) && isList(right)) || (isMap(left) && isMap(right))) return unsupported("juel.identity");
  if (isNull(left) && isNull(right)) return ok(bool(inclusive));
  if (isNull(left) || isNull(right)) return ok(bool(false));
  const compared = order(left, right);
  if (!compared.ok) return stopped(compared);
  return ok(bool(holds(compared.value)));
}

/** `BooleanOperations.eq`. */
function equal(left: JVal, right: JVal): Eval<boolean> {
  const decider = deciding(equalRank, equalClass(left), equalClass(right));
  switch (decider.tag) {
    case EqualClassTag.Absent:
      return ok(isNull(left) && isNull(right));
    case EqualClassTag.BigDecimal: {
      const a = toDecimal(left);
      if (!a.ok) return stopped(a);
      const b = toDecimal(right);
      return b.ok ? ok(a.value[0] === b.value[0] && a.value[1] === b.value[1]) : stopped(b);
    }
    case EqualClassTag.Double: {
      // `Double.equals` compares the bits, in which every NaN is one: `0.0` differs from `-0.0` and a NaN equals itself.
      const a = toDouble(left);
      if (!a.ok) return stopped(a);
      const b = toDouble(right);
      return b.ok ? ok(a.value === b.value) : stopped(b);
    }
    case EqualClassTag.Long: {
      const a = toLong(left);
      if (!a.ok) return stopped(a);
      const b = toLong(right);
      return b.ok ? ok(a.value === b.value) : stopped(b);
    }
    case EqualClassTag.Boolean: {
      const a = toBool(left);
      if (!a.ok) return stopped(a);
      const b = toBool(right);
      return b.ok ? ok(a.value === b.value) : stopped(b);
    }
    case EqualClassTag.Text: {
      const a = toText(left);
      if (!a.ok) return stopped(a);
      const b = toText(right);
      return b.ok ? ok(a.value === b.value) : stopped(b);
    }
    case EqualClassTag.ByEquals:
      return decided(javaEquals(left, decider.value));
  }
  return assertNever(decider);
}

/**
 * Java `equals` of an evaluated value against a context value, three-valued: `null` when it depends on the class of an
 * Integer one side does not record, or on an opaque value,
 * which `fromValue` keeps out of every evaluated value (`value-opaque`). Every comparison
 * the evaluator makes has a context value on one side, an item or entry of a collection or the collection itself, whose
 * `equals` Java keeps symmetric; so two equal Integers leave the answer to their classes.
 */
function javaEquals(left: JVal, value: Value): boolean | null {
  const converted = fromValue(value);
  if (!converted.ok) return null;
  const right = converted.value;
  const itemEquals = (item: Value, other: Value): boolean | null => {
    const leftItem = fromValue(item);
    return leftItem.ok ? javaEquals(leftItem.value, other) : null;
  };
  switch (left.tag) {
    case JValTag.Int:
      if (!sameKind(left, right) || left.value !== right.value) return false;
      // `Integer`, `Long` and `Short.equals` (`integersEqual` in Lean): equal values of two known classes.
      return left.carrier === IntClass.Unknown || right.carrier === IntClass.Unknown ? null : left.carrier === right.carrier;
    case JValTag.Decimal:
      return sameKind(left, right) && left.coefficient === right.coefficient && left.scale === right.scale;
    case JValTag.Double:
      return sameKind(left, right) && left.bits === right.bits;
    case JValTag.Date:
      return sameKind(left, right) && left.epochMs === right.epochMs;
    case JValTag.List: {
      if (!sameKind(left, right) || left.items.length !== right.items.length) return false;
      return every(left.items.map((item, index) => itemEquals(item, right.items[index] as Value)));
    }
    case JValTag.Map: {
      if (!sameKind(left, right) || left.entries.length !== right.entries.length) return false;
      const pairs = left.entries.map(([name, item]) => {
        const other = right.entries.find(([key]) => key === name);
        return other === undefined ? false : itemEquals(item, other[1]);
      });
      return every(pairs);
    }
    case JValTag.Null:
      return sameKind(left, right);
    case JValTag.Bool:
    case JValTag.String:
      return sameKind(left, right) && left.value === right.value;
  }
  return assertNever(left);
}

/** Whether `right` is of `left`'s kind, the one kind `equals` of two carriers compares within. */
function sameKind<T extends JVal>(left: T, right: JVal): right is Extract<JVal, { readonly tag: T["tag"] }> {
  return right.tag === left.tag;
}

/** Three-valued conjunction: false wins, then unknown. */
function every(answers: readonly (boolean | null)[]): boolean | null {
  if (answers.includes(false)) return false;
  return answers.includes(null) ? null : true;
}

/** Three-valued disjunction: true wins, then unknown. */
function some(answers: readonly (boolean | null)[]): boolean | null {
  if (answers.includes(true)) return true;
  return answers.includes(null) ? null : false;
}

/** Unary `-` of an Integer, in its class's width: `(short) -value` for a Short (`NumberOperations.java:171-173`). */
function negateInt(value: bigint, carrier: IntClass): Eval<JVal> {
  switch (carrier) {
    case IntClass.Integer: return ok({ tag: JValTag.Int, value: BigInt.asIntN(32, -value), carrier });
    case IntClass.Long: return ok(long(-value));
    case IntClass.Short: return ok({ tag: JValTag.Int, value: BigInt.asIntN(16, -value), carrier });
    case IntClass.Unknown:
      // dynamic-only(capacity CIB-LIM-0010): the least Integer or Short negates to itself, the same number as a Long does not.
      if (value === -2147483648n || value === -32768n) return unsupported("juel.integerCarrier");
      return ok({ tag: JValTag.Int, value: BigInt.asIntN(64, -value), carrier });
  }
  return assertNever(carrier);
}

function decided(answer: boolean | null): Eval<boolean> {
  // dynamic-only(capacity CIB-LIM-0010): an Integer's Java class is not recorded on one side of an `equals`.
  return answer === null ? unsupported("juel.integerCarrier") : ok(answer);
}

/**
 * `left op right`, the one dispatch over `JuelBinary`: `and` and `or` skip their right operand once the left one
 * decides (EL §1.9); every other operator evaluates both, left first.
 */
function binary(op: JuelBinary, sub: (index: number) => Eval<JVal>, leftIndex: number, rightIndex: number): Eval<JVal> {
  const both = (rule: (left: JVal, right: JVal) => Eval<JVal>): Eval<JVal> => {
    const left = sub(leftIndex);
    if (!left.ok) return left;
    const right = sub(rightIndex);
    return right.ok ? rule(left.value, right.value) : right;
  };
  const logical = (decisive: boolean): Eval<JVal> => {
    const left = sub(leftIndex);
    if (!left.ok) return left;
    const first = toBool(left.value);
    if (!first.ok) return stopped(first);
    if (first.value === decisive) return ok(bool(first.value));
    const right = sub(rightIndex);
    if (!right.ok) return right;
    const second = toBool(right.value);
    return second.ok ? ok(bool(second.value)) : stopped(second);
  };
  switch (op) {
    case JuelBinary.Div:
      return both(quotient);
    case JuelBinary.And:
      return logical(false);
    case JuelBinary.Or:
      return logical(true);
    case JuelBinary.Eq:
      return both((left, right) => {
        const same = equal(left, right);
        return same.ok ? ok(bool(same.value)) : stopped(same);
      });
    case JuelBinary.Ne:
      return both((left, right) => {
        const same = equal(left, right);
        return same.ok ? ok(bool(!same.value)) : stopped(same);
      });
    case JuelBinary.Lt:
      return both((left, right) => relational(false, (sign) => sign === -1, left, right));
    case JuelBinary.Gt:
      return both((left, right) => relational(false, (sign) => sign === 1, left, right));
    case JuelBinary.Le:
      return both((left, right) => relational(true, (sign) => sign !== 1, left, right));
    case JuelBinary.Ge:
      return both((left, right) => relational(true, (sign) => sign !== -1, left, right));
    case JuelBinary.Add:
      return both((left, right) => arithmetic(addDecimal, addDoubles, (a, b) => a + b, left, right));
    case JuelBinary.Sub:
      return both((left, right) => arithmetic(subtractDecimal, subtractDoubles, (a, b) => a - b, left, right));
    case JuelBinary.Mul:
      return both((left, right) => arithmetic(multiplyDecimal, multiplyDoubles, (a, b) => a * b, left, right));
    case JuelBinary.Mod:
      return both(remainder);
  }
  return assertNever(op);
}

// Property access (AstProperty.eval; EL §1.6)

/** A property of a scalar base: one of the bean properties its class has is a host property, anything else is not found. */
function scalarProperty(beanProperties: readonly string[], name: JVal): Eval<JVal> {
  const rendered = toText(name);
  if (!rendered.ok) return stopped(rendered);
  // dynamic-only(capacity CIB-LIM-0010): a Java bean property of a host class.
  return beanProperties.includes(rendered.value) ? unsupported("juel.beanProperty") : fail("juel.propertyNotFound");
}

/** `base.name` or `base[name]` over a non-null base and property. */
function property(base: JVal, name: JVal): Eval<JVal> {
  switch (base.tag) {
    case JValTag.Map: {
      const key = textArgument(name);
      // dynamic-only(interpretation CIB-LIM-0010): a non-String key's lookup depends on the host Map class.
      if (key === null) return unsupported("juel.indexType");
      const entry = base.entries.find(([candidate]) => candidate === key);
      return entry === undefined ? ok(nullValue) : fromValue(entry[1]);
    }
    case JValTag.List: {
      const index = listIndex(name);
      if (!index.ok) return stopped(index);
      const item = index.value >= 0 && index.value < base.items.length ? base.items[index.value] : undefined;
      return item === undefined ? ok(nullValue) : fromValue(item);
    }
    case JValTag.String:
      return scalarProperty(["class", "empty", "blank", "bytes"], name);
    case JValTag.Double:
      // `isNaN` and `isInfinite` are bean properties (`Introspector.decapitalize`).
      return scalarProperty(["class", "naN", "infinite"], name);
    case JValTag.Date:
      return scalarProperty(["class", "date", "day", "hours", "minutes", "month", "seconds", "time", "timezoneOffset", "year"], name);
    case JValTag.Bool:
    case JValTag.Int:
    case JValTag.Decimal:
    case JValTag.Null:
      return scalarProperty(["class"], name);
  }
  return assertNever(base);
}

/** `ListELResolver`'s index: an Integer narrowed as `intValue`, a Double by `intOfDouble`, a String through `Integer.parseInt`. */
function listIndex(name: JVal): Eval<number> {
  const digits = textArgument(name);
  if (digits !== null) {
    // dynamic-only(extension CIB-LIM-0010): `Integer.parseInt` reads Unicode digits the kernel does not model.
    if (!isAscii(digits)) return unsupported("juel.nonAsciiText");
    const parsed = parseJavaInt(digits);
    return parsed === null ? fail(elError) : ok(Number(parsed));
  }
  const index = intArgument(name);
  // dynamic-only(interpretation CIB-LIM-0010): another index kind's coercion depends on the shaded resolver; CIB reads index 0
  // for a NaN, and no infinity or number beyond `int` was asked.
  return index === null ? unsupported("juel.indexType") : ok(index);
}

// Methods (AstMethod.invoke; the closed list)

/** The arguments of a call, in order, up to the first that stops. */
function argumentValues(indexes: readonly number[], sub: (index: number) => Eval<JVal>): Eval<readonly JVal[]> {
  const args: JVal[] = [];
  for (const index of indexes) {
    const arg = sub(index);
    if (!arg.ok) return stopped(arg);
    args.push(arg.value);
  }
  return ok(args);
}

function methodCall(payload: JuelCallNode, sub: (index: number) => Eval<JVal>): Eval<JVal> {
  const { target, receiver: receiverIndex, args: argIndexes } = payload;
  switch (target.tag) {
    case JuelCallTag.Other:
      return unsupported("expression.juel.method");
    case JuelCallTag.Listed: {
      if (!juelMethodCounts[target.method].includes(argIndexes.length)) return unsupported("expression.juel.method");
      const receiver = sub(receiverIndex);
      if (!receiver.ok) return receiver;
      if (isNull(receiver.value)) return fail("juel.propertyNotFound");
      const args = argumentValues(argIndexes, sub);
      return args.ok ? applyMethod(target.method, receiver.value, args.value) : stopped(args);
    }
    case JuelCallTag.Date: {
      if (juelDateArguments(target.method) !== argIndexes.length) return unsupported("expression.juel.method");
      const receiver = sub(receiverIndex);
      if (!receiver.ok) return receiver;
      const args = argumentValues(argIndexes, sub);
      return args.ok ? dateMethod(target.method, receiver.value, args.value) : stopped(args);
    }
  }
  return assertNever(target);
}

// dynamic-only(capacity CIB-LIM-0010): the receiver's class has a method of that name the kernel does not model (a scalar carrier's `equals`,
// the writing `Map.replace`), or an argument kind is outside the listed parameter's; either is the run's data.
const wrongReceiver = <T>(): Eval<T> => unsupported("juel.methodReceiver");
// dynamic-only(capacity CIB-LIM-0010): an argument kind outside the listed parameter's is the run's data.
const wrongArgument = <T>(): Eval<T> => unsupported("juel.methodArgument");

/**
 * A listed method the receiver's class lacks: no String, List or Map carrier CIB hands JUEL (CIB-CFG-0009) declares it,
 * so the call throws `MethodNotFoundException` (`AstMethod.java:91-93`), an `ELException`.
 */
const missingMethod = <T>(): Eval<T> => fail(elError);

function applyMethod(method: JuelMethod, receiver: JVal, args: readonly JVal[]): Eval<JVal> {
  const first = args[0] ?? nullValue;
  switch (receiver.tag) {
    case JValTag.String:
      return stringMethod(method, receiver.value, args);
    case JValTag.List:
      return listMethod(method, receiver, first);
    case JValTag.Map:
      return mapMethod(method, receiver, first);
    case JValTag.Null:
    case JValTag.Bool:
    case JValTag.Int:
    case JValTag.Decimal:
    case JValTag.Double:
    case JValTag.Date:
      return wrongReceiver();
  }
  return assertNever(receiver);
}

/** The unit a step of a `dateTime()` chain adds and its direction; `null` for `toDate`, which ends the chain. */
function dateStep(method: JuelDateMethod): readonly [MomentUnit, bigint] | null {
  switch (method) {
    case JuelDateMethod.PlusYears: return [MomentUnit.Years, 1n];
    case JuelDateMethod.PlusMonths: return [MomentUnit.Months, 1n];
    case JuelDateMethod.PlusWeeks: return [MomentUnit.Weeks, 1n];
    case JuelDateMethod.PlusDays: return [MomentUnit.Days, 1n];
    case JuelDateMethod.PlusHours: return [MomentUnit.Hours, 1n];
    case JuelDateMethod.PlusMinutes: return [MomentUnit.Minutes, 1n];
    case JuelDateMethod.PlusSeconds: return [MomentUnit.Seconds, 1n];
    case JuelDateMethod.PlusMillis: return [MomentUnit.Millis, 1n];
    case JuelDateMethod.MinusYears: return [MomentUnit.Years, -1n];
    case JuelDateMethod.MinusMonths: return [MomentUnit.Months, -1n];
    case JuelDateMethod.MinusWeeks: return [MomentUnit.Weeks, -1n];
    case JuelDateMethod.MinusDays: return [MomentUnit.Days, -1n];
    case JuelDateMethod.MinusHours: return [MomentUnit.Hours, -1n];
    case JuelDateMethod.MinusMinutes: return [MomentUnit.Minutes, -1n];
    case JuelDateMethod.MinusSeconds: return [MomentUnit.Seconds, -1n];
    case JuelDateMethod.MinusMillis: return [MomentUnit.Millis, -1n];
    case JuelDateMethod.ToDate: return null;
  }
  return assertNever(method);
}

/** How many units a step takes: an Integer of any class within `int`, as Joda's methods declare it. */
function dateCount(value: JVal | undefined): Eval<bigint> {
  // dynamic-only(interpretation CIB-LIM-0211): a count that is none is the run's data, a literal's `expression.juel.dateCount`.
  const refused: Eval<bigint> = unsupported("juel.dateCount");
  if (value === undefined) return refused;
  switch (value.tag) {
    case JValTag.Int:
      return withinJavaInt(value.value) ? ok(value.value) : refused;
    case JValTag.Null:
    case JValTag.Bool:
    case JValTag.Decimal:
    case JValTag.Double:
    case JValTag.Date:
    case JValTag.String:
    case JValTag.List:
    case JValTag.Map:
      return refused;
  }
  return assertNever(value);
}

/** An instant the kernel counts with, within the years 1 to 9999. */
function dateResult(epochMs: bigint | null): Eval<JVal> {
  // dynamic-only(capacity CIB-LIM-0211): the instant depends on the clock and the run's data.
  return epochMs === null ? unsupported("juel.dateRange") : ok(date(epochMs));
}

/** The instant a chain has reached, as every site that takes a Date reads it (`asMoment`). */
function instantOf(receiver: JVal): bigint | null {
  const value = siteValue(receiver);
  const moment = value === null ? null : asMoment(value);
  if (moment === null || !moment.ok) return null;
  switch (moment.value.tag) {
    case MomentViewTag.Instant:
      return moment.value.epochMs;
    case MomentViewTag.Text:
    case MomentViewTag.Null:
    case MomentViewTag.Other:
      return null;
  }
  return assertNever(moment.value);
}

/** A call of a `dateTime()` chain on the instant it has reached. */
function dateMethod(method: JuelDateMethod, receiver: JVal, args: readonly JVal[]): Eval<JVal> {
  const epochMs = instantOf(receiver);
  if (epochMs === null) return unsupported("expression.juel.method");
  const step = dateStep(method);
  if (step === null) return ok(receiver);
  const count = dateCount(args[0]);
  return count.ok ? dateResult(stepMoment(epochMs, step[0], step[1] * count.value)) : stopped(count);
}

function textArgument(value: JVal | undefined): string | null {
  if (value === undefined) return null;
  switch (value.tag) {
    case JValTag.String:
      return value.value;
    case JValTag.Null:
    case JValTag.Bool:
    case JValTag.Int:
    case JValTag.Decimal:
    case JValTag.Double:
    case JValTag.Date:
    case JValTag.List:
    case JValTag.Map:
      return null;
  }
  return assertNever(value);
}

function intArgument(value: JVal | undefined): number | null {
  if (value === undefined) return null;
  switch (value.tag) {
    case JValTag.Int:
      return Number(BigInt.asIntN(32, value.value));
    case JValTag.Double:
      return intOfDouble(value.bits);
    case JValTag.Null:
    case JValTag.Bool:
    case JValTag.Decimal:
    case JValTag.Date:
    case JValTag.String:
    case JValTag.List:
    case JValTag.Map:
      return null;
  }
  return assertNever(value);
}

/** A String a cut or insertion produced, unless it split a surrogate pair. */
function whole(value: string): Eval<JVal> {
  // dynamic-only(extension CIB-LIM-0010): a cut inside a surrogate pair depends on the run's data.
  return value.isWellFormed() ? ok(text(value)) : unsupported("juel.surrogateSplit");
}

/** A method whose one argument must be a String. */
function withText(argument: JVal | undefined, rule: (argument: string) => JVal): Eval<JVal> {
  const value = textArgument(argument);
  return value === null ? wrongArgument() : ok(rule(value));
}

/** `toUpperCase` or `toLowerCase`, whose `mapping` holds only for ASCII text, which it never lengthens. */
function asciiCase(receiver: string, mapping: (value: string) => string): Eval<JVal> {
  // dynamic-only(extension CIB-LIM-0010): Java maps a non-ASCII character by the JVM's default locale.
  return isAscii(receiver) ? ok(text(mapping(receiver))) : unsupported("juel.nonAsciiText");
}

function stringMethod(method: JuelMethod, receiver: string, args: readonly JVal[]): Eval<JVal> {
  const first = args[0];
  const second = args[1];
  switch (method) {
    case JuelMethod.Length:
      return ok(integer(receiver.length));
    case JuelMethod.IsEmpty:
      return ok(bool(receiver.length === 0));
    case JuelMethod.Equals:
      return ok(bool(textArgument(first) === receiver));
    case JuelMethod.Contains:
      return withText(first, (argument) => bool(firstIndex(argument, receiver) >= 0));
    case JuelMethod.StartsWith:
      return withText(first, (argument) => bool(receiver.startsWith(argument)));
    case JuelMethod.EndsWith:
      return withText(first, (argument) => bool(receiver.endsWith(argument)));
    case JuelMethod.IndexOf:
      return withText(first, (argument) => integer(firstIndex(argument, receiver)));
    case JuelMethod.LastIndexOf:
      return withText(first, (argument) => integer(lastIndex(argument, receiver)));
    case JuelMethod.Concat: {
      const suffix = textArgument(first);
      if (suffix === null) return wrongArgument();
      const joined = joinText(receiver, suffix);
      return joined.ok ? ok(text(joined.value)) : stopped(joined);
    }
    case JuelMethod.Substring: {
      const begin = intArgument(first);
      const end = args.length === 1 ? receiver.length : intArgument(second);
      if (begin === null || end === null) return wrongArgument();
      // `StringIndexOutOfBoundsException` (`String.substring`).
      if (begin < 0 || end > receiver.length || begin > end) return fail(elError);
      return whole(receiver.slice(begin, end));
    }
    case JuelMethod.ToUpperCase:
      return asciiCase(receiver, (value) => value.toUpperCase());
    case JuelMethod.ToLowerCase:
      return asciiCase(receiver, (value) => value.toLowerCase());
    case JuelMethod.Trim:
      return ok(text(javaTrim(receiver)));
    case JuelMethod.Replace: {
      const target = textArgument(first);
      const replacement = textArgument(second);
      if (target === null || replacement === null) return wrongArgument();
      return computedText(receiver.length + matchCount(target, receiver) * (replacement.length - target.length),
        () => whole(replaceUnits(target, replacement, receiver)));
    }
    case JuelMethod.Size:
    case JuelMethod.Get:
    case JuelMethod.ContainsKey:
    case JuelMethod.ContainsValue:
      return missingMethod();
  }
  return assertNever(method);
}

function listMethod(method: JuelMethod, receiver: JVal & { readonly tag: JValTag.List }, argument: JVal): Eval<JVal> {
  const items = receiver.items;
  const found = (order: readonly number[]): Eval<JVal> => {
    for (const index of order) {
      const answer = decided(javaEquals(argument, receiver.items[index] as Value));
      if (!answer.ok) return stopped(answer);
      if (answer.value) return ok(integer(index));
    }
    return ok(integer(-1));
  };
  switch (method) {
    case JuelMethod.IsEmpty:
      return ok(bool(items.length === 0));
    case JuelMethod.Size:
      return ok(integer(items.length));
    case JuelMethod.Equals: {
      const answer = decided(javaEquals(argument, { tag: ValueTag.List, items: receiver.items }));
      return answer.ok ? ok(bool(answer.value)) : stopped(answer);
    }
    case JuelMethod.Contains: {
      const answer = decided(some(receiver.items.map((item) => javaEquals(argument, item))));
      return answer.ok ? ok(bool(answer.value)) : stopped(answer);
    }
    case JuelMethod.IndexOf:
      return found(items.map((_, index) => index));
    case JuelMethod.LastIndexOf:
      return found(items.map((_, index) => items.length - 1 - index));
    case JuelMethod.Get: {
      const index = intArgument(argument);
      if (index === null) return wrongArgument();
      const item = items[index];
      // `IndexOutOfBoundsException` (`List.get`).
      return index < 0 || item === undefined ? fail(elError) : fromValue(item);
    }
    case JuelMethod.Length:
    case JuelMethod.StartsWith:
    case JuelMethod.EndsWith:
    case JuelMethod.Substring:
    case JuelMethod.ToUpperCase:
    case JuelMethod.ToLowerCase:
    case JuelMethod.Trim:
    case JuelMethod.Concat:
    case JuelMethod.Replace:
    case JuelMethod.ContainsKey:
    case JuelMethod.ContainsValue:
      return missingMethod();
  }
  return assertNever(method);
}

function mapMethod(method: JuelMethod, receiver: JVal & { readonly tag: JValTag.Map }, argument: JVal): Eval<JVal> {
  switch (method) {
    case JuelMethod.IsEmpty:
      return ok(bool(receiver.entries.length === 0));
    case JuelMethod.Size:
      return ok(integer(receiver.entries.length));
    case JuelMethod.Equals: {
      const answer = decided(javaEquals(argument, { tag: ValueTag.Map, entries: receiver.entries }));
      return answer.ok ? ok(bool(answer.value)) : stopped(answer);
    }
    case JuelMethod.Get: {
      const key = textArgument(argument);
      if (key === null) return wrongArgument();
      const entry = receiver.entries.find(([name]) => name === key);
      return entry === undefined ? ok(nullValue) : fromValue(entry[1]);
    }
    case JuelMethod.ContainsKey:
      return withText(argument, (key) => bool(receiver.entries.some(([name]) => name === key)));
    case JuelMethod.ContainsValue: {
      const answer = decided(some(receiver.entries.map(([, value]) => javaEquals(argument, value))));
      return answer.ok ? ok(bool(answer.value)) : stopped(answer);
    }
    case JuelMethod.Length:
    case JuelMethod.Contains:
    case JuelMethod.StartsWith:
    case JuelMethod.EndsWith:
    case JuelMethod.IndexOf:
    case JuelMethod.LastIndexOf:
    case JuelMethod.Substring:
    case JuelMethod.ToUpperCase:
    case JuelMethod.ToLowerCase:
    case JuelMethod.Trim:
    case JuelMethod.Concat:
      return missingMethod();
    case JuelMethod.Replace:
      return wrongReceiver();
  }
  return assertNever(method);
}
