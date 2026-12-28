/**
 * The Core JUEL evaluator (`feature/data/juel.ts`) against the rules of the expression semantics
 * (docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#evaluation): each row builds one node table in the IL's wire form,
 * evaluates it through the registry's `evaluate` against named wire bindings (`kernelRun --batch`'s `evaluate`, which
 * the Lean kernel answers too), and expects a value, a failure code or an `unsupported` code. The
 * oracle is the pinned `cibseven-juel` source cited per rule in the semantics; the retained CIB evidence checks the
 * same rules end to end.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { evaluate } from "./lean-paired.ts";

type Node = Record<string, unknown> | string;
/** A value in the scenario contract's `variableValue` wire form. */
type Value = Readonly<Record<string, unknown>>;

/** A post-order node table in the IL's wire form: each builder appends one node and returns its index. */
class Table {
  readonly nodes: Node[] = [];
  private add(node: Node): number {
    this.nodes.push(node);
    return this.nodes.length - 1;
  }
  text = (value: string): number => this.add({ text: { value } });
  composite = (...parts: number[]): number => this.add({ composite: { parts } });
  nil = (): number => this.add("null");
  bool = (value: boolean): number => this.add({ bool: { value } });
  int = (digits: string): number => this.add({ integer: { digits } });
  float = (lexeme: string): number => this.add({ float: { lexeme } });
  str = (value: string): number => this.add({ stringLiteral: { value } });
  id = (name: string): number => this.add({ identifier: { name } });
  fn = (name: string, ...args: number[]): number => this.add({ function: { payload: { qualifier: null, name, args } } });
  dot = (base: number, property: string): number => this.add({ dot: { base, property } });
  at = (base: number, property: number): number => this.add({ bracket: { base, property } });
  /** A call of a listed method, which the wire names by its Java name. */
  call = (receiver: number, method: string, ...args: number[]): number =>
    this.add({ call: { payload: { receiver, target: method, args } } });
  /** A call of a method the list does not name, which decodes as `other`. */
  other = (receiver: number, name: string, ...args: number[]): number =>
    this.add({ call: { payload: { receiver, target: name, args } } });
  computed = (receiver: number, name: number): number => this.add({ computedCall: { payload: { receiver, name, args: [] } } });
  un = (op: string, operand: number): number => this.add({ unary: { op, operand } });
  bin = (op: string, left: number, right: number): number => this.add({ binary: { payload: { op, left, right } } });
  choice = (condition: number, whenTrue: number, whenFalse: number): number =>
    this.add({ choice: { payload: { condition, whenTrue, whenFalse } } });
}

const int = (value: number): Value => ({ kind: "integer", value });
/** An Integer of a named Java class: an input naming it, or a result keeping the class the evaluation computed. */
const classed = (value: number, carrier: string): Value => ({ kind: "integer", value, carrier });
const str = (value: string): Value => ({ kind: "string", value });
const bool = (value: boolean): Value => ({ kind: "boolean", value });
const nil: Value = { kind: "null" };
const decimal = (coefficient: bigint, scale: number): Value => ({ kind: "decimal", coefficient: String(coefficient), scale });
const list = (...items: Value[]): Value => ({ kind: "list", value: items });
// The wire contract orders a binding list's names (#152); ASCII names order alike by code unit and by scalar.
const byName = (a: readonly [string, Value], b: readonly [string, Value]): number => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0);
const map = (...entries: [string, Value][]): Value => ({ kind: "map", value: entries.sort(byName).map(([name, value]) => ({ name, value })) });

type Expected = Readonly<{ value: Value }> | Readonly<{ failure: string }> | Readonly<{ unsupported: string }>;
type Row = Readonly<{ name: string; build: (t: Table) => unknown; variables?: [string, Value][]; expect: Expected }>;

/** `node` as text behind `v=`, since the domain takes no Double as a result. */
const shown = (t: Table, node: number): number => t.composite(t.text("v="), node);
const double = (bits: bigint): Value => ({ kind: "double", bits: String(bits) });
const [nanBits, onePointFive] = [0x7ff8000000000000n, 0x3ff8000000000000n];

/** The longest text the domain stores. */
const page = "a".repeat(1024);
/** The longest a computed text may be, 32,768 units: 330 in each of the 99 places between 98. */
const longest = (t: Table): number => t.call(t.str("a".repeat(98)), "replace", t.str(""), t.str("a".repeat(330)));
/** `longest` with `b` for its first letter. */
const marked = (t: Table): number => t.call(t.str("b"), "concat", t.call(longest(t), "substring", t.int("1")));
/** 16,730 code units, of which 16,632 make 8,316 letters outside the basic plane. */
const faces = (t: Table): number => t.call(t.str("a".repeat(98)), "replace", t.str(""), t.str("\u{1F600}".repeat(84)));
const tooLong: Expected = { unsupported: "juel.textCapacity" };
const tooManyDigits: Expected = { unsupported: "juel.decimalRange" };
/** The greatest whole number of 4,096 digits. */
const nines = "9".repeat(4096);
/** A number of 4,097 digits before its exponent. */
const longOne = `1.${"0".repeat(4096)}`;

const bindings = (entries: readonly (readonly [string, Value])[]): unknown[] => [...entries].sort(byName).map(([name, value]) => ({ name, value }));

const context: [string, Value][] = [
  ["a", int(7)], ["b", int(3)], ["s", str("7")], ["t", str("true")], ["word", str("abc")], ["blank", str("")],
  ["leastInt", int(-2147483648)], ["leastShort", int(-32768)], ["leastInteger", classed(-2147483648, "integer")],
  ["nothing", nil], ["flag", bool(true)], ["price", decimal(15n, 1)], ["numbers", list(int(3), int(5))],
  ["texts", list(str("x"), str("y"))], ["order", map(["id", str("A-1")], ["lines", list(map(["sku", str("S")]))])],
  ["emoji", str("a\u{1F600}b")], ["big", int(9007199254740991)], ["debt", classed(-5, "integer")],
  ["longs", list(classed(3, "long"), classed(5, "long"))], ["ints", list(classed(3, "integer"))], ["shorts", list(classed(3, "short"))],
  ["ratio", double(onePointFive)], ["tenth", decimal(1n, 1)], ["one", decimal(1n, 0)], ["nan", double(nanBits)],
  ["doubles", list(double(0n), double(nanBits), double(onePointFive))], ["nested", list(list(double(onePointFive)))], ["inner", list(double(onePointFive))],
  ["prices", list(decimal(15n, 1))], ["doubleMap", map(["k", double(onePointFive)])],
  ["mixed", list(classed(3, "long"), int(5))], ["longMap", map(["k", classed(3, "long")])],
];

const rows: readonly Row[] = [
  // Literals, text and composites (Scanner, AstComposite; EL §1.2.3)
  { name: "text alone", build: (t) => t.text("hello"), expect: { value: str("hello") } },
  { name: "composite renders each part as text", build: (t) => t.composite(t.text("n="), t.id("a"), t.text("/"), t.nil()), expect: { value: str("n=7/") } },
  { name: "composite renders a Decimal by BigDecimal.toString", build: (t) => t.composite(t.text(""), t.id("price")), expect: { value: str("1.5") } },
  { name: "integer literal", build: (t) => t.int("42"), expect: { value: classed(42, "long") } },
  { name: "a floating literal is a Double", build: (t) => shown(t, t.float("1.50")), expect: { value: str("v=1.5") } },
  { name: "a floating literal of 4,097 digits", build: (t) => t.float(longOne), expect: { unsupported: "expression.juel.floatLiteral" } },
  { name: "malformed floating lexeme", build: (t) => t.float("1.5x"), expect: { unsupported: "expression.juel.malformed" } },
  { name: "a Double is a result", build: (t) => t.float("1.5"), expect: { value: double(onePointFive) } },
  { name: "a quotient of Integers is a Double, whole or not", build: (t) => t.bin("div", t.int("6"), t.int("4")), expect: { value: double(onePointFive) } },
  { name: "a NaN is a result", build: (t) => t.bin("div", t.int("0"), t.int("0")), expect: { value: double(nanBits) } },
  { name: "negative zero is no result the domain takes", build: (t) => t.un("neg", t.float("0.0")), expect: { unsupported: "juel.resultOutsideDomain" } },
  { name: "0 minus zero is zero, the way around negative zero", build: (t) => t.bin("sub", t.int("0"), t.float("0.0")), expect: { value: double(0n) } },
  { name: "malformed integer lexeme", build: (t) => t.int("9223372036854775808"), expect: { unsupported: "expression.juel.malformed" } },
  // Arithmetic (NumberOperations; EL §1.7)
  { name: "Integer arithmetic and precedence", build: (t) => t.bin("add", t.id("a"), t.bin("mul", t.id("b"), t.int("2"))), expect: { value: classed(13, "long") } },
  { name: "numeric text in arithmetic", build: (t) => t.bin("add", t.id("s"), t.int("1")), expect: { value: classed(8, "long") } },
  { name: "both null add to zero", build: (t) => t.bin("add", t.nil(), t.nil()), expect: { value: classed(0, "long") } },
  { name: "null as zero", build: (t) => t.bin("add", t.id("nothing"), t.int("1")), expect: { value: classed(1, "long") } },
  { name: "text with e that is no Double fails", build: (t) => t.bin("add", t.str("hello"), t.int("1")), expect: { failure: "juel.error" } },
  { name: "text in floating notation adds as a Double", build: (t) => shown(t, t.bin("add", t.str("1.5"), t.int("1"))), expect: { value: str("v=2.5") } },
  { name: "a sum that is a Double compares as one", build: (t) => t.bin("gt", t.bin("add", t.str("1.5"), t.int("1")), t.int("2")), expect: { value: bool(true) } },
  // `Double.valueOf` takes a type suffix only after a numeral, never after NaN or Infinity (`FloatingDecimal.readJavaFormatString`)
  { name: "NaN text is a Double", build: (t) => shown(t, t.bin("add", t.str("1.5"), t.str("NaN"))), expect: { value: str("v=NaN") } },
  { name: "suffixed numeral text is a Double", build: (t) => shown(t, t.bin("add", t.str("1.5"), t.str("-2d"))), expect: { value: str("v=-0.5") } },
  { name: "NaN with a suffix is no Double", build: (t) => t.bin("add", t.str("1.5"), t.str("NaNd")), expect: { failure: "juel.error" } },
  { name: "Infinity with a suffix is no Double", build: (t) => t.bin("add", t.str("1.5"), t.str("-Infinityf")), expect: { failure: "juel.error" } },
  { name: "text without e that is no number fails", build: (t) => t.bin("add", t.str("abc"), t.int("1")), expect: { failure: "juel.error" } },
  { name: "Boolean in arithmetic fails", build: (t) => t.bin("add", t.id("flag"), t.int("1")), expect: { failure: "juel.error" } },
  { name: "Long wraps at 2^63", build: (t) => t.bin("lt", t.bin("add", t.int("9223372036854775807"), t.int("1")), t.int("0")), expect: { value: bool(true) } },
  { name: "modulo keeps the dividend's sign", build: (t) => t.bin("mod", t.un("neg", t.id("a")), t.id("b")), expect: { value: classed(-1, "long") } },
  { name: "modulo by zero is an arithmetic failure", build: (t) => t.bin("mod", t.id("a"), t.int("0")), expect: { failure: "juel.arithmetic" } },
  { name: "two Integers divide as Doubles", build: (t) => shown(t, t.bin("div", t.id("a"), t.int("2"))), expect: { value: str("v=3.5") } },
  { name: "an exact quotient is a Double too", build: (t) => shown(t, t.bin("div", t.int("4"), t.int("2"))), expect: { value: str("v=2.0") } },
  { name: "two nulls divide to a Long zero", build: (t) => t.bin("div", t.nil(), t.nil()), expect: { value: classed(0, "long") } },
  { name: "a null divides as zero", build: (t) => shown(t, t.bin("div", t.id("nothing"), t.int("2"))), expect: { value: str("v=0.0") } },
  { name: "an Integer by zero is an infinity", build: (t) => shown(t, t.bin("div", t.un("neg", t.int("1")), t.int("0"))), expect: { value: str("v=-Infinity") } },
  { name: "zero by zero is a NaN", build: (t) => shown(t, t.bin("div", t.int("0"), t.int("0"))), expect: { value: str("v=NaN") } },
  { name: "a Boolean cannot be divided", build: (t) => t.bin("div", t.id("flag"), t.int("2")), expect: { failure: "juel.error" } },
  // `NumberOperations.div`, `BigDecimal.divide(divisor, HALF_UP)`: the dividend's scale.
  { name: "a Decimal quotient keeps the dividend's scale", build: (t) => shown(t, t.bin("div", t.bin("mul", t.id("one"), t.str("1.00")), t.int("3"))), expect: { value: str("v=0.33") } },
  { name: "a half is rounded away from zero", build: (t) => shown(t, t.bin("div", t.un("neg", t.id("one")), t.int("2"))), expect: { value: str("v=-1") } },
  { name: "less than a half is dropped", build: (t) => shown(t, t.bin("div", t.un("neg", t.id("one")), t.int("3"))), expect: { value: str("v=0") } },
  { name: "a Double dividend has the scale of its exact value", build: (t) => shown(t, t.bin("div", t.float("1.0"), t.bin("mul", t.id("one"), t.int("2")))), expect: { value: str("v=1") } },
  { name: "a divisor below one", build: (t) => shown(t, t.bin("div", t.id("one"), t.id("tenth"))), expect: { value: str("v=10") } },
  { name: "a divisor of negative scale", build: (t) => shown(t, t.bin("div", t.bin("mul", t.id("one"), t.int("250")), t.bin("mul", t.id("one"), t.str("1e2")))), expect: { value: str("v=3") } },
  { name: "a Decimal by zero is an arithmetic failure", build: (t) => t.bin("div", t.id("one"), t.int("0")), expect: { failure: "juel.arithmetic" } },
  // Doubles
  { name: "a stored Double plus an Integer", build: (t) => shown(t, t.bin("add", t.id("ratio"), t.int("1"))), expect: { value: str("v=2.5") } },
  { name: "a Double difference", build: (t) => shown(t, t.bin("sub", t.int("1"), t.id("ratio"))), expect: { value: str("v=-0.5") } },
  { name: "an Integer times one is a Double", build: (t) => shown(t, t.bin("mul", t.id("a"), t.float("1.0"))), expect: { value: str("v=7.0") } },
  { name: "an Integer beyond 2^53 is rounded", build: (t) => shown(t, t.bin("mul", t.int("9007199254740993"), t.float("1.0"))), expect: { value: str("v=9.007199254740992E15") } },
  { name: "a Double remainder keeps the dividend's sign", build: (t) => shown(t, t.bin("mod", t.un("neg", t.float("7.5")), t.int("2"))), expect: { value: str("v=-1.5") } },
  { name: "a Double remainder by zero is a NaN", build: (t) => shown(t, t.bin("mod", t.float("7.0"), t.int("0"))), expect: { value: str("v=NaN") } },
  { name: "an expression computes with a negative zero", build: (t) => shown(t, t.un("neg", t.float("0.0"))), expect: { value: str("v=-0.0") } },
  { name: "a negative zero plus zero is zero", build: (t) => shown(t, t.bin("add", t.un("neg", t.float("0.0")), t.int("0"))), expect: { value: str("v=0.0") } },
  { name: "a text in floating notation is negated as a Double", build: (t) => shown(t, t.un("neg", t.str("1.5"))), expect: { value: str("v=-1.5") } },
  { name: "a text without a point is negated as a Long", build: (t) => shown(t, t.un("neg", t.str("15"))), expect: { value: str("v=-15") } },
  { name: "a Double fails as a Boolean", build: (t) => t.un("not", t.id("ratio")), expect: { failure: "juel.error" } },
  { name: "a Double is not empty", build: (t) => t.un("empty", t.float("0.0")), expect: { value: bool(false) } },
  // A Double beside a Decimal counts with its exact value (`new BigDecimal(double)`).
  { name: "a Decimal differs from the Double nearest to it", build: (t) => t.bin("eq", t.id("tenth"), t.float("0.1")), expect: { value: bool(false) } },
  { name: "and is below it", build: (t) => t.bin("lt", t.id("tenth"), t.float("0.1")), expect: { value: bool(true) } },
  { name: "a Decimal equals its text", build: (t) => t.bin("eq", t.id("tenth"), t.str("0.1")), expect: { value: bool(true) } },
  { name: "the exact sum of a Decimal and a Double", build: (t) => shown(t, t.bin("add", t.id("tenth"), t.float("0.1"))), expect: { value: str("v=0.2000000000000000055511151231257827021181583404541015625") } },
  { name: "a negative zero beside a Decimal is zero", build: (t) => shown(t, t.bin("mul", t.id("tenth"), t.un("neg", t.float("0.0")))), expect: { value: str("v=0.0") } },
  { name: "an infinity beside a Decimal fails", build: (t) => t.bin("add", t.id("price"), t.bin("div", t.int("1"), t.int("0"))), expect: { failure: "juel.error" } },
  { name: "a NaN beside a Decimal fails", build: (t) => t.bin("lt", t.id("nan"), t.id("price")), expect: { failure: "juel.error" } },
  { name: "an Integer beyond 2^53 beside a Decimal is rounded first", build: (t) => t.bin("gt", t.bin("add", t.id("price"), t.int("9007199254740993")), t.bin("add", t.id("tenth"), t.int("9007199254740993"))), expect: { value: bool(true) } },
  { name: "to the nearest Double", build: (t) => t.bin("eq", t.bin("mul", t.id("one"), t.int("9007199254740993")), t.str("9007199254740992")), expect: { value: bool(true) } },
  { name: "a difference below zero is a negative Long", build: (t) => t.bin("sub", t.id("b"), t.id("a")), expect: { value: classed(-4, "long") } },
  { name: "a stored negative Integer keeps its class", build: (t) => t.id("debt"), expect: { value: classed(-5, "integer") } },
  { name: "a negative Integer renders with its sign", build: (t) => t.composite(t.text("n="), t.id("debt")), expect: { value: str("n=-5") } },
  { name: "negating the least int needs its class", build: (t) => t.un("neg", t.id("leastInt")), expect: { unsupported: "juel.integerCarrier" } },
  { name: "negating the least short needs its class", build: (t) => t.un("neg", t.id("leastShort")), expect: { unsupported: "juel.integerCarrier" } },
  { name: "the least Integer negates to itself", build: (t) => t.un("neg", t.id("leastInteger")), expect: { value: classed(-2147483648, "integer") } },
  { name: "the least Integer is in the domain", build: (t) => t.un("neg", t.id("big")), expect: { value: int(-9007199254740991) } },
  { name: "an Integer below −(2^53-1) is outside the domain", build: (t) => t.bin("sub", t.un("neg", t.id("big")), t.int("1")), expect: { unsupported: "juel.resultOutsideDomain" } },
  { name: "an Integer beyond 2^53-1 is outside the domain", build: (t) => t.bin("add", t.id("big"), t.int("1")), expect: { unsupported: "juel.resultOutsideDomain" } },
  // Decimals
  { name: "Decimal plus Integer", build: (t) => t.bin("add", t.id("price"), t.int("1")), expect: { value: decimal(25n, 1) } },
  { name: "Decimal times Integer is non-canonical", build: (t) => t.bin("mul", t.id("price"), t.int("2")), expect: { unsupported: "juel.resultOutsideDomain" } },
  { name: "Decimal equality is scale-sensitive", build: (t) => t.bin("eq", t.bin("mul", t.id("price"), t.int("2")), t.int("3")), expect: { value: bool(false) } },
  { name: "Decimal ordering is by value", build: (t) => t.bin("gt", t.bin("mul", t.id("price"), t.int("2")), t.int("2")), expect: { value: bool(true) } },
  { name: "Decimal modulo is a Double", build: (t) => shown(t, t.bin("mod", t.id("price"), t.int("1"))), expect: { value: str("v=0.5") } },
  { name: "Decimal against exponent text", build: (t) => t.bin("eq", t.id("price"), t.str("15e-1")), expect: { value: bool(true) } },
  // The capacity of a number read from a text, 4,096 digits as written (CIB-LIM-0209), decided before the text is converted.
  { name: "Decimal against a text of 4,096 digits", build: (t) => t.bin("lt", t.id("price"), t.str("9".repeat(4096))), expect: { value: bool(true) } },
  { name: "Decimal against a text of 4,097 digits", build: (t) => t.bin("lt", t.id("price"), t.str("9".repeat(4097))), expect: tooManyDigits },
  { name: "leading zeros count as digits", build: (t) => t.bin("lt", t.str("0".repeat(4096) + "1"), t.id("price")), expect: tooManyDigits },
  { name: "a fraction's trailing zeros count as digits", build: (t) => t.bin("add", t.id("price"), t.str("1." + "0".repeat(4096))), expect: tooManyDigits },
  { name: "a sign, a point and an exponent are no digits", build: (t) => t.bin("gt", t.id("price"), t.str(`-${"9".repeat(4000)}.${"0".repeat(96)}e-4000`)), expect: { value: bool(true) } },
  { name: "a text of 4,097 digits before another letter is no number", build: (t) => t.bin("lt", t.id("price"), t.str("9".repeat(4097) + "x")), expect: { failure: "juel.error" } },
  // The capacity of a computed Decimal, 4,096 digits and a scale within 4,096 (CIB-LIM-0209), decided on each node's result.
  { name: "a difference of 4,096 digits", build: (t) => t.bin("gt", t.bin("sub", t.str(nines), t.id("one")), t.id("price")), expect: { value: bool(true) } },
  { name: "a sum of 4,097 digits", build: (t) => t.bin("gt", t.bin("add", t.str(nines), t.id("one")), t.id("price")), expect: tooManyDigits },
  { name: "a negative sum of 4,097 digits", build: (t) => t.bin("lt", t.bin("sub", t.str(`-${nines}`), t.id("one")), t.id("price")), expect: tooManyDigits },
  { name: "a product of 4,096 digits", build: (t) => t.bin("gt", t.bin("mul", t.bin("mul", t.id("one"), t.str("9".repeat(2048))), t.str("9".repeat(2048))), t.id("price")), expect: { value: bool(true) } },
  { name: "a product of 4,097 digits", build: (t) => t.bin("gt", t.bin("mul", t.bin("mul", t.id("one"), t.str("9".repeat(2048))), t.str("9".repeat(2049))), t.id("price")), expect: tooManyDigits },
  { name: "a product of scale 4,096", build: (t) => t.bin("lt", t.bin("mul", t.id("one"), t.str("1e-4096")), t.id("price")), expect: { value: bool(true) } },
  { name: "a product of scale 4,097", build: (t) => t.bin("lt", t.bin("mul", t.id("tenth"), t.str("1e-4096")), t.id("price")), expect: tooManyDigits },
  { name: "a product of scale -4,096", build: (t) => t.bin("gt", t.bin("mul", t.id("one"), t.str("1e4096")), t.id("price")), expect: { value: bool(true) } },
  { name: "a product of scale -4,097", build: (t) => t.bin("gt", t.bin("mul", t.bin("mul", t.id("one"), t.str("1e4096")), t.str("1e1")), t.id("price")), expect: tooManyDigits },
  { name: "a quotient of 4,096 digits", build: (t) => t.bin("gt", t.bin("div", t.id("one"), t.str("1e-4095")), t.id("price")), expect: { value: bool(true) } },
  { name: "a quotient of 4,097 digits", build: (t) => t.bin("gt", t.bin("div", t.id("one"), t.str("1e-4096")), t.id("price")), expect: tooManyDigits },
  { name: "a zero of scale 4,097", build: (t) => t.bin("eq", t.bin("mul", t.bin("mul", t.id("one"), t.str("0e-4096")), t.id("tenth")), t.id("price")), expect: tooManyDigits },
  { name: "a Decimal past the capacity ends the outer sum before its right operand is read", build: (t) => t.bin("add", t.bin("add", t.str(nines), t.id("one")), t.id("missing")), expect: tooManyDigits },
  { name: "a choice does not compute the branch it leaves", build: (t) => t.choice(t.id("flag"), t.int("1"), t.bin("add", t.str(nines), t.id("one"))), expect: { value: classed(1, "long") } },
  { name: "a division by zero fails before a quotient has digits", build: (t) => t.bin("div", t.str(nines), t.bin("sub", t.id("one"), t.id("one"))), expect: { failure: "juel.arithmetic" } },
  // The digits of an exponent are not counted: its value decides, after the grammar and the digits before it.
  { name: "zeros before an exponent's value do not count", build: (t) => t.bin("eq", t.id("price"), t.str(`15e-${"0".repeat(5000)}1`)), expect: { value: bool(true) } },
  { name: "an exponent of 20,000 digits is outside Java's scale", build: (t) => t.bin("lt", t.id("price"), t.str(`1e${"9".repeat(20_000)}`)), expect: { failure: "juel.error" } },
  { name: "a text of 4,097 digits without its exponent's digits is no number", build: (t) => t.bin("lt", t.id("price"), t.str(`${"9".repeat(4097)}e-`)), expect: { failure: "juel.error" } },
  { name: "a text of 4,097 digits is refused before its scale is", build: (t) => t.bin("lt", t.id("price"), t.str(`${"9".repeat(4097)}e99999999999`)), expect: tooManyDigits },
  { name: "a text of 4,096 digits outside Java's scale fails", build: (t) => t.bin("lt", t.id("price"), t.str(`${"9".repeat(4096)}e99999999999`)), expect: { failure: "juel.error" } },
  { name: "a text of 4,097 digits is still compared as a text", build: (t) => t.bin("eq", t.str("9".repeat(4097)), t.str("9".repeat(4097))), expect: { value: bool(true) } },
  // The same capacity where an operation reads the text as a Double.
  { name: "a text of 4,096 digits is read as a Double", build: (t) => shown(t, t.bin("add", t.str("1." + "3".repeat(4095)), t.int("1"))), expect: { value: str("v=2.333333333333333") } },
  { name: "a text of 4,097 digits is not read as a Double", build: (t) => t.bin("add", t.str("1." + "0".repeat(4096)), t.int("1")), expect: tooManyDigits },
  { name: "nor as the right operand", build: (t) => t.bin("mul", t.int("2"), t.str("0".repeat(4096) + ".5")), expect: tooManyDigits },
  { name: "a hexadecimal text of 4,096 digits is read as a Double", build: (t) => shown(t, t.bin("add", t.str(`0x${"f".repeat(4095)}.Ep-9`), t.int("1"))), expect: { value: str("v=Infinity") } },
  { name: "a hexadecimal text of 4,097 digits is not", build: (t) => t.bin("add", t.str(`0x${"f".repeat(4096)}.Ep-9`), t.int("1")), expect: tooManyDigits },
  { name: "blanks, a sign, an exponent and a suffix are no digits of a Double", build: (t) => shown(t, t.un("neg", t.str(` -${"9".repeat(4095)}.0e-4095d `))), expect: { value: str("v=1.0") } },
  { name: "a text of 4,098 digits before another letter is no Double", build: (t) => t.bin("add", t.str("1." + "0".repeat(4097) + "x"), t.int("1")), expect: { failure: "juel.error" } },
  { name: "a long left operand is refused before the right one is converted", build: (t) => t.bin("add", t.str(longOne), t.str("bad")), expect: tooManyDigits },
  { name: "a text that is no number fails before a long right operand is counted", build: (t) => t.bin("add", t.str("bad"), t.str(longOne)), expect: { failure: "juel.error" } },
  { name: "a long text that is no number fails as a Double", build: (t) => t.bin("add", t.str(`${longOne}x`), t.int("1")), expect: { failure: "juel.error" } },
  { name: "both operands are evaluated before a long text is counted", build: (t) => t.bin("add", t.str(longOne), t.id("missing")), expect: { failure: "unknown-variable" } },
  // With a Decimal on one side only the other operand is converted from a text, so no order of two conversions shows.
  { name: "a long text left of a Decimal is refused", build: (t) => t.bin("add", t.str(longOne), t.id("price")), expect: tooManyDigits },
  { name: "a text that is no number fails left of a Decimal", build: (t) => t.bin("add", t.str("bad"), t.id("price")), expect: { failure: "juel.error" } },
  { name: "a sum with a Decimal that is refused ends the outer one before its right operand is read", build: (t) => t.bin("add", t.bin("add", t.id("price"), t.str(longOne)), t.id("missing")), expect: tooManyDigits },
  { name: "a sum with a Decimal that fails ends the outer one before its long right operand is read", build: (t) => t.bin("add", t.bin("add", t.id("price"), t.str("bad")), t.str(longOne)), expect: { failure: "juel.error" } },
  { name: "an unknown right operand of a Decimal fails", build: (t) => t.bin("add", t.id("price"), t.id("missing")), expect: { failure: "unknown-variable" } },
  { name: "an exponent of 4,096 zeros has no digits of a Double's number", build: (t) => shown(t, t.bin("add", t.str(`1.0e${"0".repeat(4096)}`), t.int("1"))), expect: { value: str("v=2.0") } },
  { name: "an exponent of 20,000 digits is read as a Double", build: (t) => shown(t, t.bin("add", t.str(`1.0e-${"9".repeat(20_000)}`), t.int("1"))), expect: { value: str("v=1.0") } },
  // Relational and equality (BooleanOperations; EL §1.8)
  { name: "text order is by code unit", build: (t) => t.bin("lt", t.str("10"), t.str("9")), expect: { value: bool(true) } },
  { name: "Integer against text compares numbers", build: (t) => t.bin("lt", t.int("10"), t.str("9")), expect: { value: bool(false) } },
  { name: "both null are <=", build: (t) => t.bin("le", t.nil(), t.nil()), expect: { value: bool(true) } },
  { name: "one null is not <", build: (t) => t.bin("lt", t.nil(), t.int("1")), expect: { value: bool(false) } },
  { name: "Boolean against a List fails", build: (t) => t.bin("lt", t.id("flag"), t.id("numbers")), expect: { failure: "juel.error" } },
  { name: "two Lists cannot be ordered", build: (t) => t.bin("lt", t.id("numbers"), t.id("numbers")), expect: { unsupported: "juel.identity" } },
  { name: "Boolean against text", build: (t) => t.bin("eq", t.id("flag"), t.id("t")), expect: { value: bool(true) } },
  { name: "null equals empty text is false", build: (t) => t.bin("eq", t.id("nothing"), t.str("")), expect: { value: bool(false) } },
  { name: "List against text is collection text", build: (t) => t.bin("eq", t.id("texts"), t.str("x")), expect: { unsupported: "juel.collectionText" } },
  { name: "equal Lists of Strings", build: (t) => t.bin("eq", t.id("texts"), t.id("texts")), expect: { value: bool(true) } },
  { name: "Lists of Integers of unknown class", build: (t) => t.bin("eq", t.id("numbers"), t.id("numbers")), expect: { unsupported: "juel.integerCarrier" } },
  // Doubles: `==` is `Double.equals`, `<=` is "not greater" and `>=` "not less" (`BooleanOperations.java`)
  { name: "zero does not equal negative zero", build: (t) => t.bin("eq", t.float("0.0"), t.un("neg", t.float("0.0"))), expect: { value: bool(false) } },
  { name: "yet neither is less", build: (t) => t.bin("and", t.bin("ge", t.un("neg", t.float("0.0")), t.float("0.0")), t.bin("le", t.float("0.0"), t.un("neg", t.float("0.0")))), expect: { value: bool(true) } },
  { name: "a NaN equals a NaN", build: (t) => t.bin("eq", t.id("nan"), t.bin("div", t.int("0"), t.int("0"))), expect: { value: bool(true) } },
  { name: "a NaN is not less", build: (t) => t.bin("lt", t.id("nan"), t.int("1")), expect: { value: bool(false) } },
  { name: "nor greater", build: (t) => t.bin("gt", t.int("1"), t.id("nan")), expect: { value: bool(false) } },
  { name: "and so at most", build: (t) => t.bin("le", t.id("nan"), t.int("1")), expect: { value: bool(true) } },
  { name: "and at least", build: (t) => t.bin("ge", t.int("1"), t.id("nan")), expect: { value: bool(true) } },
  { name: "a null beside a NaN is false", build: (t) => t.bin("le", t.id("nan"), t.nil()), expect: { value: bool(false) } },
  { name: "an Integer equals its Double", build: (t) => t.bin("eq", t.int("1"), t.float("1.0")), expect: { value: bool(true) } },
  { name: "an Integer beyond 2^53 equals the Double it rounds to", build: (t) => t.bin("eq", t.int("9007199254740993"), t.float("9007199254740992.0")), expect: { value: bool(true) } },
  { name: "empty text equals zero", build: (t) => t.bin("eq", t.float("0.0"), t.str("")), expect: { value: bool(true) } },
  { name: "and not negative zero", build: (t) => t.bin("eq", t.str(""), t.un("neg", t.float("0.0"))), expect: { value: bool(false) } },
  { name: "the text NaN equals a NaN", build: (t) => t.bin("eq", t.str("NaN"), t.id("nan")), expect: { value: bool(true) } },
  { name: "a text beside a Double compares as a number", build: (t) => t.bin("lt", t.float("10.0"), t.str("9")), expect: { value: bool(false) } },
  { name: "a text that is no number fails beside a Double", build: (t) => t.bin("eq", t.id("word"), t.id("ratio")), expect: { failure: "juel.error" } },
  { name: "a Boolean fails beside a Double", build: (t) => t.bin("eq", t.id("ratio"), t.id("flag")), expect: { failure: "juel.error" } },
  { name: "a List fails beside a Double", build: (t) => t.bin("lt", t.id("doubles"), t.id("ratio")), expect: { failure: "juel.error" } },
  // Java `equals` in a collection: a Double equals only a Double of its bits.
  { name: "a List of Integers contains no Double", build: (t) => t.call(t.id("numbers"), "contains", t.float("3.0")), expect: { value: bool(false) } },
  { name: "a List of Doubles contains no Integer", build: (t) => t.call(t.id("doubles"), "contains", t.int("0")), expect: { value: bool(false) } },
  { name: "a List of Decimals contains no Double", build: (t) => t.call(t.id("prices"), "contains", t.float("1.5")), expect: { value: bool(false) } },
  { name: "a List holds a Double", build: (t) => t.call(t.id("doubles"), "indexOf", t.id("ratio")), expect: { value: classed(2, "integer") } },
  { name: "a List holds a NaN", build: (t) => t.call(t.id("doubles"), "indexOf", t.bin("div", t.int("0"), t.int("0"))), expect: { value: classed(1, "integer") } },
  { name: "a List with zero contains no negative zero", build: (t) => t.call(t.id("doubles"), "contains", t.un("neg", t.float("0.0"))), expect: { value: bool(false) } },
  { name: "a List contains an equal List of Doubles", build: (t) => t.call(t.id("nested"), "contains", t.id("inner")), expect: { value: bool(true) } },
  { name: "Lists of Doubles compare equal", build: (t) => t.bin("eq", t.id("doubles"), t.id("doubles")), expect: { value: bool(true) } },
  { name: "Map containsValue of a Double", build: (t) => t.call(t.id("doubleMap"), "containsValue", t.float("1.5")), expect: { value: bool(true) } },
  { name: "a member of a List is a Double", build: (t) => shown(t, t.at(t.id("doubles"), t.int("2"))), expect: { value: str("v=1.5") } },
  // Logical, empty, choice (EL §1.9 to §1.11)
  { name: "and skips its right operand", build: (t) => t.bin("and", t.bool(false), t.id("missing")), expect: { value: bool(false) } },
  { name: "or skips its right operand", build: (t) => t.bin("or", t.id("flag"), t.id("missing")), expect: { value: bool(true) } },
  { name: "numeric text as a Boolean is false", build: (t) => t.bin("and", t.id("s"), t.id("flag")), expect: { value: bool(false) } },
  { name: "Integer as a Boolean fails", build: (t) => t.un("not", t.id("a")), expect: { failure: "juel.error" } },
  { name: "empty of an empty String", build: (t) => t.un("empty", t.id("blank")), expect: { value: bool(true) } },
  { name: "empty of a missing name fails", build: (t) => t.un("empty", t.id("missing")), expect: { failure: "unknown-variable" } },
  { name: "choice evaluates one branch", build: (t) => t.choice(t.id("flag"), t.int("1"), t.id("missing")), expect: { value: classed(1, "long") } },
  // Identifiers and property access (AstIdentifier, AstProperty; EL §1.6)
  { name: "missing name fails as unknown-variable", build: (t) => t.id("missing"), expect: { failure: "unknown-variable" } },
  { name: "Map key by dot", build: (t) => t.dot(t.id("order"), "id"), expect: { value: str("A-1") } },
  { name: "absent Map key is null", build: (t) => t.dot(t.id("order"), "none"), expect: { value: nil } },
  { name: "nested List element and key", build: (t) => t.dot(t.at(t.dot(t.id("order"), "lines"), t.int("0")), "sku"), expect: { value: str("S") } },
  { name: "List index out of range is null", build: (t) => t.at(t.id("numbers"), t.int("5")), expect: { value: nil } },
  { name: "List index from text", build: (t) => t.at(t.id("numbers"), t.str("1")), expect: { value: int(5) } },
  { name: "List index from non-numeric text fails", build: (t) => t.at(t.id("numbers"), t.str("x")), expect: { failure: "juel.error" } },
  { name: "property of null is null and skips the property", build: (t) => t.at(t.id("nothing"), t.id("missing")), expect: { value: nil } },
  { name: "unknown String property fails", build: (t) => t.dot(t.id("word"), "size"), expect: { failure: "juel.propertyNotFound" } },
  { name: "String bean property is unsupported", build: (t) => t.at(t.id("word"), t.str("empty")), expect: { unsupported: "juel.beanProperty" } },
  { name: "List index that is a quotient", build: (t) => t.at(t.id("numbers"), t.bin("div", t.int("2"), t.int("2"))), expect: { value: int(5) } },
  { name: "List index with a fraction is cut", build: (t) => t.at(t.id("numbers"), t.float("1.9")), expect: { value: int(5) } },
  { name: "List index above minus one is the first", build: (t) => t.at(t.id("numbers"), t.un("neg", t.float("0.5"))), expect: { value: int(3) } },
  { name: "Double List index out of range is null", build: (t) => t.at(t.id("numbers"), t.float("99.0")), expect: { value: nil } },
  { name: "Double List index at the end of int", build: (t) => t.at(t.id("numbers"), t.float("2147483647.5")), expect: { value: nil } },
  { name: "Double List index beyond int", build: (t) => t.at(t.id("numbers"), t.float("2147483648.0")), expect: { unsupported: "juel.indexType" } },
  { name: "List index that is no number, which CIB reads as 0", build: (t) => t.at(t.id("numbers"), t.id("nan")), expect: { unsupported: "juel.indexType" } },
  { name: "List index that is an infinity", build: (t) => t.at(t.id("numbers"), t.bin("div", t.int("1"), t.int("0"))), expect: { unsupported: "juel.indexType" } },
  { name: "List index that is a whole Decimal", build: (t) => t.at(t.id("numbers"), t.id("one")), expect: { unsupported: "juel.indexType" } },
  { name: "List get with a fraction is cut", build: (t) => t.call(t.id("numbers"), "get", t.float("1.5")), expect: { value: int(5) } },
  { name: "Double bean property is unsupported", build: (t) => t.dot(t.id("ratio"), "naN"), expect: { unsupported: "juel.beanProperty" } },
  { name: "unknown Double property fails", build: (t) => t.dot(t.id("ratio"), "value"), expect: { failure: "juel.propertyNotFound" } },
  { name: "Map with a non-String key", build: (t) => t.at(t.id("order"), t.int("1")), expect: { unsupported: "juel.indexType" } },
  // Methods (AstMethod; the closed list)
  { name: "length counts UTF-16 units", build: (t) => t.call(t.id("emoji"), "length"), expect: { value: classed(4, "integer") } },
  { name: "substring inside a surrogate pair", build: (t) => t.call(t.id("emoji"), "substring", t.int("2")), expect: { unsupported: "juel.surrogateSplit" } },
  { name: "substring out of range fails", build: (t) => t.call(t.id("word"), "substring", t.int("2"), t.int("9")), expect: { failure: "juel.error" } },
  { name: "multi-character replace", build: (t) => t.call(t.id("word"), "replace", t.str("bc"), t.str("xyz")), expect: { value: str("axyz") } },
  { name: "empty-target replace inserts everywhere", build: (t) => t.call(t.id("word"), "replace", t.str(""), t.str("-")), expect: { value: str("-a-b-c-") } },
  { name: "an empty target in an empty text is replaced once", build: (t) => t.call(t.id("blank"), "replace", t.str(""), t.str("-")), expect: { value: str("-") } },
  { name: "an empty target would split a surrogate pair", build: (t) => t.call(t.id("emoji"), "replace", t.str(""), t.str("-")), expect: { unsupported: "juel.surrogateSplit" } },
  { name: "an empty target and replacement leave a surrogate pair whole", build: (t) => t.call(t.id("emoji"), "replace", t.str(""), t.str("")), expect: { value: str("a\u{1F600}b") } },
  { name: "replace of a letter outside the basic plane", build: (t) => t.call(t.id("emoji"), "replace", t.str("\u{1F600}"), t.str("\u{1F601}")), expect: { value: str("a\u{1F601}b") } },
  { name: "replace takes no letter that shares only the high surrogate", build: (t) => t.call(t.id("emoji"), "replace", t.str("\u{1F601}"), t.str("-")), expect: { value: str("a\u{1F600}b") } },
  // `Matcher.replaceAll` would read these; `String.replace(CharSequence, CharSequence)` does not.
  { name: "replace takes the pattern signs of its replacement literally", build: (t) => t.call(t.id("word"), "replace", t.str("b"), t.str("[$&|$1|$$|$`|$'|\\1]")), expect: { value: str("a[$&|$1|$$|$`|$'|\\1]c") } },
  { name: "replace takes the pattern signs of its target literally", build: (t) => t.call(t.str("a.b$c"), "replace", t.str("."), t.str("$$")), expect: { value: str("a$$b$c") } },
  { name: "replace resumes behind a match", build: (t) => t.call(t.str("aaaaa"), "replace", t.str("aa"), t.str("b")), expect: { value: str("bba") } },
  { name: "replace finds a match that begins inside a failed one", build: (t) => t.call(t.str("aabaabaaab"), "replace", t.str("aabaaab"), t.str("-")), expect: { value: str("aab-") } },
  { name: "indexOf an empty text", build: (t) => t.call(t.id("word"), "indexOf", t.str("")), expect: { value: classed(0, "integer") } },
  { name: "lastIndexOf an empty text is the length in units", build: (t) => t.call(t.id("emoji"), "lastIndexOf", t.str("")), expect: { value: classed(4, "integer") } },
  { name: "contains an empty text", build: (t) => t.call(t.id("blank"), "contains", t.str("")), expect: { value: bool(true) } },
  { name: "indexOf counts units", build: (t) => t.call(t.id("emoji"), "indexOf", t.str("b")), expect: { value: classed(3, "integer") } },
  { name: "indexOf takes the first of overlapping matches", build: (t) => t.call(t.str("baaa"), "indexOf", t.str("aa")), expect: { value: classed(1, "integer") } },
  { name: "lastIndexOf takes the last of overlapping matches", build: (t) => t.call(t.str("baaa"), "lastIndexOf", t.str("aa")), expect: { value: classed(2, "integer") } },
  { name: "lastIndexOf without a match", build: (t) => t.call(t.id("word"), "lastIndexOf", t.str("cb")), expect: { value: classed(-1, "integer") } },
  { name: "contains a text longer than the receiver", build: (t) => t.call(t.id("word"), "contains", t.str("abcd")), expect: { value: bool(false) } },
  // The capacity of a computed text, 32,768 UTF-16 units (CIB-LIM-0209), decided before the text is built.
  { name: "replace of an empty target at the capacity", build: (t) => t.call(longest(t), "length"), expect: { value: classed(32_768, "integer") } },
  { name: "replace of an empty target one unit above the capacity", build: (t) => t.call(t.str("b"), "replace", t.str(""), t.call(longest(t), "substring", t.int("16384"))), expect: tooLong },
  { name: "replace of a letter at the capacity", build: (t) => t.call(t.call(marked(t), "replace", t.str("b"), t.str("c")), "length"), expect: { value: classed(32_768, "integer") } },
  { name: "replace of a letter one unit above the capacity", build: (t) => t.call(marked(t), "replace", t.str("b"), t.str("cc")), expect: tooLong },
  { name: "replace that shortens the longest text", build: (t) => t.call(longest(t), "replace", t.str(page), t.str("")), expect: { value: str("") } },
  { name: "replace of every letter of the longest text by that text", build: (t) => t.call(longest(t), "replace", t.str("a"), longest(t)), expect: tooLong },
  { name: "concat at the capacity", build: (t) => t.call(marked(t), "length"), expect: { value: classed(32_768, "integer") } },
  { name: "concat one unit above the capacity", build: (t) => t.call(longest(t), "concat", t.str("b")), expect: tooLong },
  { name: "concat counts a letter outside the basic plane as two units", build: (t) => t.call(faces(t), "concat", faces(t)), expect: tooLong },
  { name: "replace above the capacity that would also split a surrogate pair", build: (t) => t.call(faces(t), "replace", t.str(""), t.str(page)), expect: tooLong },
  { name: "a composite text at the capacity is refused only as a result", build: (t) => t.composite(t.text("b"), t.call(longest(t), "substring", t.int("1"))), expect: { unsupported: "juel.resultOutsideDomain" } },
  { name: "a composite text one unit above the capacity", build: (t) => t.composite(t.text("b"), longest(t)), expect: tooLong },
  { name: "a composite text stops at the part that passes the capacity", build: (t) => t.composite(t.text("b"), longest(t), t.id("missing")), expect: tooLong },
  { name: "trim strips controls and spaces", build: (t) => t.call(t.str("\t a \u0001"), "trim"), expect: { value: str("a") } },
  { name: "ASCII upper case", build: (t) => t.call(t.id("word"), "toUpperCase"), expect: { value: str("ABC") } },
  { name: "non-ASCII case mapping is unsupported", build: (t) => t.call(t.str("é"), "toUpperCase"), expect: { unsupported: "juel.nonAsciiText" } },
  { name: "indexOf on a String", build: (t) => t.call(t.id("word"), "indexOf", t.str("c")), expect: { value: classed(2, "integer") } },
  { name: "String length equals a Long literal", build: (t) => t.bin("eq", t.call(t.id("word"), "length"), t.int("3")), expect: { value: bool(true) } },
  { name: "List contains of an Integer-class value", build: (t) => t.call(t.id("numbers"), "contains", t.call(t.id("word"), "length")), expect: { unsupported: "juel.integerCarrier" } },
  { name: "List contains of a String", build: (t) => t.call(t.id("texts"), "contains", t.str("y")), expect: { value: bool(true) } },
  { name: "List contains of an unequal Integer", build: (t) => t.call(t.id("numbers"), "contains", t.int("4")), expect: { value: bool(false) } },
  { name: "List get out of range fails", build: (t) => t.call(t.id("texts"), "get", t.int("2")), expect: { failure: "juel.error" } },
  // Every Java `equals` the evaluator makes has a context value on one side; these Integers' inputs name no class.
  { name: "List indexOf of an unequal Integer", build: (t) => t.bin("lt", t.call(t.id("numbers"), "indexOf", t.int("4")), t.int("0")), expect: { value: bool(true) } },
  { name: "List indexOf of an equal Long literal", build: (t) => t.call(t.id("numbers"), "indexOf", t.int("3")), expect: { unsupported: "juel.integerCarrier" } },
  // An Integer whose input named its class decides `equals` against a known class (CIB-LIM-0010's retained witnesses).
  { name: "List contains of an Integer-class value among Longs", build: (t) => t.call(t.id("longs"), "contains", t.call(t.id("word"), "length")), expect: { value: bool(false) } },
  { name: "List indexOf of an equal Long literal among Longs", build: (t) => t.call(t.id("longs"), "indexOf", t.int("3")), expect: { value: classed(0, "integer") } },
  { name: "List equals a List of Longs", build: (t) => t.call(t.id("longs"), "equals", t.id("longs")), expect: { value: bool(true) } },
  { name: "Lists of Longs compare equal", build: (t) => t.bin("eq", t.id("longs"), t.id("longs")), expect: { value: bool(true) } },
  { name: "Map containsValue of an equal Long literal", build: (t) => t.call(t.id("longMap"), "containsValue", t.int("3")), expect: { value: bool(true) } },
  { name: "Map equals a Map of Longs", build: (t) => t.call(t.id("longMap"), "equals", t.id("longMap")), expect: { value: bool(true) } },
  { name: "List contains of a Long literal among Integers", build: (t) => t.call(t.id("ints"), "contains", t.int("3")), expect: { value: bool(false) } },
  { name: "List indexOf of an Integer-class value among Integers", build: (t) => t.call(t.id("ints"), "indexOf", t.call(t.id("word"), "length")), expect: { value: classed(0, "integer") } },
  { name: "List contains of a Long literal among Shorts", build: (t) => t.call(t.id("shorts"), "contains", t.int("3")), expect: { value: bool(false) } },
  { name: "an equal Integer of unknown class leaves contains undecided", build: (t) => t.call(t.id("mixed"), "contains", t.int("5")), expect: { unsupported: "juel.integerCarrier" } },
  { name: "a List of Longs against one of unknown class stays undecided", build: (t) => t.call(t.id("longs"), "equals", t.id("numbers")), expect: { unsupported: "juel.integerCarrier" } },
  { name: "List equals an equal List of Strings", build: (t) => t.call(t.id("texts"), "equals", t.id("texts")), expect: { value: bool(true) } },
  { name: "List equals a List of Integers of unknown class", build: (t) => t.call(t.id("numbers"), "equals", t.id("numbers")), expect: { unsupported: "juel.integerCarrier" } },
  { name: "Map equals a List", build: (t) => t.call(t.id("order"), "equals", t.id("texts")), expect: { value: bool(false) } },
  { name: "Map containsValue of a String", build: (t) => t.call(t.id("order"), "containsValue", t.str("A-1")), expect: { value: bool(true) } },
  { name: "Map get and containsKey", build: (t) => t.bin("and", t.call(t.id("order"), "containsKey", t.str("id")), t.bin("eq", t.call(t.id("order"), "get", t.str("id")), t.str("A-1"))), expect: { value: bool(true) } },
  { name: "size is on Lists and Maps", build: (t) => t.call(t.id("order"), "size"), expect: { value: classed(2, "integer") } },
  { name: "method on a null receiver fails", build: (t) => t.call(t.id("nothing"), "length"), expect: { failure: "juel.propertyNotFound" } },
  { name: "method on a wrong receiver", build: (t) => t.call(t.id("a"), "length"), expect: { unsupported: "juel.methodReceiver" } },
  { name: "String lacks a List method", build: (t) => t.call(t.id("word"), "size"), expect: { failure: "juel.error" } },
  { name: "String lacks a Map method", build: (t) => t.call(t.id("word"), "containsKey", t.str("a")), expect: { failure: "juel.error" } },
  { name: "List lacks a String method", build: (t) => t.call(t.id("texts"), "length"), expect: { failure: "juel.error" } },
  { name: "List lacks a Map method", build: (t) => t.call(t.id("texts"), "containsValue", t.str("x")), expect: { failure: "juel.error" } },
  { name: "Map lacks a String method", build: (t) => t.call(t.id("order"), "contains", t.str("id")), expect: { failure: "juel.error" } },
  { name: "Map replace is Java's writing Map.replace", build: (t) => t.call(t.id("order"), "replace", t.str("id"), t.str("B")), expect: { unsupported: "juel.methodReceiver" } },
  { name: "Boolean receiver of equals", build: (t) => t.call(t.id("flag"), "equals", t.bool(true)), expect: { unsupported: "juel.methodReceiver" } },
  { name: "method with a wrong argument kind", build: (t) => t.call(t.id("word"), "startsWith", t.int("1")), expect: { unsupported: "juel.methodArgument" } },
  { name: "a Double as a whole-number argument is cut", build: (t) => t.call(t.str("abc"), "substring", t.float("1.5")), expect: { value: str("bc") } },
  { name: "a Double beyond int as a whole-number argument", build: (t) => t.call(t.str("abc"), "substring", t.float("3e9")), expect: { unsupported: "juel.methodArgument" } },
  { name: "no number as a whole-number argument", build: (t) => t.call(t.str("abc"), "substring", t.id("nan")), expect: { unsupported: "juel.methodArgument" } },
  { name: "method on a Double", build: (t) => t.call(t.id("ratio"), "equals", t.float("1.5")), expect: { unsupported: "juel.methodReceiver" } },
  { name: "unlisted method is refused", build: (t) => t.other(t.id("word"), "getClass"), expect: { unsupported: "expression.juel.method" } },
  { name: "computed method is refused", build: (t) => t.computed(t.id("word"), t.str("length")), expect: { unsupported: "expression.juel.computedMethod" } },
  { name: "function is refused", build: (t) => t.fn("currentUser"), expect: { unsupported: "expression.juel.function" } },
  { name: "List to text is unsupported", build: (t) => t.composite(t.text("x"), t.id("texts")), expect: { unsupported: "juel.collectionText" } },
];

for (const row of rows) {
  test(`juel: ${row.name}`, () => {
    const table = new Table();
    row.build(table);
    assert.deepEqual(evaluate({ juel: { nodes: table.nodes } }, bindings(row.variables ?? context)), row.expect);
  });
}

test("juel: an expression as deep as admission admits evaluates, on its left side, its last side and through a call", () => {
  const steps = Array.from({ length: 199 });
  const deep: Readonly<Record<string, readonly [(t: Table) => number, Expected]>> = {
    sum: [(t) => steps.reduce<number>((left) => t.bin("add", left, t.int("1")), t.int("1")), { value: classed(200, "long") }],
    choices: [(t) => {
      const parts = steps.map(() => [t.bool(false), t.int("1")] as const);
      return parts.reduce<number>((last, [condition, whenTrue]) => t.choice(condition, whenTrue, last), t.int("2"));
    }, { value: classed(2, "long") }],
    calls: [(t) => steps.reduce<number>((receiver) => t.call(receiver, "trim"), t.str(" a ")), { value: str("a") }],
  };
  for (const [name, [build, expected]] of Object.entries(deep)) {
    const table = new Table();
    build(table);
    assert.deepEqual(evaluate({ juel: { nodes: table.nodes } }, []), expected, name);
  }
});

test("juel: an empty node table is malformed", () => {
  assert.deepEqual(evaluate({ juel: { nodes: [] } }, []), { unsupported: "expression.juel.malformed" });
});

test("juel: a text the reader left unparsed is unsupported, as admission refuses it", () => {
  assert.deepEqual(evaluate({ foreign: { language: "juel", source: "${x}" } }, []), { unsupported: "expression.outsideSimpleBoolean" });
});
