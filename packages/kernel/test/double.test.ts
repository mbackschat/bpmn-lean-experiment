/**
 * Java's `double` (`Kernel/IL/Double.lean`): every answer of the table a JVM gives through the pinned JUEL
 * (`CibSevenDoubleTableTest` holds the retained answers to the JVM), and results beside those of this platform's own
 * operators, which IEEE 754 fixes as it fixes Java's. Each case is replayed against the Lean kernel through
 * lean-paired.ts.
 */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { double } from "./lean-paired.ts";

const table = "../../../runners/cibseven/src/test/resources/org/bpmnlean/cibseven/double-table/";
const retained = <T>(name: string): Readonly<Record<string, readonly T[]>> =>
  JSON.parse(readFileSync(new URL(`${table}${name}.json`, import.meta.url), "utf8")) as Record<string, readonly T[]>;
const questions = retained<readonly [operation: string, ...operands: string[]]>("questions");
const answers = retained<string | null>("answers");

test("the table answers every question it asks", () => {
  assert.deepEqual(Object.keys(answers), Object.keys(questions));
  for (const [group, asked] of Object.entries(questions)) {
    assert.ok(asked.length > 0, group);
    assert.equal(answers[group]?.length, asked.length, group);
  }
});

for (const [group, asked] of Object.entries(questions)) {
  test(`the kernel computes what the JVM does: ${group}`, () => {
    for (const [index, [operation, ...operands]] of asked.entries()) {
      const answer = double(operation, operands);
      // The table writes a `BigDecimal` as its two numbers with a blank between them.
      assert.equal(typeof answer === "object" ? answer?.join(" ") ?? null : answer, answers[group]?.[index], `${operation}(${operands.join(", ")})`);
    }
  });
}

test("an exponent of any length is read: past ten digits it gives a zero or an infinity, whatever the digits before it", () => {
  const long = "9".repeat(5_000);
  const read = (text: string): unknown => double("read", [text]);
  for (const [text, value] of [
    [`1e${long}`, Infinity], [`-1e${long}`, -Infinity], [`1e-${long}`, 0], [`-0.1e-${long}`, -0], [`0e${long}`, 0],
    [`0x1p${long}`, Infinity], [`0x.8p-${long}`, 0], [`1e+${"0".repeat(5_000)}2`, 100], [`5e-${"0".repeat(5_000)}1`, 0.5],
    [`1e-${"0".repeat(5_000)}`, 1], ["1e9999999999", Infinity], ["1e10000000000", Infinity], ["1e-10000000000", 0],
  ] as const) assert.equal(read(text), bitsOf(value), `${text.slice(0, 12)} to ${text.slice(-4)}`);
});

test("a double is named by the unsigned number of its bits alone", () => {
  for (const operand of ["-0", "+0", "-1", "", " 1", "1_0", "18446744073709551616"]) {
    assert.throws(() => double("write", [operand]), new RegExp(`^Error: double-operand: ${operand.replace("+", "\\+")}$`, "u"));
  }
  assert.equal(double("write", ["0"]), "0.0");
});

const cell = new DataView(new ArrayBuffer(8));
const bitsOf = (value: number): string => {
  if (Number.isNaN(value)) return "9221120237041090560";
  cell.setFloat64(0, value);
  return cell.getBigUint64(0).toString();
};
const doubleOf = (bits: bigint): number => {
  cell.setBigUint64(0, bits);
  return cell.getFloat64(0);
};

/** Pairs of doubles drawn from `seed`: half with any exponents, half with exponents near each other, subnormals included. */
function* pairs(seed: bigint, count: number): Generator<readonly [number, number]> {
  let state = seed;
  const word = (): bigint => {
    state = BigInt.asUintN(64, state * 6_364_136_223_846_793_005n + 1_442_695_040_888_963_407n);
    const mixed = BigInt.asUintN(64, (state ^ (state >> 30n)) * 0xbf58476d1ce4e5b9n);
    return mixed ^ (mixed >> 31n);
  };
  for (let index = 0; index < count; index += 1) {
    const left = word();
    const field = (left >> 52n) & 0x7ffn;
    const beside = BigInt(Math.min(2046, Math.max(0, Number(field) + Number(word() % 110n) - 55)));
    const right = index % 2 === 0 ? word() : (word() & 0x800f_ffff_ffff_ffffn) | (beside << 52n);
    yield [doubleOf(left), doubleOf(right)];
  }
}

// Hosted runs draw more; a development computer runs no batch over seeds.
const sample = process.env["CI"] === "true" ? 4_000 : 200;

test("the operators give this platform's IEEE 754 results", () => {
  for (const [x, y] of pairs(20_261_227n, sample)) {
    const operands = [bitsOf(x), bitsOf(y)];
    const results = { add: x + y, subtract: x - y, multiply: x * y, divide: x / y, remainder: x % y };
    for (const [operation, result] of Object.entries(results)) assert.equal(double(operation, operands), bitsOf(result), `${operation}(${x}, ${y})`);
    assert.equal(double("order", operands), x < y ? "less" : x > y ? "greater" : x === y ? "equal" : "unordered", `order(${x}, ${y})`);
  }
});

test("a double is cut to a whole number as longValue and intValue cut it", () => {
  const cases: ReadonlyArray<readonly [number, string, string]> = [
    [2.9, "2", "2"], [-0.9, "0", "0"], [-2.9, "-2", "-2"], [-0, "0", "0"], [5e-324, "0", "0"], [Number.NaN, "0", "0"],
    [2147483646.9, "2147483646", "2147483646"], [2147483648, "2147483647", "2147483648"], [-2147483649, "-2147483648", "-2147483649"],
    [9007199254740992, "2147483647", "9007199254740992"], [9223372036854775807, "2147483647", "9223372036854775807"],
    [-9223372036854775808, "-2147483648", "-9223372036854775808"], [-1e300, "-2147483648", "-9223372036854775808"],
    [Infinity, "2147483647", "9223372036854775807"], [-Infinity, "-2147483648", "-9223372036854775808"],
  ];
  for (const [value, int, long] of cases) {
    assert.equal(double("whole", [bitsOf(value), String(2n ** 31n)]), int, String(value));
    assert.equal(double("whole", [bitsOf(value), String(2n ** 63n)]), long, String(value));
  }
});

test("a number of 100 to 5000 digits is read as this platform reads it", () => {
  for (const length of [100, 767, 1_100, 3_500, 5_000]) {
    const digits = Array.from({ length }, (_, index) => String((index * index * 7 + index + 3) % 10)).join("");
    // Of magnitude 1, near both ends of a double's range, and beyond each.
    for (const magnitude of [0, 308, 320, -307, -323, -340]) {
      const text = `${digits}e${String(magnitude - length)}`;
      assert.equal(double("read", [text]), bitsOf(Number(text)), `${String(length)} digits at 10^${String(magnitude)}`);
      assert.equal(double("ofDecimal", [digits, String(length - magnitude)]), bitsOf(Number(text)), `${String(length)} digits at 10^${String(magnitude)}`);
    }
  }
});

test("a text is the shortest decimal of at least two digits that this platform reads back as the double", () => {
  for (const [x] of pairs(27_122_026n, sample)) {
    if (!Number.isFinite(x)) continue;
    const written = double("write", [bitsOf(x)]);
    assert.ok(typeof written === "string");
    assert.equal(Object.is(Number(written), x), true, written);
    assert.equal(double("read", [written]), bitsOf(x), written);
    // `String(number)` is the shortest too, and the nearest of that length, but counts one digit as one.
    const digits = (text: string): string => text.replace(/^-/u, "").replace(/e.*$/iu, "").replace(".", "").replace(/^0+|0+$/gu, "");
    if (digits(String(x)).length > 1) assert.equal(digits(written), digits(String(x)), written);
  }
});
