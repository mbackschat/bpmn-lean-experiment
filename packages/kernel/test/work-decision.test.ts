/**
 * Decision evaluation (PC-AUTO-07, DECISION-SEMANTICS-SPEC items 5 to 8): each hit policy, mapper and conversion, and
 * the three-valued tests, on `Start -> T -> End` with `T` a Business Rule Task whose decision the program carries. The
 * oracle is the pinned CIB source each spec item cites; the retained hit-policy witnesses replay the same cases against
 * CIB once its runner deploys their DMN resource.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  any, b, between, bitsOf, cmp, date, dbl, dec, decision, eq, grades, input, lit, n, nil, not, output, resource, rootValue, rule, ruleProgram, s,
  started, startedUngated, table, tests,
} from "./decision-support.ts";
import { withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { elementReads } from "./lean-paired.ts";

const str = (value: string) => ({ tag: "string", value });
/** A decision output under `integer`: `IntegerDataTypeTransformer` always gives `Variables.integerValue` (`:32-39`). */
const int = (value: number) => ({ tag: "int", value, carrier: "integer" });
const none = { tag: "null" };
const decisionFailed = { ok: false, failure: { tag: "rolledBack", code: "decision-failed" } };
const unsupported = (code: string) => ({ ok: false, failure: { tag: "unsupported", code } });

/** Start the base program over the decision `d` with the task's `work` overrides. */
const run = (logic: Json, variables: Record<string, Json>, work: Json = {}) =>
  started(ruleProgram({ resultVariable: "grade", resultMapping: "singleEntry", ...work }, [resource([decision("d", logic)])]), variables);
const gradeOf = (policy: string, score: Json, work: Json = {}) =>
  started(ruleProgram({ resultVariable: "grade", resultMapping: "singleEntry", ...work }, [resource([{ ...grades("d", policy) }])]),
    { score });
const oneOutput = (inputs: Json[], rules: Json[], hitPolicy = "unique", typeRef: Json | string | null = "string") =>
  table(hitPolicy, inputs, [output("grade", typeRef)], rules);

test("UNIQUE writes its one match, fails on two and writes null on none", () => {
  assert.deepEqual(rootValue(gradeOf("unique", s("55")), "grade"), str("mid"));
  assert.deepEqual(gradeOf("unique", s("65")), decisionFailed);
  assert.deepEqual(rootValue(gradeOf("unique", nil), "grade"), none);
});

test("an absent input reads as null, as feel-scala resolves an unknown name", () => {
  const outcome = started(ruleProgram({ resultVariable: "grade", resultMapping: "singleEntry" }, [resource([grades("d", "unique")])]), {});
  assert.deepEqual(rootValue(outcome, "grade"), none);
});

test("FIRST takes the first match; ANY needs equal entries; COLLECT and RULE ORDER keep rule order", () => {
  assert.deepEqual(rootValue(gradeOf("first", s("65")), "grade"), str("mid"));
  const anyOf = (labels: [string, string, string]) =>
    started(ruleProgram({ resultVariable: "grade", resultMapping: "singleEntry" }, [resource([grades("d", "any", labels)])]), { score: s("65") });
  assert.deepEqual(rootValue(anyOf(["fail", "ok", "ok"]), "grade"), str("ok"));
  assert.deepEqual(anyOf(["low", "mid", "high"]), decisionFailed);
  for (const policy of ["collect", "ruleOrder"]) {
    assert.deepEqual(rootValue(gradeOf(policy, s("65"), { resultMapping: "collectEntries" }), "grade"),
      { tag: "list", items: [str("mid"), str("high")] });
    assert.deepEqual(rootValue(gradeOf(policy, nil, { resultMapping: "collectEntries" }), "grade"), { tag: "list", items: [] });
  }
});

/** `points` declared before `grade`, so the written map's key order is the Data domain's, not the declaration's. */
const rating = (hitPolicy: string) => table(hitPolicy, [input("score")], [output("points", "integer"), output("grade")], [
  rule("r1", [tests(cmp("lt", 50))], [lit.num(1), lit.str("low")]),
  rule("r2", [tests(between(40, true, 70, true))], [lit.num(2), lit.str("mid")]),
  rule("r3", [tests(cmp("gt", 60))], [lit.num(3), lit.str("high")]),
]);
const entries = (points: number, grade: string) => ({ tag: "map", entries: [["grade", str(grade)], ["points", int(points)]] });

test("the mappers: singleResult a map, resultList a list of maps, and their failures", () => {
  assert.deepEqual(rootValue(run(rating("unique"), { score: s("55") }, { resultMapping: "singleResult" }), "grade"), entries(2, "mid"));
  assert.deepEqual(rootValue(run(rating("ruleOrder"), { score: s("65") }, { resultMapping: "resultList" }), "grade"),
    { tag: "list", items: [entries(2, "mid"), entries(3, "high")] });
  assert.deepEqual(run(rating("ruleOrder"), { score: s("65") }, { resultMapping: "singleResult" }), decisionFailed);
  assert.deepEqual(run(rating("unique"), { score: s("55") }, { resultMapping: "singleEntry" }), decisionFailed);
  assert.deepEqual(run(rating("unique"), { score: s("30") }, { resultMapping: "collectEntries" }), decisionFailed);
});

test("without a result variable nothing is written and no mapper runs", () => {
  const outcome = run(rating("ruleOrder"), { score: s("65") }, { resultVariable: null, resultMapping: "singleEntry" });
  assert.equal(rootValue(outcome, "grade"), undefined);
});

test("a single output without a name gives its value, a list of values, or nothing without a result variable", () => {
  const nameless = (hitPolicy: string, second: number): Json => table(hitPolicy, [input("score")], [output(null, "integer")], [
    rule("r1", [tests(cmp("lt", 70))], [lit.num(5)]),
    rule("r2", [tests(between(50, true, 90, true))], [lit.num(second)]),
  ]);
  const grade = (logic: Json, score: string, work: Json = {}) => rootValue(run(logic, { score: s(score) }, work), "grade");
  assert.deepEqual(grade(nameless("first", 1), "60"), int(5));
  assert.deepEqual(grade(nameless("first", 1), "95"), none);
  assert.deepEqual(grade(nameless("collect", 1), "60", { resultMapping: "collectEntries" }), { tag: "list", items: [int(5), int(1)] });
  assert.deepEqual(grade(nameless("collect", 1), "95", { resultMapping: "collectEntries" }), { tag: "list", items: [] });
  assert.deepEqual(grade(nameless("any", 5), "60"), int(5));
  assert.deepEqual(run(nameless("any", 1), { score: s("60") }), decisionFailed);
  assert.equal(grade(nameless("first", 1), "60", { resultVariable: null, resultMapping: "resultList" }), undefined);
});

test("a matching rule's output fails its conversion even when FIRST would discard it", () => {
  const logic = oneOutput([input("score")], [
    rule("r1", [tests(cmp("lt", 70))], [lit.num(1)]),
    rule("r2", [tests(cmp("gt", 50))], [lit.str("many")]),
  ], "first", "integer");
  assert.deepEqual(run(logic, { score: s("60") }), decisionFailed);
  assert.deepEqual(rootValue(run(logic, { score: s("40") }), "grade"), int(1));
});

test("interval end points: brackets close, parentheses and reversed brackets open", () => {
  const logic = oneOutput([input("score")], [
    rule("closed", [tests(between(40, true, 70, true))], [lit.str("closed")]),
    rule("open", [tests(between(40, false, 70, false))], [lit.str("open")]),
    rule("leftOpen", [tests(between(40, false, 70, true))], [lit.str("leftOpen")]),
    rule("rightOpen", [tests(between(40, true, 70, false))], [lit.str("rightOpen")]),
  ], "collect");
  const bands = (score: string) => rootValue(run(logic, { score: s(score) }, { resultMapping: "collectEntries" }), "grade");
  assert.deepEqual(bands("40"), { tag: "list", items: [str("closed"), str("rightOpen")] });
  assert.deepEqual(bands("70"), { tag: "list", items: [str("closed"), str("leftOpen")] });
});

test("three-valued tests: null matches only null, not() keeps a null comparison null", () => {
  const channel = oneOutput([input("channel", "string")], [
    rule("r1", [tests(eq(lit.null))], [lit.str("none")]),
    rule("r2", [tests(eq(lit.str("branch")))], [lit.str("branch")]),
  ]);
  assert.deepEqual(rootValue(run(channel, { channel: nil }), "grade"), str("none"));
  assert.deepEqual(rootValue(run(channel, { channel: s("branch") }), "grade"), str("branch"));
  const notBranch = oneOutput([input("channel", "string")], [rule("r1", [not(eq(lit.str("branch")))], [lit.str("other")])]);
  assert.deepEqual(rootValue(run(notBranch, { channel: nil }), "grade"), str("other"));
  assert.deepEqual(rootValue(run(notBranch, { channel: s("branch") }), "grade"), none);
  const notSmall = oneOutput([input("score")], [rule("r1", [not(cmp("lt", 5))], [lit.str("big")])]);
  assert.deepEqual(rootValue(run(notSmall, { score: nil }), "grade"), none);
  assert.deepEqual(rootValue(run(notSmall, { score: s("9") }), "grade"), str("big"));
  const list = oneOutput([input("channel", "string")], [rule("r1", [tests(eq(lit.str("web")), eq(lit.str("app")))], [lit.str("online")])]);
  assert.deepEqual(rootValue(run(list, { channel: s("app") }), "grade"), str("online"));
});

test("number literals compare by value, and Boolean tests read a Boolean input", () => {
  const fives = oneOutput([input("score")], [
    rule("r1", [tests(eq(lit.num(50, 1)))], [lit.str("exact")]),
    rule("r2", [tests({ interval: { value: { low: lit.num(45, 1), lowClosed: true, high: lit.num(55, 1), highClosed: true } } })],
      [lit.str("near")]),
  ], "collect");
  assert.deepEqual(rootValue(run(fives, { score: s("5") }, { resultMapping: "collectEntries" }), "grade"),
    { tag: "list", items: [str("exact"), str("near")] });
  const vip = oneOutput([input("vip", "boolean")], [
    rule("r1", [tests(eq(lit.bool(true)))], [lit.str("vip")]),
    rule("r2", [tests(eq(lit.bool(false)))], [lit.str("regular")]),
  ]);
  assert.deepEqual(rootValue(run(vip, { vip: b(true) }), "grade"), str("vip"));
  assert.deepEqual(rootValue(run(vip, { vip: b(false) }), "grade"), str("regular"));
  assert.deepEqual(rootValue(run(vip, { vip: s("TRUE") }), "grade"), str("vip"));
  assert.deepEqual(run(vip, { vip: s("yes") }), decisionFailed);
  assert.deepEqual(run(vip, { vip: s("ſalse") }), unsupported("decision-conversion-text"));
});

test("integer conversion: signed ASCII text, integral numbers within int, else a failure or a kernel limit", () => {
  const signs = oneOutput([input("score")], [
    rule("r1", [tests(eq(lit.num(7)))], [lit.str("seven")]),
    rule("r2", [tests(eq(lit.num(0)))], [lit.str("zero")]),
  ]);
  assert.deepEqual(rootValue(run(signs, { score: s("+7") }), "grade"), str("seven"));
  assert.deepEqual(rootValue(run(signs, { score: s("-0") }), "grade"), str("zero"));
  assert.deepEqual(rootValue(run(signs, { score: n(7) }), "grade"), str("seven"));
  assert.deepEqual(rootValue(run(signs, { score: { kind: "decimal", coefficient: "7", scale: 0 } }), "grade"), str("seven"));
  assert.deepEqual(run(signs, { score: { kind: "decimal", coefficient: "75", scale: 1 } }), decisionFailed);
  assert.deepEqual(run(signs, { score: s("n/a") }), decisionFailed);
  assert.deepEqual(run(signs, { score: s("2147483648") }), decisionFailed);
  assert.deepEqual(run(signs, { score: n(2147483648) }), decisionFailed);
  assert.deepEqual(run(signs, { score: b(true) }), decisionFailed);
  assert.deepEqual(run(signs, { score: s("٧") }), unsupported("decision-conversion-text"));
  assert.deepEqual(run(signs, { score: { kind: "decimal", coefficient: "1234567890123456", scale: 6 } }),
    unsupported("decision-conversion-range"));
  assert.deepEqual(run(signs, { score: { kind: "list", value: [] } }), unsupported("decision-input-kind"));
  assert.deepEqual(run(signs, { score: { kind: "date", epochMs: "7" } }), unsupported("decision-input-kind"));
  // An opaque value's content, which a transformer would read, is the host's (CIB-LIM-0196).
  assert.deepEqual(run(signs, { score: { kind: "opaque", type: "json", digest: "sha256:00", size: 2 } }), unsupported("value-opaque"));
});

test("a Double under integer: a whole one within int is that Integer, any other finite one fails", () => {
  const echo = oneOutput([input("score")], [
    rule("three", [tests(eq(lit.num(3)))], [lit.str("three")]),
    rule("zero", [tests(eq(lit.num(0)))], [lit.str("zero")]),
    rule("greatest", [tests(eq(lit.num(2147483647)))], [lit.str("greatest")]),
    rule("least", [tests(eq(lit.num(-2147483648)))], [lit.str("least")]),
  ]);
  for (const [value, label] of [[3, "three"], [0, "zero"], [2147483647, "greatest"], [-2147483648, "least"]] as const) {
    assert.deepEqual(rootValue(run(echo, { score: dbl(value) }), "grade"), str(label));
  }
  // `(int) doubleValue` is held at the bounds of `int`, so no number beyond them equals it (`IntegerDataTypeTransformer.java:54-57`).
  for (const value of [3.5, -0.5, 3.0000000000000004, 2147483648, -2147483649, 2147483646.5, 2 ** 63, 1e300, 5e-324]) {
    assert.deepEqual(run(echo, { score: dbl(value) }), decisionFailed, String(value));
  }
  for (const typeRef of ["boolean", "string"]) {
    assert.deepEqual(run(oneOutput([input("score", typeRef)], [rule("any", [any], [lit.str("x")])]), { score: dbl(3) }),
      unsupported("decision-input-kind"), typeRef);
  }
});

// Admission refuses such a type, so only an ungated run reaches it.
test("a finite Double under an unread type is unsupported by its kind, any other scalar by the type", () => {
  const program = ruleProgram({}, [resource([decision("d",
    oneOutput([input("score", { foreign: { name: "money" } })], [rule("any", [any], [lit.str("x")])]))])]);
  const outcome = (value: Json) => startedUngated(program, { score: value });
  assert.deepEqual(outcome(dbl(3)), unsupported("decision-input-kind"));
  assert.deepEqual(outcome(n(3)), unsupported("decision-type-ref"));
});

// feel-scala reads the input expression before any conversion and gives null for either (`DefaultValueMapper.scala:69`).
test("a NaN and an infinity are null under every type", () => {
  for (const typeRef of ["string", "integer", "boolean", "double", "long"]) {
    const nullness = oneOutput([input("score", typeRef)], [
      rule("null", [tests(eq(lit.null))], [lit.str("null")]),
      rule("a value", [not(eq(lit.null))], [lit.str("value")]),
    ]);
    for (const value of [Number.NaN, Infinity, -Infinity]) {
      assert.deepEqual(rootValue(run(nullness, { score: dbl(value) }), "grade"), str("null"), `${typeRef} ${String(value)}`);
    }
  }
});

/** A decision output under `long` and under `double`. */
const long = (value: number) => ({ tag: "int", value, carrier: "long" });
const real = (value: number) => ({ tag: "double", bits: bitsOf(value) });
/** The names of the rules of `tested` that match the one input `x` under `typeRef`, in rule order. */
const matched = (typeRef: string, tested: Record<string, Json>, x: Json) => {
  const outcome = run(oneOutput([input("x", typeRef)], Object.entries(tested).map(([name, entry]) => rule(name, [entry], [lit.str(name)])), "collect"),
    { x }, { resultMapping: "collectEntries" });
  return outcome.ok ? (rootValue(outcome, "grade") as { items: Array<{ value: string }> }).items.map((item) => item.value) : outcome;
};
/** The value `literal` has as an output under `typeRef`, or the failure of its conversion. */
const written = (typeRef: string, literal: Json | string) => {
  const outcome = run(oneOutput([input("x")], [rule("r1", [any], [literal])], "unique", typeRef), {});
  return outcome.ok ? rootValue(outcome, "grade") : outcome;
};
const range = unsupported("decision-conversion-range");

test("a long input: whole numbers and Long.parseLong's text, exactly, within the portable range", () => {
  const tested = { equal: tests(eq(lit.num(3000000000))), above: tests(cmp("gt", 3000000000)), null: tests(eq(lit.null)) };
  for (const x of [n(3000000000), s("3000000000"), s("+3000000000"), dbl(3e9), dec(3000000000)]) assert.deepEqual(matched("long", tested, x), ["equal"]);
  for (const x of [n(3000000001), dbl(2 ** 53 - 1), s("9007199254740991"), dec(9007199254740991n)]) assert.deepEqual(matched("long", tested, x), ["above"]);
  assert.deepEqual(matched("long", tested, nil), ["null"]);
  for (const x of [b(true), s(" 3"), s("3.0"), s("9223372036854775808"), dbl(3000000000.5), dec(5, 1)]) {
    assert.deepEqual(matched("long", tested, x), decisionFailed, JSON.stringify(x));
  }
  // `isLong` compares through `doubleValue`, which takes this fraction for a whole number (`LongDataTypeTransformer.java:55-58`).
  assert.deepEqual(matched("long", tested, dec(45035996273704974n, 1)), range);
  for (const x of [dec(9007199254740992n), dbl(2 ** 53), dbl(-(2 ** 63)), s("9007199254740992"), s("-9223372036854775808")]) {
    assert.deepEqual(matched("long", tested, x), range, JSON.stringify(x));
  }
  assert.deepEqual(matched("long", tested, s("٧")), unsupported("decision-conversion-text"));
});

test("a long output is a Java Long, from a number literal and from text", () => {
  assert.deepEqual(written("long", lit.num(5000000000)), long(5000000000));
  assert.deepEqual(written("long", lit.num(-9007199254740991)), long(-9007199254740991));
  assert.deepEqual(written("long", lit.str("41")), long(41));
  assert.deepEqual(written("long", lit.null), none);
  for (const literal of [lit.str("4.1"), lit.str("9223372036854775808"), lit.bool(true)]) assert.deepEqual(written("long", literal), decisionFailed);
});

test("a double input meets a number literal by its shortest decimal, as FEEL reads a Java double", () => {
  const tested = {
    tenth: tests(eq(lit.num(1, 1))), "three tenths": tests(eq(lit.num(3, 1))), "above three tenths": tests(cmp("gt", 3, 1)),
    three: tests(eq(lit.num(3))), "up to three": tests({ interval: { value: { low: lit.num(1), lowClosed: true, high: lit.num(30, 1), highClosed: true } } }),
    null: tests(eq(lit.null)),
  };
  assert.deepEqual(matched("double", tested, dbl(0.1)), ["tenth"]);
  assert.deepEqual(matched("double", tested, dec(1, 1)), ["tenth"]);
  assert.deepEqual(matched("double", tested, dbl(0.3)), ["three tenths"]);
  assert.deepEqual(matched("double", tested, dbl(0.1 + 0.2)), ["above three tenths"]);
  for (const x of [n(3), dbl(3), dec(3), s("3"), s(" 3.0 "), s("0.3e1"), s("3d"), s("0x3p0")]) {
    assert.deepEqual(matched("double", tested, x), ["above three tenths", "three", "up to three"], JSON.stringify(x));
  }
  for (const x of [dbl(1e300), s("1e300"), n(9007199254740991)]) assert.deepEqual(matched("double", tested, x), ["above three tenths"]);
  for (const x of [dbl(-1e300), dbl(5e-324), dbl(0), dbl(0.30000000000000004 - 0.3)]) assert.deepEqual(matched("double", tested, x), []);
  // The text `NaN` becomes a Double, which the tests then read as null.
  for (const x of [s("NaN"), s("Infinity"), s("-1e999"), nil]) assert.deepEqual(matched("double", tested, x), ["null"], JSON.stringify(x));
  for (const x of [b(true), s("three"), s(""), s("٧")]) assert.deepEqual(matched("double", tested, x), decisionFailed, JSON.stringify(x));
  // No value holds a negative zero (CIB-LIM-0014).
  for (const x of [s("-0.0"), s("-1e-999")]) assert.deepEqual(matched("double", tested, x), range, JSON.stringify(x));
});

test("a text of more digits than are computed with is unsupported before it is converted, where the program's bounds let one in", () => {
  const program = ruleProgram({ resultVariable: "grade", resultMapping: "singleEntry" },
    [resource([decision("d", oneOutput([input("x", "double")], [rule("r1", [any], [lit.str("read")])]))])]);
  const wide = withOptions(program, { bounds: { ...(program["options"] as { bounds: Json }).bounds, textBytes: 8192 } });
  assert.deepEqual(rootValue(started(wide, { x: s("1".repeat(4096)) }), "grade"), str("read"));
  assert.deepEqual(started(wide, { x: s("1".repeat(4097)) }), unsupported("decision-conversion-digits"));
});

test("a double output is a Java Double, from a number literal and from text", () => {
  assert.deepEqual(written("double", lit.num(5)), real(5));
  assert.deepEqual(written("double", lit.num(25, 1)), real(2.5));
  assert.deepEqual(written("double", lit.num(-1, 1)), real(-0.1));
  assert.deepEqual(written("double", lit.num("100000000000000000000")), real(1e20));
  assert.deepEqual(written("double", lit.str("1e3")), real(1000));
  assert.deepEqual(written("double", lit.str("NaN")), real(Number.NaN));
  assert.deepEqual(written("double", lit.null), none);
  for (const literal of [lit.str("much"), lit.bool(true)]) assert.deepEqual(written("double", literal), decisionFailed);
});

test("ANY takes equal Doubles for equal, as Double.equals does", () => {
  const twice = (first: Json | string, second: Json | string) =>
    run(oneOutput([input("x")], [rule("r1", [any], [first]), rule("r2", [any], [second])], "any", "double"), {});
  assert.deepEqual(rootValue(twice(lit.num(25, 1), lit.str("2.5")), "grade"), real(2.5));
  assert.deepEqual(rootValue(twice(lit.str("NaN"), lit.str("NaN")), "grade"), real(Number.NaN));
  assert.deepEqual(twice(lit.num(25, 1), lit.num(26, 1)), decisionFailed);
  assert.deepEqual(twice(lit.num(25, 1), lit.null), decisionFailed);
});

test("string conversion: Booleans and integers as their text, a number output literal as its digits", () => {
  const echo = oneOutput([input("value", "string")], [rule("r1", [any], [lit.num(5)])]);
  assert.deepEqual(rootValue(run(echo, { value: b(true) }), "grade"), str("5"));
  const branch = oneOutput([input("value", "string")], [rule("r1", [tests(eq(lit.str("true")))], [lit.str("t")]),
    rule("r2", [tests(eq(lit.str("7")))], [lit.str("seven")])]);
  assert.deepEqual(rootValue(run(branch, { value: b(true) }), "grade"), str("t"));
  assert.deepEqual(rootValue(run(branch, { value: n(7) }), "grade"), str("seven"));
  assert.deepEqual(run(branch, { value: { kind: "decimal", coefficient: "75", scale: 1 } }), unsupported("decision-conversion-kind"));
});

test("an integer output is a Java Integer, from a number literal and from text", () => {
  const forms = oneOutput([input("score")], [
    rule("number", [tests(eq(lit.num(1)))], [lit.num(3)]),
    rule("text", [tests(eq(lit.num(2)))], [lit.str("3")]),
    rule("negative number", [tests(eq(lit.num(3)))], [lit.num(-3)]),
    rule("negative text", [tests(eq(lit.num(-4)))], [lit.str("-3")]),
  ], "unique", "integer");
  assert.deepEqual(rootValue(run(forms, { score: s("1") }), "grade"), int(3));
  assert.deepEqual(rootValue(run(forms, { score: s("2") }), "grade"), int(3));
  assert.deepEqual(rootValue(run(forms, { score: s("3") }), "grade"), int(-3));
  assert.deepEqual(rootValue(run(forms, { score: n(-4) }), "grade"), int(-3));
  assert.deepEqual(rootValue(run(forms, { score: s("1") }, { resultMapping: "collectEntries" }), "grade"),
    { tag: "list", items: [int(3)] });
});

/** `count` rules that all match, each writing its index under `grade`, under COLLECT. */
const matchingRules = (count: number) => oneOutput([input("score")],
  Array.from({ length: count }, (_, index) => rule(`r${index}`, [any], [lit.num(index)])), "collect", "integer");

test("a mapped result outside the value domain is unsupported, one more matching rule than containerMembers", () => {
  for (const resultMapping of ["collectEntries", "resultList"]) {
    assert.deepEqual(run(matchingRules(33), { score: s("1") }, { resultMapping }), unsupported("decision-result-outside-domain"));
    const within = rootValue(run(matchingRules(32), { score: s("1") }, { resultMapping }), "grade") as { tag: string; items: unknown[] };
    assert.equal(within.items.length, 32);
  }
});

test("a dash and an empty entry both match", () => {
  const logic = oneOutput([input("score"), input("channel", "string")], [rule("r1", [any, any], [lit.str("both")])]);
  assert.deepEqual(rootValue(run(logic, { channel: s("web"), score: s("1") }), "grade"), str("both"));
});

/** The rules of a COLLECT over the `date` input `moment` that match, each test under its own name. */
const metBy = (moment: Json, named: Record<string, Json | string>) =>
  run(table("collect", [input("moment", "date")], [output("grade")],
    Object.entries(named).map(([name, entry]) => rule(name, [entry], [lit.str(name)]))), { moment }, { resultMapping: "collectEntries" });
const met = (moment: Json, named: Record<string, Json | string>) =>
  (rootValue(metBy(moment, named), "grade") as { items: Array<{ value: string }> }).items.map((item) => item.value);
const dayTwo = 86_400_000;
const beside = (operator: string, text: string): Json => ({ compare: { operator, bound: lit.at(text) } });
const within = (low: string, lowClosed: boolean, high: string, highClosed: boolean): Json =>
  ({ interval: { value: { low: lit.at(low), lowClosed, high: lit.at(high), highClosed } } });
/** The rules of the `date-form-*` witnesses. */
const dateForms = {
  fromHere: tests(within("1970-01-02T00:00:00.500", true, "1970-01-03T00:00:00", true)),
  afterHere: tests(within("1970-01-02T00:00:00.500", false, "1970-01-03T00:00:00", true)),
  toHere: tests(within("1970-01-01T00:00:00", true, "1970-01-02T00:00:00.500", true)),
  beforeHere: tests(within("1970-01-01T00:00:00", true, "1970-01-02T00:00:00.500", false)),
  notHere: not(eq(lit.at("1970-01-02T00:00:00.500"))),
  notMidnight: not(eq(lit.at("1970-01-02T00:00:00"))),
  notBeforeMidnight: not(beside("lt", "1970-01-02T00:00:00")),
  listed: tests(eq(lit.at("1970-01-01T00:00:00")), eq(lit.at("1970-01-02T00:00:00.500"))),
  shortFraction: tests(eq(lit.at("1970-01-02T00:00:00.5"))),
  beforeNextMillisecond: tests(beside("lt", "1970-01-02T00:00:00.501")),
  none: tests(eq(lit.null)),
};

test("a date input meets the tests of its instant, read in UTC (date-form-instant, date-form-null)", () => {
  assert.deepEqual(met(date(dayTwo + 500), dateForms),
    ["fromHere", "toHere", "notMidnight", "notBeforeMidnight", "listed", "shortFraction", "beforeNextMillisecond"]);
  assert.deepEqual(met(nil, dateForms), ["notHere", "notMidnight", "none"]);
  assert.deepEqual(met(dbl(NaN), dateForms), ["notHere", "notMidnight", "none"]);
  assert.deepEqual(met(date(-62_135_596_800_000), { first: tests(eq(lit.at("0001-01-01T00:00:00"))), last: tests(beside("ge", "9999-12-31T23:59:59.999")) }), ["first"]);
  assert.deepEqual(met(date(253_402_300_799_999), { first: tests(beside("le", "0001-01-01T00:00:00")), last: tests(eq(lit.at("9999-12-31T23:59:59.999"))) }), ["last"]);
});

test("a text under date is read only where nothing after its seconds changes the instant", () => {
  for (const text of ["1970-01-02T00:00:00", "1970-01-02T00:00:00Z", "1970-01-02T00:00:00.000Z", "1970-01-02T00:00:00.0"]) {
    assert.deepEqual(met(s(text), dateForms), ["toHere", "beforeHere", "notHere", "notBeforeMidnight", "beforeNextMillisecond"], text);
  }
  // `SimpleDateFormat` counts a day before 15 October 1582 in the Julian calendar.
  assert.deepEqual(met(s("1582-10-15T00:00:00"), { gregorian: tests(eq(lit.at("1582-10-15T00:00:00"))) }), ["gregorian"]);
  for (const text of [
    "1970-01-02T00:00:00+02:00", "1970-01-02T00:00:00+00:00", "1970-01-02T00:00:00.500", "1970-01-02T00:00:00.0000", "1970-01-02T00:00:00ZZ",
    "1970-01-02T00:00:00.", "1970-01-02t00:00:00", "1970-01-02T00:00:00z", "1970-13-02T00:00:00", "1970-02-29T00:00:00", "1970-1-2T0:0:0",
    "1970-01-02", "1970-01-02T00:00", " 1970-01-02T00:00:00", "1582-10-14T23:59:59", "0000-01-01T00:00:00", "Z", "", "soon",
  ]) {
    assert.deepEqual(metBy(s(text), { always: any }), unsupported("decision-conversion-text"), text);
  }
});

test("a number or a Boolean under date fails the decision, a collection is unsupported (date-form-number)", () => {
  for (const moment of [n(dayTwo), dec(5, 1), dbl(1.5), b(true)]) assert.deepEqual(metBy(moment, { always: any }), decisionFailed);
  assert.deepEqual(metBy({ kind: "list", value: [date(0)] }, { always: any }), unsupported("decision-input-kind"));
  for (const typeRef of ["string", "integer", "long", "double", "boolean"]) {
    assert.deepEqual(run(oneOutput([input("moment", typeRef)], [rule("r1", [any], [lit.str("x")])]), { moment: date(0) }), unsupported("decision-input-kind"));
  }
});

/** A `grade` column of type `date` over rules that all match. */
const dated = (hitPolicy: string, ...texts: string[]) =>
  oneOutput([input("region", "string")], texts.map((text, index) => rule(`r${index}`, [any], [text === "null" ? lit.null : lit.at(text)])), hitPolicy, "date");

test("an output date names its zone and is one Date however it is written (date-zoned-outputs)", () => {
  const instant = (epochMs: bigint) => ({ tag: "date", epochMs });
  const same = run(dated("any", "1970-01-03T00:00:00Z", "1970-01-03T02:00:00+02:00", "1970-01-02T22:30:00.000-01:30"), { region: s("north") });
  assert.deepEqual(rootValue(same, "grade"), instant(172_800_000n));
  assert.deepEqual(run(dated("any", "1970-01-03T00:00:00Z", "1970-01-03T00:00:00.001Z"), { region: s("north") }), decisionFailed);
  assert.deepEqual(run(dated("any", "1970-01-03T00:00:00Z", "null"), { region: s("north") }), decisionFailed);
  assert.deepEqual(rootValue(run(dated("ruleOrder", "1970-01-03T00:00:00.250Z", "1970-01-03T00:00:00-18:00", "null"), { region: s("north") },
    { resultMapping: "collectEntries" }), "grade"), { tag: "list", items: [instant(172_800_250n), instant(237_600_000n), none] });
});

test("a date literal the evaluator cannot read is unsupported in a test, negated or not, and never a miss", () => {
  // Admission refuses each (`decision.date`), so no admitted model reaches this.
  for (const text of ["1970-01-02T00:00:00Z", "1970-01-02T00:00:00+02:00", "1970-02-30T00:00:00", "1970-01-02t00:00:00"]) {
    for (const entry of [
      tests(eq(lit.at(text))), not(eq(lit.at(text))), tests(beside("lt", text)), not(beside("lt", text)),
      tests(within("1970-01-01T00:00:00", true, text, true)), tests(within(text, true, "1970-01-03T00:00:00", true)),
      tests(eq(lit.at("1970-01-02T00:00:00")), eq(lit.at(text))),
    ]) {
      const program = ruleProgram({ resultVariable: "grade", resultMapping: "singleEntry" }, [resource([decision("d",
        table("first", [input("moment", "date")], [output("grade")], [rule("r1", [entry], [lit.str("x")])]))])]);
      for (const moment of [date(dayTwo), nil]) assert.deepEqual(startedUngated(program, { moment }), unsupported("decision-date"), text);
    }
  }
  for (const text of ["1970-01-02T00:00:00", "1970-01-02T00:00:00+18:01"]) {
    const program = ruleProgram({ resultVariable: "grade", resultMapping: "singleEntry" }, [resource([decision("d", dated("first", text))])]);
    assert.deepEqual(startedUngated(program, { region: s("north") }), unsupported("decision-date"), text);
  }
});

test("a Business Rule Task's binding selects among the carried definitions of its key, as a Call's does (R-38)", () => {
  // Admission refuses a pin (`work.rule.binding`) and a key two resources declare (`decision.duplicateId`); the shape
  // selects through `CallBinding.selects` already, so admitting the pins later reinterprets no accepted model.
  const labelled = (label: string, version: number, versionTag: string): Json =>
    ({ ...decision("d", oneOutput([], [rule("r1", [], [lit.str(label)])])), version, versionTag });
  const resources = [resource([labelled("one", 1, "first")]), resource([labelled("two", 2, "second")])];
  const graded = (binding: Json | string) =>
    rootValue(startedUngated(ruleProgram({ resultVariable: "grade", resultMapping: "singleEntry", binding }, resources), {}), "grade");
  assert.deepEqual(graded("latest"), str("two"));
  assert.deepEqual(graded({ version: { value: { literal: { value: "1" } } } }), str("one"));
  assert.deepEqual(graded({ versionTag: { value: { literal: { value: "second" } } } }), str("two"));
  assert.deepEqual(startedUngated(ruleProgram({ binding: { version: { value: { literal: { value: "3" } } } } }, resources), {}),
    unsupported("work-rule-decision-missing"));
});

test("a Business Rule Task reads the inputs of every decision its decision requires, transitively (R-47)", () => {
  // Admission refuses a requirement (`decision.requirements`); the read account covers it already, and a reference to no
  // decision of the resource, or a cycle, reads every name.
  const scored = (id: string, name: string, requires: string[]): Json =>
    decision(id, oneOutput([input(name)], [rule("r1", [any], [lit.str("x")])]), requires);
  const readsOf = (decisions: Json[]) => {
    const program = ruleProgram({ resultVariable: "grade", resultMapping: "singleEntry" }, [resource(decisions)]);
    const index = (program.elements as Json[]).findIndex((element) => JSON.stringify(element).includes(`"id":"T"`));
    return elementReads(program)[index]!.run;
  };
  const chained = readsOf([scored("d", "score", ["#e"]), scored("e", "budget", ["#f"]), scored("f", "region", [])]);
  assert.equal(chained.all, false);
  assert.deepEqual(["score", "budget", "region"].filter((name) => !chained.names.includes(name)), []);
  assert.equal(readsOf([scored("d", "score", ["#input"])]).all, true);
  assert.equal(readsOf([scored("d", "score", ["#e"]), scored("e", "budget", ["#d"])]).all, true);
});
