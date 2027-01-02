/**
 * The continuation codec: kernel state crosses Continue-As-New and Temporal payloads as JSON, and a decimal's
 * `bigint` coefficient must survive the trip exactly. Anything JSON cannot carry faithfully is a harness error.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

const codec = await import(new URL("../dist/wire-codec.js", import.meta.url).href) as
  typeof import("../src/wire-codec.ts");

test("plain data and big decimal coefficients round-trip exactly", () => {
  const state = {
    instanceId: "I",
    variables: [["", [["amount", { tag: "decimal", coefficient: 123456789012345678901234567890n, scale: 2 }]]]],
    failure: null,
    flags: [true, false],
  };
  const wire = codec.toWire(state);
  assert.deepEqual(JSON.parse(JSON.stringify(wire)), wire);
  assert.deepEqual(codec.fromWire(wire), state);
});

test("a value JSON cannot carry is refused rather than silently changed", () => {
  assert.throws(() => codec.toWire({ missing: undefined }), TypeError);
  assert.throws(() => codec.toWire([Number.NaN]), TypeError);
  assert.throws(() => codec.toWire(new Map()), TypeError);
});

test("an object that merely looks like the marker is refused on decode", () => {
  assert.throws(() => codec.fromWire({ $bigint: 7 }), TypeError);
});

test("a stored Double no value may hold is refused at any depth, and every other one is restored", () => {
  const stored = (bits: unknown): never => ({ held: [["", [["x", { tag: "map", entries: [["k", { tag: "list", items: [{ tag: "double", bits }] }]] }]]]] }) as never;
  const marked = (bits: string): unknown => ({ $bigint: bits });
  for (const bits of ["0", "1", "9223372036854775809", "9218868437227405312", "18442240474082181120", "9221120237041090560"]) {
    assert.deepEqual(codec.fromWire(stored(marked(bits))), stored(BigInt(bits)), bits);
  }
  for (const bits of ["9223372036854775808", "9221120237041090561", "9218868437227405313", "18446744073709551615", "18446744073709551616", "-1"]) {
    assert.throws(() => codec.fromWire(stored(marked(bits))), /state-decode-value/u, bits);
  }
  for (const bits of [0, "0", null]) assert.throws(() => codec.fromWire(stored(bits)), /state-decode-value/u, String(bits));
});

test("a null of type Double, which has no bits, is restored", () => {
  assert.deepEqual(codec.fromWire({ tag: "null", type: { tag: "double" } }), { tag: "null", type: { tag: "double" } });
});

const longText = "interned-text";

test("a String of 8 code units occurring twice is interned, one of 7 or one occurring once is written in place", () => {
  const eight = "12345678";
  const seven = "1234567";
  assert.deepEqual(codec.internStrings([eight, eight, seven, seven, "only-once-here"]),
    { strings: [eight], body: [{ $: 0 }, { $: 0 }, seven, seven, "only-once-here"] });
});

test("interning round-trips and orders its table by code unit whatever the traversal order", () => {
  const forward = { first: ["zzzzzzzz", "aaaaaaaa", "zzzzzzzz"], second: { x: "aaaaaaaa", y: "mmmmmmmm", z: "mmmmmmmm" } };
  const backward = { second: { z: "mmmmmmmm", y: "mmmmmmmm", x: "aaaaaaaa" }, first: ["aaaaaaaa", "zzzzzzzz", "zzzzzzzz"] };
  const encoded = codec.internStrings(forward);
  assert.deepEqual((encoded as { strings: string[] }).strings, ["aaaaaaaa", "mmmmmmmm", "zzzzzzzz"]);
  assert.deepEqual((codec.internStrings(backward) as { strings: string[] }).strings, (encoded as { strings: string[] }).strings);
  assert.equal(JSON.stringify(codec.internStrings(forward)), JSON.stringify(encoded), "the same value gives the same bytes");
  assert.deepEqual(codec.expandStrings(JSON.parse(JSON.stringify(encoded))), forward);
});

test("a decoded reference outside the table is a harness error", () => {
  assert.throws(() => codec.expandStrings({ strings: [longText], body: { $: 1 } }), TypeError);
  assert.throws(() => codec.expandStrings({ strings: [longText], body: { $: -1 } }), TypeError);
  assert.throws(() => codec.expandStrings({ strings: [longText], body: { $: "0" } }), TypeError);
  assert.throws(() => codec.expandStrings({ strings: [longText], body: [{ $: 5 }] }), TypeError);
  assert.throws(() => codec.expandStrings([longText]), TypeError);
  assert.deepEqual(codec.expandStrings({ strings: [longText], body: [{ $: 0 }] }), [longText]);
});

test("an object whose only member is the reference marker cannot be written", () => {
  assert.throws(() => codec.internStrings({ $: 0 }), TypeError);
});
