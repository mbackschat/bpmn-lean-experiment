import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { compareCanonicalStrings, parseSchemaBytes, parseStrictJson, parseWireJson, parseWireJsonBytes } from "./strict-json.ts";

test("generic strict JSON retains ordinary numeric values outside the wire policy", () => {
  const decoded = parseStrictJson<{ values: number[] }>('{"values":[-0,1.25e+2,1e-400,1e400]}');
  assert.deepEqual(decoded.values, [-0, 125, 0, Infinity]);
  assert.equal(Object.is(decoded.values[0], -0), true);
});

test("wire documents reject noncanonical and lossy numeric tokens at every nesting depth", () => {
  for (const token of ["1.0000000000000001", "9007199254740991.1", "1e-400", "1e400", "1.0", "1e1", "-0", "9007199254740992", "9007199254740993",
    "-1.0", "-1e1", "-01", "-9007199254740992", "-9007199254740991.1"]) {
    for (const source of [token, `[{"value":${token}}]`, `{"kind":"integer","value":${token}}`]) {
      assert.throws(() => parseWireJson(source), SyntaxError, source);
    }
  }
  assert.deepEqual(parseWireJson('[0,1,10,9007199254740991,"1.0",true,null]'), [0, 1, 10, Number.MAX_SAFE_INTEGER, "1.0", true, null]);
});

test("a wire integer below zero stands only as the value of a tagged Integer, at any depth and in any member order", () => {
  for (const [source, decoded] of [
    ['{"kind":"integer","value":-1}', { kind: "integer", value: -1 }],
    ['{"value":-9007199254740991,"kind":"integer"}', { value: -Number.MAX_SAFE_INTEGER, kind: "integer" }],
    ['[{"kind":"list","value":[{"kind":"integer","value":-7,"carrier":"long"}]}]', [{ kind: "list", value: [{ kind: "integer", value: -7, carrier: "long" }] }]],
  ] as const) {
    assert.deepEqual(parseWireJson(source), decoded);
  }
  for (const source of ["-1", "[-1]", '{"value":-1}', '{"kind":"decimal","value":-1}', '{"kind":"integer","value":[-1]}',
    '{"kind":"integer","value":1,"activation":-1}', '{"kind":"integer","value":{"value":-1}}', '{"kind":["integer"],"value":-1}']) {
    assert.throws(() => parseWireJson(source), /negative integer outside an Integer value/u, source);
  }
});

/** Every place an integer stands in `value`, as its path with array indices dropped, with an edit that negates it there. */
function integerPlaces(value: unknown, negate: (edited: unknown) => string, path = "$"): ReadonlyArray<readonly [string, () => string]> {
  if (value === null || typeof value !== "object") return [];
  return Object.entries(value).flatMap(([key, item]) => {
    const place = Array.isArray(value) ? `${path}[]` : `${path}.${key}`;
    const edit = (replaced: unknown): string => negate(Array.isArray(value)
      ? value.map((member: unknown, index) => String(index) === key ? replaced : member) : { ...value, [key]: replaced });
    if (typeof item !== "number") return integerPlaces(item, edit, place);
    const valued = !Array.isArray(value) && key === "value" && (value as Record<string, unknown>)["kind"] === "integer";
    return [[valued ? "Integer value" : place, () => edit(item === 0 ? -1 : -item)] as const];
  });
}

test("every integer a retained wire document holds refuses a minus sign, except an Integer value's", () => {
  const root = fileURLToPath(new URL("../", import.meta.url));
  const places = new Map<string, () => string>();
  for (const directory of ["scenarios", "profiles"]) {
    for (const name of readdirSync(`${root}/${directory}`, { recursive: true, encoding: "utf8" })) {
      if (!name.endsWith(".json")) continue;
      const document = parseWireJson(readFileSync(`${root}/${directory}/${name}`, "utf8"), name);
      const kind = (document as { kind?: unknown }).kind;
      for (const [place, edited] of integerPlaces(document, JSON.stringify, String(kind))) places.set(place, edited);
    }
  }
  const refused = [...places].filter(([, edited]) => {
    try { parseWireJson(edited()); return false; } catch (error) { return error instanceof SyntaxError; }
  }).map(([place]) => place);
  assert.deepEqual([...places.keys()].filter((place) => !refused.includes(place)), ["Integer value"]);
  // Anti-vacuity: the places reach the activation a stimulus names, a due time, a scale and a population's step time.
  assert.ok(refused.length > 30, refused.join("\n"));
});

test("a schema document states a bound below zero, and keeps the wire's other rules", () => {
  const schema = new Uint8Array(readFileSync(new URL("../contracts/schemas/scenario.schema.json", import.meta.url)));
  assert.equal(typeof parseSchemaBytes<{ $defs: unknown }>(schema).$defs, "object");
  assert.throws(() => parseWireJsonBytes(schema), /negative integer outside an Integer value/u);
  for (const source of ['{"minimum":-0}', '{"minimum":-9007199254740992}', '{"minimum":1.0}', '{"minimum":1,"minimum":-1}']) {
    assert.throws(() => parseSchemaBytes(new TextEncoder().encode(source)), SyntaxError, source);
  }
  assert.throws(() => parseSchemaBytes(Uint8Array.of(0x22, 0xff, 0x22)), TypeError);
});

test("both JSON entries retain inert own members and refuse duplicate decoded keys and surrogates", () => {
  for (const parse of [parseStrictJson, parseWireJson]) {
    const own = parse<Record<string, unknown>>('{"__proto__":{"polluted":true},"constructor":1}');
    assert.equal(Object.getPrototypeOf(own), Object.prototype);
    assert.equal(Object.hasOwn(own, "__proto__"), true);
    assert.equal(Object.hasOwn(own, "constructor"), true);
    assert.equal(({} as { polluted?: boolean }).polluted, undefined);
    for (const source of ['{"id":"one","\\u0069d":"two"}', '[{"𝄞":1,"\\uD834\\uDD1E":2}]', '"\\uD800"', '{"\\uDC00":1}']) {
      assert.throws(() => parse(source), SyntaxError, source);
    }
    assert.deepEqual(parse('{"𝄞":"\\uD834\\uDD1E"}'), { "𝄞": "𝄞" });
  }
});

test("strict token scanning rejects malformed grammar without changing valid arrays and objects", () => {
  for (const source of ["", "01", "1.", "1e", "true false", "[1,]", '{"a":}', '{"a" 1}', '{"a":1,}', '"\\q"', '"line\nfeed"']) {
    assert.throws(() => parseStrictJson(source), SyntaxError, source);
  }
  assert.deepEqual(parseStrictJson(' { "empty": [], "record": {}, "values": [0, {"a": 1}] } '), { empty: [], record: {}, values: [0, { a: 1 }] });
});

test("wire byte admission rejects malformed UTF-8 without replacing source characters", () => {
  for (const bytes of [new Uint8Array([0xff]), new Uint8Array([0xe2, 0x82]), new Uint8Array([0xef, 0xbb, 0xbf, 0x30])]) {
    assert.throws(() => parseWireJsonBytes(bytes));
  }
  assert.deepEqual(parseWireJsonBytes(new TextEncoder().encode('{"value":"𝄞"}')), { value: "𝄞" });
});

test("canonical string order follows Unicode scalar values, not UTF-16 code units, and refuses a lone surrogate", () => {
  // U+FF5E sorts before U+1F600 by scalar value but after its UTF-16 lead surrogate 0xD83D by code unit.
  assert.equal(compareCanonicalStrings("～", "\u{1F600}"), -1);
  assert.equal(compareCanonicalStrings("ab", "a"), 1);
  assert.equal(compareCanonicalStrings("same", "same"), 0);
  assert.throws(() => compareCanonicalStrings("\uD800", "a"), /unpaired Unicode surrogate/u);
});
