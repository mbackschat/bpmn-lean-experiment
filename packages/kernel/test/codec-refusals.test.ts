/**
 * The strict codecs' refusals of malformed wire forms the scenario and IL contracts exclude: an unknown kind at every
 * stimulus discriminator, a mistyped identifier, Message channel, occurrence or value member, an IL inductive without a
 * tag, constructor or payload, and a text that is no JSON. Each refusal carries a stable code (`CodecRefusalCode`); the
 * Lean kernel answers the same documents through lean-paired.ts.
 */
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { decodeProgram, parseStrict, stimulusFromJson } from "./lean-paired.ts";

import { activity, base, replace, userWork } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { decision, lit, output, resource, rule, ruleProgram, table } from "./decision-support.ts";

const code = (refusal: string): string => refusal.split(":")[0] ?? refusal;
const stimulusCode = (json: Json): string => {
  const decoded = stimulusFromJson(json);
  return decoded.ok ? "accepted" : code(decoded.refusal);
};
const programCode = (json: Json): string => {
  const decoded = decodeProgram(json);
  return decoded.ok ? "accepted" : code(decoded.refusal);
};

const occurrence = { processInstanceId: "I", elementId: "T", activation: 1 };
const start = (over: Json = {}): Json => ({ kind: "start", commandId: "c", instanceId: "I", variables: [], ...over });
const deliver = (over: Json): Json => ({ kind: "deliver", commandId: "c", occurrence, ...over });
const message = (channel: unknown): Json => deliver({ trigger: { kind: "message", channel } });
const operation = { kind: "operationMessage", messageId: "M", interfaceId: "I", interfaceOperationId: "O" };
const binding = (name: string, value: Json = { kind: "null" }): Json => ({ name, value });
/** A Date, a Decimal and a Double, the values whose number the wire spells as text, each spelled `text`. */
const numberTexts = (text: string): readonly Json[] => [
  binding("Date", { kind: "date", epochMs: text }), binding("Decimal", { kind: "decimal", coefficient: text, scale: 0 }),
  binding("Double", { kind: "double", bits: text }),
];
/** A Double by its bits, directly and as deep as a List in a Map in a completion, where no other check reads it. */
const doubleAt = (bits: string): readonly Json[] => {
  const double = { kind: "double", bits };
  const nested = { kind: "map", value: [binding("k", { kind: "list", value: [double] })] };
  return [start({ variables: [binding("x", double)] }), start({ variables: [binding("x", nested)] }),
    { kind: "command", commandId: "c", occurrence, action: { kind: "completeUserTask", values: [binding("x", nested)] } }];
};
const doubleBits: ReadonlyArray<readonly [string, string, string]> = [
  ["zero", "0", "accepted"], ["the smallest", "1", "accepted"], ["the smallest negative", "9223372036854775809", "accepted"],
  ["Infinity", "9218868437227405312", "accepted"], ["-Infinity", "18442240474082181120", "accepted"], ["Java's NaN", "9221120237041090560", "accepted"],
  ["-0.0", "9223372036854775808", "codec.valueOutsideDomain"], ["another quiet NaN", "9221120237041090561", "codec.valueOutsideDomain"],
  ["a signalling NaN", "9218868437227405313", "codec.valueOutsideDomain"], ["a negative NaN", "18444492273895866368", "codec.valueOutsideDomain"],
  ["the last pattern", "18446744073709551615", "codec.valueOutsideDomain"], ["more than 64 bits", "18446744073709551616", "codec.malformed"],
];
/** An Integer's wire number, directly and in a List in a completion. */
const integerNumbers: ReadonlyArray<readonly [number, string]> = [
  [9007199254740991, "accepted"], [-9007199254740991, "accepted"], [9007199254740992, "codec.valueOutsideDomain"],
  [-9007199254740992, "codec.valueOutsideDomain"], [2 ** 63, "codec.valueOutsideDomain"], [2.5, "codec.malformed"],
];
const mapOf = (...names: readonly string[]): Json => ({ kind: "map", value: names.map((name) => binding(name)) });

/** `depth` Lists, or Maps, each the one member of the one around it. */
const listsOf = (depth: number): Json => Array.from({ length: depth }).reduce<Json>((inner) => ({ kind: "list", value: [inner] }), { kind: "null" });
const mapsOf = (depth: number): Json => Array.from({ length: depth }).reduce<Json>((inner) => ({ kind: "map", value: [binding("k", inner)] }), { kind: "null" });

const stimuli: ReadonlyArray<readonly [string, Json, string]> = [
  ["an unknown stimulus kind", { kind: "bogus", commandId: "c" }, "codec.malformed"],
  ["an explicit none start trigger", start({ trigger: { kind: "none" } }), "accepted"],
  ["an unknown start trigger kind", start({ trigger: { kind: "bogus" } }), "codec.malformed"],
  ["an unknown command action kind", { kind: "command", commandId: "c", occurrence, action: { kind: "bogus" } }, "codec.malformed"],
  ["an unknown delivery trigger kind", deliver({ trigger: { kind: "bogus" } }), "codec.malformed"],
  ["an unknown Message channel kind", message({ kind: "bogus" }), "codec.malformed"],
  ["a Message channel kind that is no String", message({ kind: 5 }), "codec.malformed"],
  ["an operation channel without its interface", message({ kind: "operationMessage", messageId: "M", interfaceOperationId: "O" }), "codec.missingField"],
  ["an operation channel's Message identifier that is no String", message({ ...operation, messageId: 5 }), "codec.malformed"],
  ["an operation channel's interface that is no String", message({ ...operation, interfaceId: 5 }), "codec.malformed"],
  ["an occurrence's process instance that is no String", deliver({ occurrence: { ...occurrence, processInstanceId: 5 }, trigger: { kind: "timer" } }),
    "codec.malformed"],
  ["an occurrence's element that is no String", deliver({ occurrence: { ...occurrence, elementId: 5 }, trigger: { kind: "timer" } }), "codec.malformed"],
  ["an unknown correlation target kind", { ...message(operation), correlation: [{ target: { kind: "bogus" }, expected: { kind: "null" } }] },
    "codec.malformed"],
  ["an unknown effect outcome kind", { kind: "effectResult", commandId: "c", occurrence, outcome: { kind: "bogus" } }, "codec.malformed"],
  // A kind naming an `Object.prototype` member finds no decoder in a kind table, as a `switch` found no case.
  ["a stimulus kind naming an Object.prototype member", { kind: "constructor", commandId: "c" }, "codec.malformed"],
  ["a start trigger kind naming an Object.prototype member", start({ trigger: { kind: "toString" } }), "codec.malformed"],
  ["a command action kind naming an Object.prototype member", { kind: "command", commandId: "c", occurrence, action: { kind: "hasOwnProperty" } },
    "codec.malformed"],
  ["a delivery trigger kind naming an Object.prototype member", deliver({ trigger: { kind: "valueOf" } }), "codec.malformed"],
  ["a Message channel kind naming an Object.prototype member", message({ kind: "constructor" }), "codec.malformed"],
  ["a correlation target kind naming an Object.prototype member",
    { ...message(operation), correlation: [{ target: { kind: "toString" }, expected: { kind: "null" } }] }, "codec.malformed"],
  ["an effect outcome kind naming an Object.prototype member", { kind: "effectResult", commandId: "c", occurrence, outcome: { kind: "constructor" } },
    "codec.malformed"],
  ["a value kind that is no String", start({ variables: [{ name: "x", value: { kind: 5 } }] }), "codec.malformed"],
  ["a Decimal coefficient that is no String", start({ variables: [{ name: "x", value: { kind: "decimal", coefficient: 5, scale: 0 } }] }), "codec.malformed"],
  ["a Decimal coefficient that is no integer", start({ variables: [{ name: "x", value: { kind: "decimal", coefficient: "x", scale: 0 } }] }),
    "codec.malformed"],
  // A binding list is one level, a binding two and each List two more, the innermost null the last: 199 and 201 levels.
  ["Lists as deep as a document may nest", start({ variables: [binding("x", listsOf(98))] }), "accepted"],
  ["Lists one deeper than a document may nest", start({ variables: [binding("x", listsOf(99))] }), "codec.depth"],
  // Three levels each: 198 and 201.
  ["Maps as deep as a document may nest", start({ variables: [binding("x", mapsOf(65))] }), "accepted"],
  ["Maps one deeper than a document may nest", start({ variables: [binding("x", mapsOf(66))] }), "codec.depth"],
  // Deeper than the decoder's own stack holds, below the bytes a host takes.
  ["Maps of 1,400 levels in a completion", { kind: "command", commandId: "c", occurrence, action: { kind: "completeUserTask", values: [binding("x", mapsOf(1400))] } },
    "codec.depth"],
  // Two spellings of one value would give one document two digests, so a number text has the contract's one spelling.
  ["each number text in its one spelling", start({ variables: numberTexts("7") }), "accepted"],
  ["each number text at zero", start({ variables: numberTexts("0") }), "accepted"],
  ["a negative Date and Decimal", start({ variables: numberTexts("-7").slice(0, 2) }), "accepted"],
  ...["007", "-0", "-07", "1_0", "+7", "", "-"].flatMap((spelled) => numberTexts(spelled).map((variable): readonly [string, Json, string] =>
    [`a ${String(variable["name"])} spelled ${JSON.stringify(spelled)}`, start({ variables: [variable] }), "codec.malformed"])),
  ...doubleBits.flatMap(([name, bits, expected]) => doubleAt(bits).map((document, at): readonly [string, Json, string] =>
    [`the Double ${name} ${["alone", "in a List in a Map", "in a completion"][at] ?? ""}`, document, expected])),
  ...integerNumbers.flatMap(([number, expected]): ReadonlyArray<readonly [string, Json, string]> => [
    [`the Integer ${String(number)}`, start({ variables: [binding("x", { kind: "integer", value: number })] }), expected],
    [`the Integer ${String(number)} of class long in a List in a completion`, { kind: "command", commandId: "c", occurrence,
      action: { kind: "completeUserTask", values: [binding("x", { kind: "list", value: [{ kind: "integer", value: number, carrier: "long" }] })] } }, expected],
  ]),
  ["an Integer of each Java class", start({ variables: ["integer", "long", "short"].map((carrier) =>
    binding(carrier, { kind: "integer", value: 7, carrier })) }), "accepted"],
  ["an Integer carrier named unknown, which is spelled by absence", start({ variables: [binding("x", { kind: "integer", value: 7, carrier: "unknown" })] }),
    "codec.malformed"],
  ["an Integer carrier that is no String", start({ variables: [binding("x", { kind: "integer", value: 7, carrier: 1 })] }), "codec.malformed"],
  ["an Integer-class value beyond int", start({ variables: [binding("x", { kind: "integer", value: 2147483648, carrier: "integer" })] }),
    "codec.malformed"],
  ["an Integer-class value at int's bound", start({ variables: [binding("x", { kind: "integer", value: 2147483647, carrier: "integer" })] }),
    "accepted"],
  ["a Short-class value beyond short", start({ variables: [binding("x", { kind: "integer", value: 32768, carrier: "short" })] }), "codec.malformed"],
  ["a Long-class value at the wire's bound", start({ variables: [binding("x", { kind: "integer", value: 9007199254740991, carrier: "long" })] }),
    "accepted"],
  ["a typed null of each type", start({ variables: ["boolean", "date", "double", "integer", "string"].map((type) =>
    binding(type, { kind: "null", type })) }), "accepted"],
  ["a typed null of an Integer class", start({ variables: [binding("x", { kind: "null", type: "integer", carrier: "short" })] }), "accepted"],
  ["an unknown null type", start({ variables: [binding("x", { kind: "null", type: "long" })] }), "codec.malformed"],
  ["an untyped null with a carrier", start({ variables: [binding("x", { kind: "null", carrier: "long" })] }), "codec.unknownField"],
  ["a Boolean null with a carrier", start({ variables: [binding("x", { kind: "null", type: "boolean", carrier: "long" })] }), "codec.unknownField"],
  ["a binding without a name", start({ variables: [{ value: { kind: "null" } }] }), "codec.malformed"],
  ["a binding list in canonical order", start({ variables: [binding("a"), binding("b")] }), "accepted"],
  ["a binding list that repeats a name", start({ variables: [binding("a"), binding("a")] }), "codec.bindingOrder"],
  ["a binding list out of canonical order", start({ variables: [binding("b"), binding("a")] }), "codec.bindingOrder"],
  // U+FFFF precedes U+10000 by scalar value, while UTF-16 code units (0xFFFF against the surrogate 0xD800) order them
  // the other way: the order is the wire contract's, never the host string's.
  ["a binding list in scalar order that UTF-16 reverses", start({ variables: [binding("\u{FFFF}"), binding("\u{10000}")] }), "accepted"],
  ["a Map value whose entries repeat a name", start({ variables: [binding("x", mapOf("k", "k"))] }), "codec.bindingOrder"],
  ["a Map value whose entries break canonical order", start({ variables: [binding("x", mapOf("k", "j"))] }), "codec.bindingOrder"],
  ["a completion's values that repeat a name",
    { kind: "command", commandId: "c", occurrence, action: { kind: "completeUserTask", values: [binding("a"), binding("a")] } },
    "codec.bindingOrder"],
];

for (const [description, stimulus, expected] of stimuli) {
  test(`stimulus codec: ${description} is ${expected}`, () => assert.equal(stimulusCode(stimulus), expected));
}

// A recorded case is written out again, which loses the spelling; the differential's strict-decoding comparison asks both
// kernels for these.
test("stimulus codec: an Integer beyond the range is one refusal however it is spelled, with no number in its text", () => {
  const refusal = (spelled: string): string => {
    const text = JSON.stringify(start({ variables: [binding("x", { kind: "integer", value: 7 })] })).replace("7", spelled);
    const decoded = stimulusFromJson(JSON.parse(text));
    return decoded.ok ? "accepted" : decoded.refusal;
  };
  assert.equal(refusal("9007199254740991"), "accepted");
  for (const spelled of ["9007199254740992", "9007199254740992.0", "9007199254740992.5", "1e400", "-9007199254740993", "-1e400"]) {
    assert.match(refusal(spelled), /^codec\.valueOutsideDomain: \[0\]: the integer cannot be represented;[^0-9]*$/u, spelled);
  }
});

const formFields = (fields: unknown): Json => replace(base(), "T", activity("T", userWork({ form: { key: null, fields, ref: null } })));
const elements = (element: unknown): Json => ({ ...base(), elements: [element] });

const decisionNumber = (coefficient: string): Json =>
  ruleProgram({}, [resource([decision("d", table("unique", [], [output("o")], [rule("r", [], [lit.num(coefficient)])]))])]);

const programs: ReadonlyArray<readonly [string, Json, string]> = [
  ["a form field that is no pair", formFields([["key"]]), "codec.malformed"],
  ["a form field whose key is no String", formFields([[1, "string"]]), "codec.malformed"],
  ["an element without a constructor tag", elements(5), "codec.malformed"],
  ["an element of an unknown constructor", elements({ bogus: {} }), "codec.malformed"],
  ["a decision's number in its one spelling", decisionNumber("7"), "accepted"],
  ...["007", "-0", "1_0"].map((spelled): readonly [string, Json, string] =>
    [`a decision's number spelled ${JSON.stringify(spelled)}`, decisionNumber(spelled), "codec.malformed"]),
  ["an element whose payload is no object", elements({ activity: 5 }), "codec.malformed"],
];

for (const [description, program, expected] of programs) {
  test(`program codec: ${description} is ${expected}`, () => assert.equal(programCode(program), expected));
}

test("program codec: a text that is no JSON is codec.malformed", () => {
  const parsed = parseStrict("{");
  assert.ok(!parsed.ok);
  assert.equal(code(parsed.refusal), "codec.malformed");
});

/** Every integer `json` holds, by its place with array indices dropped, each with a copy of the whole document that negates it there. */
function negated(json: unknown, whole: (edited: unknown) => Json, place: string): ReadonlyArray<readonly [string, Json]> {
  if (json === null || typeof json !== "object") return [];
  return Object.entries(json).flatMap(([key, item]) => {
    const edit = (replaced: unknown): Json => whole(Array.isArray(json)
      ? json.map((member: unknown, index) => String(index) === key ? replaced : member) : { ...json, [key]: replaced });
    const at = Array.isArray(json) ? `${place}[]` : `${place}.${key}`;
    if (typeof item !== "number") return negated(item, edit, at);
    const valued = key === "value" && (json as Json)["kind"] === "integer";
    return [[valued ? "Integer value" : at, edit(item === 0 ? -1 : -item)] as const];
  });
}

test("every integer a retained stimulus holds refuses a minus sign, except an Integer value's", () => {
  const scenarios = fileURLToPath(new URL("../../../scenarios/", import.meta.url));
  const places = new Map<string, Json>();
  for (const name of readdirSync(scenarios, { recursive: true, encoding: "utf8" })) {
    if (!name.endsWith("scenario.json")) continue;
    const { stimuli } = JSON.parse(readFileSync(`${scenarios}/${name}`, "utf8")) as { stimuli?: Json[] };
    for (const stimulus of stimuli ?? []) {
      for (const [place, edited] of negated(stimulus, (json) => json as Json, String(stimulus["kind"]))) places.set(place, edited);
    }
  }
  assert.deepEqual([...places].filter(([, edited]) => stimulusCode(edited) === "accepted").map(([place]) => place), ["Integer value"]);
  // Anti-vacuity: the activation, a due time, an incident's generation and a Decimal's scale are among the places.
  assert.ok(places.size >= 10, [...places.keys()].join("\n"));
});

test("every number a program holds refuses a minus sign", () => {
  const program = replace(base(), "T", activity("T", userWork()));
  const accepted = negated(program, (json) => json as Json, "program").filter(([, edited]) => programCode(edited) === "accepted");
  assert.deepEqual(accepted.map(([place]) => place), []);
});
