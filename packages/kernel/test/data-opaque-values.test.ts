/**
 * Opaque values (R-N6, CIB-LIM-0196): a File, Bytes, JSON or XML value travels as `{kind: "opaque", type, digest, size}`,
 * its content held by the host. The value domain measures its wire form, never its content; a copy carries it; every
 * read of its content is refused `value-opaque`, a JUEL read of a value holding one at any depth included; a site that
 * expects a kind takes it as another Java object, as it takes a List or a Map.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, encodeProgram, evaluate, rootScope, step, stimulusFromJson, variablesOf } from "./lean-paired.ts";
import type { Outcome, State } from "@bpmn-lean/kernel";

import { activity, base, literalValue, mapping, task, userWork, wired, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const opaque = (type: string, digest = "sha256:00", size = 12): Json => ({ kind: "opaque", type, digest, size });
const str = (value: string): Json => ({ kind: "string", value });
const list = (...items: Json[]): Json => ({ kind: "list", value: items });
const map = (...entries: [string, Json][]): Json => ({ kind: "map", value: entries.map(([name, value]) => ({ name, value })) });
const outside = { ok: false, failure: { tag: "rejected", code: "value-outside-domain" } };
const contentRead = { unsupported: "value-opaque" };

const userTask = (): Json => wired(withOptions(task(activity("T", userWork()))(base()), { submission: "installsVariables" }));

/** Start `program` with `payload` from no instance. */
function startWith(program: Json, payload: Json): Outcome {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const stimulus = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [{ name: "payload", value: payload }] });
  assert.ok(stimulus.ok, stimulus.ok ? "" : stimulus.refusal);
  return step(decoded.value, null, stimulus.value[1]);
}

const payloadOf = (outcome: Outcome): unknown => {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return new Map(variablesOf((outcome.value as State).variables)).get(rootScope)?.find(([name]) => name === "payload")?.[1];
};

const utf8 = (value: Json): number => new TextEncoder().encode(JSON.stringify(value)).length;

/** A Map whose canonical JSON takes exactly `bytes` UTF-8 bytes, holding `value` beside 15 Strings of 1,024 bytes. */
function withBytes(value: Json, bytes: number): Json {
  const entries: [string, Json][] = Array.from({ length: 15 }, (_, index) => [`k${String(index).padStart(2, "0")}`, str("x".repeat(1024))]);
  const without = utf8(map(...entries, ["k15", value], ["k16", str("")]));
  const padded = map(...entries, ["k15", value], ["k16", str("x".repeat(bytes - without))]);
  assert.equal(utf8(padded), bytes);
  return padded;
}

test("every opaque type round-trips through the program codec as a literal's wire form", () => {
  const values = list(opaque("file"), opaque("bytes", "sha256:01", 0), opaque("json", "", 1), opaque("xml", "d", 9007199254740991));
  const program = wired(task(activity("T", userWork(), { inputs: [mapping("x", literalValue(values))] }))(base()));
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.deepEqual(encodeProgram(decoded.value), program);
});

test("the codec refuses an unknown opaque type, a size past 2^53 − 1 and a missing member", () => {
  for (const value of [opaque("pdf"), opaque("file", "d", 9007199254740992), { kind: "opaque", type: "file", size: 1 }]) {
    const stimulus = stimulusFromJson({ commandId: "c", kind: "start", instanceId: "I", variables: [{ name: "payload", value }] });
    assert.equal(stimulus.ok, false, JSON.stringify(value));
  }
});

test("a Start installs an opaque value at any depth, kept as its type, digest and size", () => {
  for (const type of ["file", "bytes", "json", "xml"]) {
    assert.deepEqual(payloadOf(startWith(userTask(), opaque(type))), { tag: "opaque", value: { type, digest: "sha256:00", size: 12 } });
  }
  assert.deepEqual(payloadOf(startWith(userTask(), map(["doc", opaque("file")]))),
    { tag: "map", entries: [["doc", { tag: "opaque", value: { type: "file", digest: "sha256:00", size: 12 } }]] });
});

test("the domain counts an opaque value's wire bytes, never its content's size", () => {
  const huge = opaque("file", "sha256:00", 9007199254740991);
  assert.ok(startWith(userTask(), withBytes(huge, 16384)).ok);
  assert.deepEqual(startWith(userTask(), withBytes(huge, 16385)), outside);
  assert.ok(startWith(userTask(), withBytes(opaque("xml", "é"), 16384)).ok);
  assert.deepEqual(startWith(userTask(), withBytes(opaque("xml", "é"), 16385)), outside);
});

test("an opaque value's digest is held to the String bound", () => {
  assert.ok(startWith(userTask(), opaque("bytes", "d".repeat(1024))).ok);
  assert.deepEqual(startWith(userTask(), opaque("bytes", "d".repeat(1025))), outside);
});

test("a variable read copies an opaque value, and a JUEL read of one, or of a value holding one, is refused", () => {
  const file = opaque("file");
  const variables = [
    { name: "doc", value: file }, { name: "docs", value: list(str("a"), file) }, { name: "named", value: map(["k", map(["f", file])]) },
  ];
  assert.deepEqual(evaluate({ variable: { name: "doc" } }, variables), { value: file });
  assert.deepEqual(evaluate({ juel: { nodes: [{ identifier: { name: "doc" } }] } }, variables), contentRead);
  assert.deepEqual(evaluate({ juel: { nodes: [{ identifier: { name: "docs" } }] } }, variables), contentRead);
  assert.deepEqual(evaluate({ juel: { nodes: [{ identifier: { name: "named" } }] } }, variables), contentRead);
  assert.deepEqual(
    evaluate({ juel: { nodes: [{ identifier: { name: "docs" } }, { call: { payload: { receiver: 0, target: "size", args: [] } } }] } }, variables),
    contentRead);
});

test("Simple Boolean takes an opaque value as present, not null and no String", () => {
  const variables = [{ name: "doc", value: opaque("json") }];
  const condition = (body: Json): unknown => evaluate({ simpleBoolean: { body } }, variables);
  assert.deepEqual(condition({ isPresent: { name: "doc" } }), { value: { kind: "boolean", value: true } });
  assert.deepEqual(condition({ isNull: { name: "doc" } }), { value: { kind: "boolean", value: false } });
  assert.deepEqual(condition({ stringEquals: { name: "doc", value: "sha256:00" } }), { value: { kind: "boolean", value: false } });
});
