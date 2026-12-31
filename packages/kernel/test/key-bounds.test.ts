/**
 * A program's bounds hold a text (`Bounds.textBytes`) and a name, key or identifier (`Bounds.keyBytes`) each to its own
 * figure. Both are 1,024 bytes by default, so only a program that gives them two figures shows which one a check reads.
 * Map keys, digests, handler texts, thrown codes, an issuing user's identifiers, and the users, groups, business keys and
 * modeled correlation keys a model states or computes are names; a String is a text wherever it stands, an Error's message
 * and a comma-separated list of names included.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";

import {
  activity, append, base, callWork, catchEvent, channel, computed, criterion, definitionRef, end, flow, juel, literalValue, message, qName,
  replace, serviceWork, start, structuredMapping, task, text, userWork, variable, wired, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const key = 1024;
const longer = 8192;
const defaultBounds = (base().options as { bounds: Json }).bounds;
/** Texts longer than names, and names longer than texts. */
const longTexts: Json = { ...defaultBounds, textBytes: longer, keyBytes: key };
const longKeys: Json = { ...defaultBounds, textBytes: key, keyBytes: longer };

const string = (bytes: number): Json => ({ kind: "string", value: "v".repeat(bytes) });
const map = (name: string, value: Json): Json => ({ kind: "map", value: [{ name, value }] });
const opaque = (bytes: number): Json => ({ kind: "opaque", type: "file", digest: "d".repeat(bytes), size: 1 });

const userTask = wired(task(activity("T", userWork()))(base()));

/** What starting the User Task with `value`, issued by `userId`, answers under `bounds`: its refusal code, or `null`. */
function started(bounds: Json, value: Json, issuer: Json = { userId: "alice" }): string | null {
  const program = decodeProgram(withOptions(userTask, { bounds, submission: "installsVariables", undeclaredWrite: "atInstanceRoot" }));
  assert.ok(program.ok, program.ok ? "" : program.refusal);
  const input = stimulusFromJson({ kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "x", value }], issuer });
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  const outcome = step(program.value, null, input.value[1]);
  if (outcome.ok) return null;
  assert.equal(outcome.failure.tag, "rejected");
  return (outcome.failure as { code: string }).code;
}

test("a longer text bound lengthens Strings, not Map keys, digests or an issuer's identifiers", () => {
  const outside = "value-outside-domain";
  assert.equal(started(longTexts, string(longer)), null);
  assert.equal(started(longTexts, string(longer + 1)), outside);
  assert.equal(started(longTexts, map("k".repeat(key), string(longer))), null);
  assert.equal(started(longTexts, map("k".repeat(key + 1), string(1))), outside);
  assert.equal(started(longTexts, opaque(key)), null);
  assert.equal(started(longTexts, opaque(key + 1)), outside);
  assert.equal(started(longTexts, string(1), { userId: "u".repeat(key), groupIds: ["g".repeat(key)] }), null);
  assert.equal(started(longTexts, string(1), { userId: "u".repeat(key + 1) }), "issuer-outside-domain");
  assert.equal(started(longTexts, string(1), { userId: "alice", groupIds: ["g".repeat(key + 1)] }), "issuer-outside-domain");
});

test("a longer key bound lengthens Map keys, digests and an issuer's identifiers, not Strings", () => {
  assert.equal(started(longKeys, string(key + 1)), "value-outside-domain");
  assert.equal(started(longKeys, map("k".repeat(longer), string(key))), null);
  assert.equal(started(longKeys, opaque(longer)), null);
  assert.equal(started(longKeys, string(1), { userId: "u".repeat(longer) }), null);
});

/** The admission refusal of `program` under `bounds`, or `null`. */
function refused(bounds: Json, program: Json, options: Json = {}): string | null {
  const decoded = decodeProgram(wired(withOptions(program, { ...options, bounds })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return admit(decoded.value);
}

const thrown = (record: Json): Json => replace(base(), "E", end("E", record));
const error = (code: string, message: string): Json => thrown({ error: { payload: { code, message: text(message) } } });
const escalation = (code: string): Json => thrown({ escalation: { payload: { code } } });

function declared(name: string): Json {
  const work = serviceWork() as { service: { payload: Json } };
  const implementation = { family: "javaClass", text: name, topic: null, errorDefinitions: [] };
  return task(activity("T", { service: { payload: { ...work.service.payload, declared: implementation } } }))(base());
}
const listening = (name: string): Json => task(activity("T", "manual", { listeners: [{ event: "end", implementation: {
  handler: { payload: { family: "javaClass", text: name, delegateRoot: null, fields: [] } } } }] }))(base());
const parameter = (name: string): Json => task(activity("T", serviceWork(), { inputs: [structuredMapping("x", [
  { value: { body: { literal: { value: { kind: "boolean", value: true } } } } },
  { map: { entries: [{ key: name, keyValue: literalValue({ kind: "string", value: name }), value: 0 }] } },
])] }))(base());

test("admission holds handler texts, structured keys and thrown codes to the key bound, and an Error's message to the text bound", () => {
  assert.equal(refused(longTexts, error("c".repeat(key), "m".repeat(longer))), null);
  assert.equal(refused(longTexts, error("c", "m".repeat(longer + 1))), "throw.error.textOutsideDomain");
  assert.equal(refused(longTexts, error("c".repeat(key + 1), "m")), "throw.error.textOutsideDomain");
  assert.equal(refused(longTexts, escalation("c".repeat(key))), null);
  assert.equal(refused(longTexts, escalation("c".repeat(key + 1))), "throw.escalation.codeOutsideDomain");
  assert.notEqual(refused(longTexts, declared("h".repeat(key))), "work.service.implementationTooLong");
  assert.equal(refused(longTexts, declared("h".repeat(key + 1))), "work.service.implementationTooLong");
  assert.notEqual(refused(longTexts, listening("h".repeat(key))), "listener.execution.handlerTooLong");
  assert.equal(refused(longTexts, listening("h".repeat(key + 1))), "listener.execution.handlerTooLong");
});

test("a thrown code stays a value too, so a longer key bound alone does not lengthen it", () => {
  // A catcher's code variable writes the code as a String (CIB-EXT-0028).
  assert.equal(refused(longKeys, error("c".repeat(key + 1), "m")), "throw.error.textOutsideDomain");
  assert.equal(refused(longKeys, escalation("c".repeat(key + 1))), "throw.escalation.codeOutsideDomain");
});

test("a structured parameter's key is held to the key bound", () => {
  const built: Json = { evaluator: "juel", structuredParameters: "built" };
  assert.notEqual(refused(longTexts, parameter("k".repeat(key)), built), "mapping.structuredParameter.bounds");
  assert.equal(refused(longTexts, parameter("k".repeat(key + 1)), built), "mapping.structuredParameter.bounds");
});

/** Any JUEL options a site below needs. */
const underJuel: Json = {
  evaluator: "juel", calledBusinessKey: "evaluated", signalNames: "addresses", branchSchedule: "declarationDepthFirst", signalPayload: "variables",
};

/** What starting `program` with the variable `x` answers under `longTexts`: the open waits' details, or the failure. */
function run(program: Json, x: Json): unknown {
  const decoded = decodeProgram(wired(withOptions(program, { ...underJuel, bounds: longTexts })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  const input = stimulusFromJson({ kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "x", value: x }] });
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  const outcome = step(decoded.value, null, input.value[1]);
  return outcome.ok ? valuesOf(outcome.value.openItems).map((item) => (item.kind as unknown as { detail?: Json }).detail) : { ...outcome.failure };
}

const tooLong = { tag: "unsupported", code: "identifier-bound" };
const opening = (fields: Json): Json => task(activity("T", userWork(fields)))(base());
const x = computed(variable("x"));
/** `${x.concat('')}`, the same text by way of the evaluator's own result check, which `${x}` does not pass. */
const evaluated = (name = "x"): Json => juel(
  { identifier: { name } }, { stringLiteral: { value: "" } }, { call: { payload: { receiver: 0, target: "concat", args: [1] } } });
/** `${x.substring(0,20)}`. */
const cut = juel({ identifier: { name: "x" } }, { integer: { digits: "0" } }, { integer: { digits: "20" } },
  { call: { payload: { receiver: 0, target: "substring", args: [1, 2] } } });

test("a computed assignee is held to the key bound however its expression is written, and a task's name to the text bound", () => {
  for (const source of [x, computed(evaluated())]) {
    assert.deepEqual((run(opening({ assignee: source }), string(key)) as Json[])[0]!["assignee"], "v".repeat(key));
    assert.deepEqual(run(opening({ assignee: source }), string(key + 1)), tooLong);
    assert.deepEqual((run(opening({ name: source }), string(longer)) as Json[])[0]!["name"], "v".repeat(longer));
  }
});

test("a name cut from a longer text stays possible", () => {
  assert.deepEqual((run(opening({ assignee: computed(cut) }), string(longer)) as Json[])[0]!["assignee"], "v".repeat(20));
});

test("each candidate is held to the key bound, a comma-separated text of them and a List's sum to their own bounds", () => {
  const names = (bytes: number): string[] => ["a", "b", "c"].map((letter) => letter.repeat(bytes));
  const [fit, over] = [names(key), names(key + 1)];
  for (const field of ["candidateUsers", "candidateGroups"]) {
    for (const value of [(all: string[]): Json => ({ kind: "string", value: all.join(",") }), (all: string[]): Json => ({ kind: "stringList", value: all })]) {
      assert.deepEqual((run(opening({ [field]: [x] }), value(fit)) as Json[])[0]![field], fit);
      assert.deepEqual(run(opening({ [field]: [x] }), value(["a", over[1]!])), tooLong);
    }
  }
});

const calling = (businessKey: Json): Json => {
  const called = withFlows(
    append(task(activity("T", callWork({ businessKeys: [businessKey] })))(base()),
      start("CS"), activity("CT", userWork(), { incoming: [], outgoing: [] }), end("CE")),
    flow("CS_out", "CS", "CT"), flow("CE_in", "CT", "CE"));
  return { ...called, processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true,
    declarations: [], priorities: { job: null, task: null }, listeners: [] }] };
};
const signalling = (businessKey: Json): Json => thrown({ signal: { payload: {
  signalRef: qName("Sig"), name: text("S"), payload: [], businessKey, asynchronous: false } } });

test("a computed business key, a Call's or a thrown Signal's, is held to the key bound", () => {
  for (const program of [calling, signalling]) {
    for (const source of [variable("x"), evaluated()]) {
      assert.ok(Array.isArray(run(program(source), string(key))), program.name);
      assert.deepEqual(run(program(source), string(key + 1)), tooLong);
    }
  }
});

test("admission holds a stated user, group and business key to the key bound, and a task's name to none", () => {
  const stated = (bytes: number): Json => text(`a,${"g".repeat(bytes)}`);
  const literal = (bytes: number): Json => literalValue(string(bytes));
  for (const [program, code] of [
    [(bytes: number) => opening({ assignee: text("a".repeat(bytes)) }), "work.user.assignee"],
    [(bytes: number) => opening({ candidateUsers: [stated(bytes)] }), "work.user.candidateUsers"],
    [(bytes: number) => opening({ candidateGroups: [stated(bytes)] }), "work.user.candidateGroupExpression"],
    [(bytes: number) => calling(literal(bytes)), "value.outsideDomain"],
    [(bytes: number) => signalling(literal(bytes)), "value.outsideDomain"],
  ] as const) {
    assert.equal(refused(longTexts, program(key), underJuel), null, code);
    assert.equal(refused(longTexts, program(key + 1), underJuel), code);
  }
  assert.equal(refused(longTexts, opening({ name: text("n".repeat(longer)) }), underJuel), null);
});
