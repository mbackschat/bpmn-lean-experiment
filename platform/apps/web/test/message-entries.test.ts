/** What a person enters for a Message and what is sent for it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { messageOf, noEntries } from "../src/message-entries.ts";
import type { MessageEntries, ValueEntry } from "../src/message-entries.ts";

const value = (name: string, kind: ValueEntry["kind"], text: string, id = 1): ValueEntry => ({ id, name, kind, value: text });
const entries = (over: Partial<MessageEntries>): MessageEntries => ({ ...noEntries, name: "payment received", receivers: "waiting", ...over });

test("the entries become one Message, the same one in whatever order its values were entered", () => {
  const values = [value("total", "integer", " 4711 "), value("note", "string", "4711 "), value("is paid", "boolean", "yes"), value("coupon", "null", "ignored"), value("zero", "integer", "-0")];
  const expected = {
    name: "payment received", receivers: "waiting", businessKey: "ORDER 1", processInstanceId: "i-1", match: [{ name: "customer", value: { kind: "string", value: "" } }],
    variables: [
      { name: "coupon", value: { kind: "null" } }, { name: "is paid", value: { kind: "boolean", value: true } }, { name: "note", value: { kind: "string", value: "4711 " } },
      { name: "total", value: { kind: "integer", value: 4711 } }, { name: "zero", value: { kind: "integer", value: 0 } },
    ],
  };
  const common = { businessKey: " ORDER 1 ", processInstanceId: " i-1 ", match: [value("customer", "string", "")] };
  assert.deepEqual(messageOf(entries({ ...common, variables: values })), expected);
  assert.equal(JSON.stringify(messageOf(entries({ ...common, variables: values.toReversed() }))), JSON.stringify(expected));
  assert.deepEqual(messageOf(entries({})), { name: "payment received", receivers: "waiting" });
});

test("what the chosen receivers do not take is not sent, and nobody is chosen for the person", () => {
  const all = { businessKey: "k", processInstanceId: "i-1", match: [value("", "string", "")], variables: [] };
  assert.deepEqual(messageOf(entries({ ...all, receivers: "start" })), { name: "payment received", receivers: "start", businessKey: "k" });
  assert.deepEqual(messageOf(entries({ ...all, match: [], receivers: "waitingOrStart" })), { name: "payment received", receivers: "waitingOrStart", businessKey: "k" });
  assert.throws(() => messageOf(entries({ receivers: null })), /^TypeError: Choose who may receive the Message\.$/u);
});

test("what is missing or too much is told in a sentence and not sent", () => {
  for (const [over, told] of [
    [{ name: "" }, /Enter the name of the Message/u],
    [{ businessKey: "  " }, /only spaces/u],
    [{ businessKey: "k".repeat(256) }, /1 to 255 characters/u],
    [{ match: [value("", "string", "a")] }, /that the receiver must have a name, or remove it/u],
    [{ variables: [value("a", "string", "1"), value("a", "integer", "1", 2)] }, /Two of the values that the receiver gets have the name a/u],
    [{ variables: [value("total", "integer", "12.5")] }, /total must be a whole number/u],
    [{ variables: [value("total", "integer", "9007199254740992")] }, /total must be a whole number/u],
    [{ variables: [value("total", "integer", "")] }, /total must be a whole number/u],
    [{ match: [value("paid", "boolean", "")] }, /Choose yes or no for paid/u],
    [{ variables: [value("letter", "string", "x".repeat(65_536))] }, /64 KiB/u],
  ] as const) assert.throws(() => messageOf(entries(over)), (error: unknown) => error instanceof TypeError && told.test(error.message), String(told));
});
