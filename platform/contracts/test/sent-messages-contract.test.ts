/**
 * The contract of a Message sent by its name: what a sender may say, which sentence it hears for a member nobody knows, CIB Seven's own
 * names among them, and the status of every result.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  InvalidSendMessageRequestError, decodePublicSentMessages, decodeSendMessageRequest, decodeSentMessage, isFinalMessageResult, matchSentMessagePath, matchSentMessagesPath, sentMessageAnswer, sentMessagePath, sentMessagesPath,
  type MessageResult,
} from "@bpmn-lean/platform-contracts";

const text = (value: string) => ({ kind: "string", value }) as const;
const instance = { processInstanceId: "called", hostingProcessInstanceId: "order-1" };
const refusal = { outcome: "rejected", code: "message-payload-required" } as const;

const whole = {
  name: "Payment received", receivers: "waiting", businessKey: "ORDER-4711", processInstanceId: "order-1",
  match: [{ name: "order", value: text("4711") }, { name: "paid", value: { kind: "boolean", value: false } }],
  matchLocal: [{ name: "item", value: { kind: "integer", value: 2 } }, { name: "note", value: { kind: "null" } }],
  variables: [{ name: "amount", value: { kind: "integer", value: 1999 } }, { name: "parts", value: { kind: "stringList", value: ["a", "b"] } }],
} as const;

const refused = (request: unknown): string => {
  try {
    decodeSendMessageRequest(request);
  } catch (error: unknown) {
    assert.ok(error instanceof InvalidSendMessageRequestError, String(error));
    return error.message;
  }
  return assert.fail(`taken: ${JSON.stringify(request)}`);
};

test("a request is taken as it was given, with everything or with its name and its receivers alone", () => {
  assert.deepEqual(decodeSendMessageRequest(whole), whole);
  for (const receivers of ["waitingOrStart", "waiting", "start"]) assert.deepEqual(decodeSendMessageRequest({ name: "M", receivers }), { name: "M", receivers });
  assert.deepEqual(decodeSendMessageRequest({ name: "M", receivers: "waiting", variables: [] }), { name: "M", receivers: "waiting", variables: [] });
});

test("a request that could reach another instance than its sender meant is refused with what to do instead", () => {
  const base = { name: "M", receivers: "waiting" };
  assert.match(refused({ name: "M" }), /receivers.*"waitingOrStart", "waiting" or "start"/u);
  assert.match(refused({ ...base, receivers: "all" }), /receivers/u);
  assert.match(refused({ receivers: "waiting" }), /name/u);
  assert.match(refused({ ...base, name: "" }), /name/u);
  for (const name of ["\ud800", "\u0000paid", "paid\u0000"]) assert.match(refused({ ...base, name }), /name/u);
  assert.match(refused({ ...base, receivers: "waitingOrStart", processInstanceId: "i" }), /processInstanceId.*"waiting"/u);
  assert.match(refused({ ...base, receivers: "start", match: whole.match }), /match.*"start"/u);
  assert.match(refused({ ...base, receivers: "start", matchLocal: whole.matchLocal }), /matchLocal.*"start"/u);
  assert.match(refused({ ...base, match: [{ name: "parts", value: { kind: "stringList", value: [] } }] }), /match\[0\].*list/u);
  assert.match(refused({ ...base, businessKey: "" }), /1 to 255/u);
  assert.match(refused({ ...base, businessKey: "k".repeat(256) }), /1 to 255/u);
  const [amount, parts] = whole.variables;
  for (const variables of [[parts, amount], [amount, amount], {}, [{ name: "a" }], [{ name: "a", value: { kind: "double", value: 1.5 } }]]) {
    assert.match(refused({ ...base, variables }), /variables/u);
  }
  for (const nothing of [null, [], "M", 1]) assert.match(refused(nothing), /object/u);
});

test("a member nobody knows is named, and for one of CIB Seven's the sentence says what to send instead", () => {
  const base = { name: "M", receivers: "waiting" };
  const told = (member: string) => refused({ ...base, [member]: true });
  assert.match(told("surprise"), /"surprise"/u);
  for (const [member, ours] of [["messageName", "name"], ["correlationKeys", "match"], ["localCorrelationKeys", "matchLocal"], ["processVariables", "variables"]] as const) {
    assert.match(told(member), new RegExp(`"${member}".*"${ours}"`, "u"));
  }
  for (const member of ["processVariablesLocal", "processVariablesToTriggeredScope", "all", "tenantId", "withoutTenantId", "resultEnabled", "variablesInResultEnabled"]) {
    const sentence = told(member);
    assert.ok(sentence.includes(`"${member}"`) && sentence.includes("has no such member"), sentence);
  }
  assert.match(refused({ messageName: "M" }), /"messageName".*"name"/u, "said before what is missing");
  assert.ok(told("x".repeat(5_000)).length < 300);
});

const results: readonly (readonly [MessageResult, number, number | null, final: boolean])[] = [
  [{ kind: "delivered", instance }, 200, null, true],
  [{ kind: "started", instance, signalsUnderWay: true }, 200, null, true],
  [{ kind: "noReceiver" }, 409, null, true],
  [{ kind: "severalReceivers" }, 409, null, true],
  [{ kind: "noLongerWaiting", instance: { ...instance, hostingProcessInstanceId: null } }, 409, null, true],
  [{ kind: "instanceFull", instance }, 409, null, true],
  [{ kind: "instanceSilent", instance: null }, 409, null, true],
  [{ kind: "engineUnable", code: "host.population.historyBudget" }, 409, null, true],
  [{ kind: "refused", instance: null, refusal }, 422, null, true],
  [{ kind: "undecided" }, 503, 5, false],
  [{ kind: "notTaken", code: "host.capacity.queue" }, 503, 5, false],
  [{ kind: "operatorNeeded", code: "host.population.gone" }, 503, null, false],
  [{ kind: "mayHaveBeenDelivered", instance: null }, 503, null, true],
];

test("only a Message that was delivered or started something has a status of success, and only where the same request helps a pause is named", () => {
  for (const [result, status, pause, final] of results) {
    assert.deepEqual(sentMessageAnswer(result), { status, ...pause === null ? {} : { retryAfterSeconds: pause } }, result.kind);
    assert.equal(isFinalMessageResult(result), final, result.kind);
  }
});

test("every answer is read back whole, and one with more, less or another kind is none", () => {
  const sent = { commandId: "payment-1", sentAt: "2027-01-01T10:00:00.000Z", name: "Payment received", receivers: "waiting" } as const;
  for (const [result] of results) {
    assert.deepEqual(decodeSentMessage({ ...sent, result }), { ...sent, result });
    assert.throws(() => decodeSentMessage({ ...sent, result: { ...result, more: 1 } }), TypeError);
  }
  for (const wrong of [{ ...sent }, { ...sent, result: { kind: "delivered" } }, { ...sent, result: { kind: "lost" } }, { ...sent, sentAt: "today", result: { kind: "undecided" } },
    { ...sent, result: { kind: "delivered", instance, signalsUnderWay: false } }]) {
    assert.throws(() => decodeSentMessage(wrong), TypeError);
  }
});

test("an identifier of 1 to 255 characters has an address of its own", () => {
  for (const commandId of ["payment-88123", "a/b ü", "😀".repeat(255)]) {
    assert.deepEqual(matchSentMessagePath(sentMessagePath(commandId)), { commandId });
  }
  assert.equal(matchSentMessagePath("/api/v1/messages"), null);
  assert.equal(matchSentMessagePath("/api/v1/messages/a/b"), null);
  for (const path of ["/api/v1/messages/", "/api/v1/messages/%ff", "/api/v1/messages/%00payment", "/api/v1/messages/payment%00", `/api/v1/messages/${"x".repeat(256)}`]) assert.throws(() => matchSentMessagePath(path), TypeError);
  assert.throws(() => sentMessagePath("x".repeat(256)), TypeError);
});

test("the address of the list keeps any place, and its answer is a page in order", () => {
  const place = { sentAt: "2027-01-01T10:00:00.000Z", commandId: "a,b&c/%\u{1F4B6}\u00e9" };
  const address = new URL(`https://platform.test${sentMessagesPath(place)}`);
  assert.deepEqual(matchSentMessagesPath(address.pathname, address.search), { before: place });
  assert.deepEqual(matchSentMessagesPath("/api/v1/messages", ""), { before: null });
  assert.equal(matchSentMessagesPath("/api/v1/messages/a", ""), null);
  assert.throws(() => matchSentMessagesPath("/api/v1/messages", "?after=a"), InvalidSendMessageRequestError);

  const one = (sentAt: string, over: object = {}) => ({ commandId: "a", sentAt, sentBy: "shop", name: "paid", receivers: "waiting", businessKey: "", result: { kind: "undecided" }, ...over });
  const [late, early] = [one("2027-01-01T10:00:00.001Z"), one("2027-01-01T10:00:00.000Z", { businessKey: null })];
  const page = { messages: [late, early], unnamed: 1, next: place };
  assert.deepEqual(decodePublicSentMessages(page), page);
  assert.deepEqual(decodePublicSentMessages({ messages: [], next: null }), { messages: [], next: null });
  for (const wrong of [
    { ...page, messages: [early, late] }, { ...page, messages: Array.from({ length: 50 }, () => late) }, { ...page, unnamed: 0 }, { messages: [], next: "" },
    { messages: [{ ...late, sentBy: "" }], next: null }, { messages: [{ ...late, content: "secret" }], next: null },
  ]) assert.throws(() => decodePublicSentMessages(wrong));
});
