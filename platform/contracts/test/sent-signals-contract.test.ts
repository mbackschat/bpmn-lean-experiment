/**
 * The contract of a Signal sent by its name: whatever would have kept it to fewer receivers is refused, since it reaches everybody, and an
 * answer tells how many that were.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  InvalidSendRequestError, decodePublicSentSignals, decodeSendSignalRequest, decodeSentSignal, isFinalSignalResult, matchSentSignalPath, matchSentSignalsPath, sentSignalAnswer, sentSignalPath, sentSignalsPath,
  serializeSendSignalRequest,
  type SignalResult,
} from "@bpmn-lean/platform-contracts";

const amount = { name: "amount", value: { kind: "integer", value: 1999 } } as const;
const parts = { name: "parts", value: { kind: "stringList", value: ["a", "b"] } } as const;
const refusal = { outcome: "rejected", code: "broadcast-variables-not-admitted" } as const;

const refused = (request: unknown): string => {
  try {
    decodeSendSignalRequest(request);
  } catch (error: unknown) {
    assert.ok(error instanceof InvalidSendRequestError, String(error));
    return error.message;
  }
  return assert.fail(`taken: ${JSON.stringify(request)}`);
};

test("a request is taken as it was given, and one form of it tells a repeat from another Signal", () => {
  for (const request of [{ name: "price list changed" }, { name: "S", variables: [] }, { name: "S", variables: [amount, parts] }]) assert.deepEqual(decodeSendSignalRequest(request), request);
  const form = (request: Parameters<typeof serializeSendSignalRequest>[0]) => Buffer.from(serializeSendSignalRequest(request)).toString();
  assert.equal(form({ variables: [amount], name: "S" }), form({ name: "S", variables: [amount] }));
  assert.notEqual(form({ name: "S" }), form({ name: "S", variables: [] }));
  for (const name of [undefined, "", "\ud800", "S\u0000"]) assert.match(refused({ name }), /name of the Signal/u);
  for (const variables of [[parts, amount], { amount: { value: 1 } }]) assert.match(refused({ name: "S", variables }), /"variables" must be a list/u);
  assert.match(refused([]), /object/u);
});

test("a member that would keep the Signal to fewer receivers is never dropped in silence", () => {
  const told = (member: string) => refused({ name: "S", [member]: "x" });
  assert.match(told("executionId"), /"executionId".*everybody.*Message/u);
  for (const member of ["tenantId", "withoutTenantId"]) assert.match(told(member), new RegExp(`"${member}".*no tenants.*everybody`, "u"));
  for (const member of ["receivers", "processInstanceId", "businessKey", "match", "matchLocal"]) assert.match(told(member), new RegExp(`"${member}".*Message.*everybody`, "u"));
  assert.match(told("surprise"), /"surprise".*A Signal takes the members \["name","variables"\]/u);
});

const reached = { kind: "broadcast", delivered: 2, started: 1, noLongerWaiting: 0, failed: 0, failedReceivers: [], cutShort: false, startsNotAsked: 0 } as const;
const failures = {
  ...reached, failed: 2, cutShort: true,
  failedReceivers: [{ instance: { processInstanceId: "called", hostingProcessInstanceId: null }, startEventId: null, refusal }, { instance: null, startEventId: "Start", refusal }],
} as const;
const results: readonly (readonly [SignalResult, number, number | null, final: boolean])[] = [
  [reached, 200, null, true],
  [failures, 200, null, true],
  [{ ...reached, delivered: 0, started: 0 }, 200, null, true],
  [{ kind: "tooManyReceivers" }, 422, null, true],
  [{ kind: "refused", refusal }, 422, null, true],
  [{ kind: "instanceSilent" }, 409, null, true],
  [{ kind: "engineUnable", code: "host.population.historyBudget" }, 409, null, true],
  [{ kind: "undecided" }, 503, 5, false],
  [{ kind: "notTaken", code: "host.capacity.queue" }, 503, 5, false],
  [{ kind: "operatorNeeded", code: "host.population.gone" }, 503, null, false],
  [{ kind: "mayHaveBeenDelivered" }, 503, null, true],
];

test("a Signal that was broadcast has the status of success, also where nobody was there and where some failed", () => {
  for (const [result, status, pause, final] of results) {
    assert.deepEqual(sentSignalAnswer(result), { status, ...pause === null ? {} : { retryAfterSeconds: pause } }, result.kind);
    assert.equal(isFinalSignalResult(result), final, result.kind);
  }
});

test("every answer is read back whole, and one that contradicts itself is none", () => {
  const sent = { commandId: "prices-2027-01", sentAt: "2027-01-02T10:00:00.000Z", name: "price list changed" } as const;
  for (const [result] of results) {
    assert.deepEqual(decodeSentSignal({ ...sent, result }), { ...sent, result });
    assert.throws(() => decodeSentSignal({ ...sent, result: { ...result, more: 1 } }), TypeError);
  }
  const [failed] = failures.failedReceivers;
  for (const result of [{ ...reached, delivered: -1 }, { ...reached, failed: 1 }, { ...failures, failed: 1 }, { ...reached, failed: 21, failedReceivers: Array.from({ length: 19 }, () => failed) },
    { ...reached, failed: 21, failedReceivers: Array.from({ length: 22 }, () => failed) },
    { ...reached, failed: 1, failedReceivers: [{ ...failed, startEventId: "Start" }] }, { ...reached, failed: 1, failedReceivers: [{ ...failed, instance: null }] }, { ...reached, cutShort: 1 }]) {
    assert.throws(() => decodeSentSignal({ ...sent, result }), TypeError, JSON.stringify(result).slice(0, 200));
  }
  const many = (named: number) => ({ ...reached, failed: 1_000, failedReceivers: Array.from({ length: named }, () => failed) });
  for (const named of [20, 620, 1_000]) assert.deepEqual(decodeSentSignal({ ...sent, result: many(named) }), { ...sent, result: many(named) }, "it names all, or those for whom it has room");
  const listed = (named: number) => ({ signals: [{ ...sent, result: many(named), sentBy: "shop" }], next: null });
  assert.deepEqual(decodePublicSentSignals(listed(20)), listed(20));
  assert.throws(() => decodePublicSentSignals(listed(21)), TypeError, "a list names the first 20 of each alone");
  const page = { signals: [{ ...sent, result: reached, sentBy: "shop" }], unnamed: 1, next: { sentAt: sent.sentAt, commandId: sent.commandId } };
  assert.deepEqual(decodePublicSentSignals(page), page);
  assert.throws(() => decodePublicSentSignals({ ...page, signals: [{ ...page.signals[0], businessKey: null }] }), TypeError);
});

test("a Signal has an address of its own beside the Messages", () => {
  assert.equal(sentSignalPath("prices 2027/01"), "/api/v1/signals/prices%202027%2F01");
  assert.deepEqual(matchSentSignalPath(sentSignalPath("prices 2027/01")), { commandId: "prices 2027/01" });
  assert.deepEqual([matchSentSignalPath("/api/v1/messages/a"), matchSentSignalsPath("/api/v1/messages", "")], [null, null]);
  assert.deepEqual(matchSentSignalsPath(sentSignalsPath(), ""), { before: null });
});
