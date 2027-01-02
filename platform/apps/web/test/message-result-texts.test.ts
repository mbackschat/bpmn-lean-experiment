/** What the page says of each result of a Message: what happened, and what the person can do next. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { isFinalMessageResult, messageReceivers, sentMessageAnswer } from "@bpmn-lean/platform-contracts";
import type { MessageReceivers, MessageResult } from "@bpmn-lean/platform-contracts";

import { messageResultText } from "../src/message-result-texts.ts";

const instance = { processInstanceId: "order-1", hostingProcessInstanceId: "order-1" };
const refusal = { outcome: "rejected", code: "some-code" } as const;
/** Each kind once; a new one is missing here until somebody words it. */
const results: Readonly<Record<MessageResult["kind"], MessageResult>> = {
  delivered: { kind: "delivered", instance }, started: { kind: "started", instance }, noReceiver: { kind: "noReceiver" }, severalReceivers: { kind: "severalReceivers" },
  noLongerWaiting: { kind: "noLongerWaiting", instance }, instanceFull: { kind: "instanceFull", instance }, instanceSilent: { kind: "instanceSilent", instance },
  engineUnable: { kind: "engineUnable", code: "host.population.historyBudget" }, refused: { kind: "refused", instance, refusal }, undecided: { kind: "undecided" },
  notTaken: { kind: "notTaken", code: "some-code" }, operatorNeeded: { kind: "operatorNeeded", code: "some-code" }, mayHaveBeenDelivered: { kind: "mayHaveBeenDelivered", instance: null },
};
const textOf = (result: MessageResult, receivers: MessageReceivers = "waiting") => messageResultText({ receivers, result });

test("only what did something is told as done, and what is still open is never told as a failure", () => {
  for (const result of Object.values(results)) {
    const { tone, text, title } = textOf(result);
    const expected = sentMessageAnswer(result).status === 200 ? "done" : isFinalMessageResult(result) && result.kind !== "mayHaveBeenDelivered" ? "nothingChanged" : "open";
    assert.equal(tone, expected, result.kind);
    assert.ok(title.length < 40 && text.endsWith("."), result.kind);
  }
  for (const kind of ["undecided", "notTaken"] as const) assert.match(textOf(results[kind]).text, /^This is no failure: .*twice\.$/u);
  // The list shows one without an answer as undecided, also where it never reached the engine, and the platform keeps no value to send it with.
  assert.match(textOf(results.undecided).text, /does not send the Message again by itself.*whoever sent it has to send the same again/u);
  assert.equal(new Set(Object.values(results).map((result) => textOf(result).title)).size, Object.keys(results).length, "each result has a title of its own");
});

test("whatever does not end by itself says what the person can do next", () => {
  for (const [result, next] of [
    [results.severalReceivers, /Enter something that only one of them has.*send the Message again/u], [results.noLongerWaiting, /If a step still needs the Message, send it again/u],
    [results.instanceFull, /look at it before you send the Message again/u], [results.instanceSilent, /tab Incidents.*look at it before you send the Message again/u],
    [results.engineUnable, /narrow the search/u], [{ kind: "engineUnable", code: "host.population.deploymentLost" }, /deployed that process again, send the Message again/u],
    [{ kind: "engineUnable", code: "new-code" }, /code new-code/u], [results.operatorNeeded, /code some-code.*send the same again/u],
    [results.mayHaveBeenDelivered, /Look at the instance.*could do the same a second time/u], [results.refused, /some-code.*same answer/u],
    [{ kind: "refused", instance: null, refusal: { outcome: "rolledBack", code: null, reason: "valueTooLarge" } }, /Enter a shorter one/u],
    [{ kind: "refused", instance: null, refusal: { outcome: "rejected", code: "message-payload-required" } }, /remove the data output/u],
  ] as const) assert.match(textOf(result as MessageResult).text, next);
  for (const receivers of messageReceivers) {
    const { text } = textOf(results.noReceiver, receivers);
    assert.equal(text.includes("no instance waits"), receivers !== "start");
    assert.equal(text.includes("no deployed process begins"), receivers !== "waiting");
    assert.match(text, /profile bpmn-2\.0\.2 takes no Message by its name/u);
  }
  assert.match(textOf(results.started, "waitingOrStart").text, /^No instance waited/u);
  assert.match(textOf({ kind: "delivered", instance, signalsUnderWay: true }).text, /Signals that this step sent are still on their way/u);
});
