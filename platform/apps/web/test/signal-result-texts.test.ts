/** What the page says of each result of a Signal: whom it reached, whom it did not, and what the person can do next. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { CompletionRefusalReason, fanOutCutCodes, isEngineRefusalReason, isFinalSignalResult, sentSignalAnswer } from "@bpmn-lean/platform-contracts";
import type { EngineRefusal, SignalResult } from "@bpmn-lean/platform-contracts";

import { failedReceiverText, signalResultText } from "../src/signal-result-texts.ts";

type Broadcast = Extract<SignalResult, { kind: "broadcast" }>;
const broadcast = (over: Partial<Broadcast> = {}): Broadcast =>
  ({ kind: "broadcast", delivered: 0, started: 0, noLongerWaiting: 0, failed: 0, failedReceivers: [], cutShort: false, startsNotAsked: 0, ...over });
const failing = (failed: number): Partial<Broadcast> =>
  ({ failed, failedReceivers: Array.from({ length: Math.min(failed, 20) }, () => ({ instance: null, startEventId: "Start", refusal: { outcome: "rejected", code: null } })) });
/** Each kind once; a new one is missing here until somebody words it. */
const results: Readonly<Record<SignalResult["kind"], SignalResult>> = {
  broadcast: broadcast({ delivered: 2, started: 1 }), tooManyReceivers: { kind: "tooManyReceivers" }, instanceSilent: { kind: "instanceSilent" },
  refused: { kind: "refused", refusal: { outcome: "unsupported", code: "some-code" } }, engineUnable: { kind: "engineUnable", code: "some-code" }, undecided: { kind: "undecided" },
  notTaken: { kind: "notTaken", code: "some-code" }, operatorNeeded: { kind: "operatorNeeded", code: "some-code" }, mayHaveBeenDelivered: { kind: "mayHaveBeenDelivered" },
};

test("only what reached somebody is told as done, and what is still open is never told as a failure", () => {
  for (const result of Object.values(results)) {
    const { tone, text, title } = signalResultText(result);
    const expected = sentSignalAnswer(result).status === 200 ? "done" : isFinalSignalResult(result) && result.kind !== "mayHaveBeenDelivered" ? "nothingChanged" : "open";
    assert.equal(tone, expected, result.kind);
    assert.ok(title.length < 40 && text.endsWith("."), result.kind);
    assert.doesNotMatch(text, /Message/u, result.kind);
  }
  assert.equal(new Set(Object.values(results).map((result) => signalResultText(result).title)).size, Object.keys(results).length, "each result has a title of its own");
});

test("the numbers of a Signal are told one by one, each with its own word for one and for several", () => {
  const text = (over: Partial<Broadcast>) => signalResultText(broadcast(over)).text;
  assert.match(text({ delivered: 1_000, started: 1 }), /^1,000 waiting steps went on with it, and 1 process began\./u);
  assert.match(text({ delivered: 1 }), /^1 waiting step went on with it\./u);
  assert.match(text({ started: 2 }), /^2 processes began\..*The lists show what began about half a minute later\./u);
  assert.doesNotMatch(text({ delivered: 2 }), /half a minute/u);
  assert.match(text({ delivered: 1 }), /whom they reached with Signals of their own/u);
  assert.match(text({ delivered: 1, noLongerWaiting: 1 }), /1 more went on or ended before it came there\./u);
});

test("a Signal that nobody received is finished, kept for nobody, and proves not that nobody waited", () => {
  const { title, tone, text } = signalResultText(broadcast({ noLongerWaiting: 2 }));
  assert.deepEqual([title, tone], ["Nobody received it", "nothingChanged"]);
  for (const words of [" 2 went on or ended before it came there.", "no proof that nobody waited", "is not kept for whoever comes to wait later", "the profile bpmn-2.0.2 takes no Signal by its name", "Compare the name with the process model"]) assert.ok(text.includes(words), words);
});

test("a Signal that somebody did not take is no plain success, and nobody is advised to send it again for them alone", () => {
  for (const over of [{ delivered: 3, ...failing(25) }, { delivered: 1_000, cutShort: true, ...failing(1) }, { started: 1, startsNotAsked: 1 }]) {
    const { title, tone, text } = signalResultText(broadcast(over));
    assert.deepEqual([title, tone], ["Sent, but not everybody took it", "open"]);
    assert.match(text, /reaches everybody who waits by then, and every process that begins with it begins once more\.$/u);
  }
  assert.match(signalResultText(broadcast({ delivered: 3, ...failing(25) })).text, /25 did not take it and stay as they were\. They stand below, at first 20 of them\./u);
  assert.doesNotMatch(signalResultText(broadcast({ delivered: 3, ...failing(20) })).text, /at first 20/u);
  assert.match(signalResultText(broadcast({ delivered: 3, ...failing(1) })).text, /1 did not take it and stays as it was\. It stands below\./u);
  const cut = signalResultText(broadcast({ delivered: 1_000, cutShort: true, ...failing(1) })).text;
  assert.match(cut, /at most 1,000 receivers, and fewer where the IDs are long or many do not take it.*others were left out.*How many is not known/u);
  assert.doesNotMatch(cut, /1 did not take it|First correct/u, "the one that failed stands for all that were left out");
  assert.match(signalResultText(broadcast({ started: 1, startsNotAsked: 1 })).text, /lost the deployed version of 1 process, so nobody knows whether a Signal that a receiver sent should have begun it\./u);
});

test("where failures may have ended the Signal, they are counted and have to be dealt with before it is sent again", () => {
  const text = (failed: number) => signalResultText(broadcast({ delivered: 130, cutShort: true, ...failing(failed) })).text;
  assert.match(text(870), /869 did not take it for a reason of their own\. They stand below, at first 20 of them\./u, "the last one stands for all that were left out");
  assert.match(text(2), /1 did not take it for a reason of its own\. It stands below\./u);
  for (const failed of [2, 870]) assert.match(text(failed), /A new Signal comes to those who failed before it comes to the others, and where they are many it can end at the same place\. So first correct or end the instances below, then send it again\./u);
  for (const failed of [1, 870]) assert.match(text(failed), /Look for those left out among the running instances of the process, where they still wait at the same step\. A process that did not begin has no instance\./u);
  assert.doesNotMatch(signalResultText(broadcast({ delivered: 3, ...failing(25) })).text, /same place|left out/u, "nobody stands behind them");
});

test("whatever does not end by itself says what the person can do next", () => {
  for (const [result, next] of [
    [results.tooManyReceivers, /^Nobody received it and nothing changed\. More than 1,000.*names of their own/u], [results.instanceSilent, /^Nobody received it.*tab Incidents/u],
    [results.engineUnable, /code some-code/u], [{ kind: "engineUnable", code: fanOutCutCodes[2]! }, /so many/u], [results.operatorNeeded, /code some-code.*send the same again/u],
    [results.undecided, /whoever sent it has to send the same again/u], [results.refused, /some-code.*same answer/u],
    [results.mayHaveBeenDelivered, /Look at the instances.*every process that begins with it begins once more/u],
  ] as const) assert.match(signalResultText(result as SignalResult).text, next);
});

test("whoever failed is told with the reason, and the one at which the Signal ended with that", () => {
  const told = (code: string) => failedReceiverText({ outcome: "rejected", code });
  // The engine may have tried this one and had no room for its failure, and it can stand anywhere in the list.
  for (const code of fanOutCutCodes) assert.equal(told(code), "The Signal came to its end at this one.", code);
  assert.match(failedReceiverText({ outcome: "rolledBack", code: null }), /^After this Signal a later step fails\. Tell whoever maintains the process model\.$/u);
});

test("no reason of one receiver is answered by sending again, which would reach all the others once more", () => {
  const refusals: readonly EngineRefusal[] = [
    ...Object.values(CompletionRefusalReason).filter(isEngineRefusalReason).map((reason) => ({ outcome: "rejected", code: "some-code", reason }) as const),
    ...(["rolledBack", "semanticFailure", "unsupported", "rejected"] as const).map((outcome) => ({ outcome, code: null })),
  ];
  for (const refusal of refusals) {
    const text = failedReceiverText(refusal);
    assert.doesNotMatch(text, /\b(?:Send|send|Enter|Hand) /u, `${refusal.reason ?? refusal.outcome}: ${text}`);
    assert.match(text, /Tell who/u, `${refusal.reason ?? refusal.outcome}: ${text}`);
  }
  assert.match(failedReceiverText({ outcome: "rejected", code: "some-code", reason: CompletionRefusalReason.TooManyTimers }),
    /^After this Signal it would wait for more Timers.*Nothing moves only this one on: a new Signal reaches everybody who waits by then\..*some-code\.$/u);
});
