import assert from "node:assert/strict";
import { test } from "node:test";

import { undecidedStartRetrySeconds } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, ProcessInstanceStartResult } from "@bpmn-lean/platform-contracts";

import { DefinitionStartAttempts, keepFailingStart, repeatStartHere, undecidedStart, undecidedStartRepeats } from "../src/definition-start-attempt.ts";
import { OpenRequestKind, OpenRequests, rememberedRequests } from "../src/open-requests.ts";
import { DefinitionApiClient, DefinitionApiError } from "../src/definitions-api.ts";
import { adviseUnlessRefused, lookBeforeDeployingAgain } from "../src/definition-submission-advice.ts";
import { settled } from "./hook-page.ts";

const input = { bytes: new Uint8Array([1]), sourceId: "a.bpmn", semanticProfile: "profile" };
const answering = (status: number, code: string) => new DefinitionApiClient("http://localhost", async () =>
  new Response(JSON.stringify({ error: { code, message: "The server's message.", ...code === "versionPending" ? { definition: { processId: "Process", version: 1 } } : {} } }), { status, headers: { "content-type": "application/json" } }));
const deploying = (api: DefinitionApiClient) => adviseUnlessRefused(lookBeforeDeployingAgain, false, api.deploy(input));
const messageOf = (error: unknown): string => (error as Error).message;

test("a deployment that may have taken effect says where to look before it is sent again", async () => {
  for (const [status, code] of [[409, "versionNotRestorable"], [409, "engineDeploymentsFull"], [409, "versionPending"], [503, "engineVersionsUnavailable"]] as const) {
    assert.equal(await deploying(answering(status, code)).then(() => null, messageOf), "The server's message.", "it says itself what became of it");
  }
  assert.equal(await deploying(answering(500, "internalFailure")).then(() => null, messageOf), `The server's message. ${lookBeforeDeployingAgain}`);
  const unreachable = new DefinitionApiClient("http://localhost", async () => { throw new TypeError("Failed to fetch"); });
  assert.equal(await deploying(unreachable).then(() => null, messageOf), `Failed to fetch. ${lookBeforeDeployingAgain}`);
});

test("a refused one says only why, as it did nothing", async () => {
  await assert.rejects(deploying(answering(413, "payloadTooLarge")),
    (error: unknown) => error instanceof DefinitionApiError && error.message === "The server's message.");
});

const definition = {
  processId: "Process", version: 1, semanticProfile: "profile", sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
  source: { kind: "bpmnSource", id: "a.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
} as const satisfies DeployedDefinitionVersion;
const valued = (value: string) => ({ initialVariables: [{ name: "note", value: { kind: "string" as const, value } }] });
const started: ProcessInstanceStartResult = { status: "started", contentCompared: true, instance: { processInstanceId: "I", definition } };
const rejected: ProcessInstanceStartResult = { status: "rejected", definition, failure: { code: "definition-not-deployed", evidence: "not registered" } };

/** One page whose server gives `answers` in turn, and the identities that it was sent. */
function page(...answers: ReadonlyArray<ProcessInstanceStartResult | Error>) {
  const left = [...answers];
  const sent: string[] = [];
  const waits: number[] = [];
  let made = 0;
  const attempts = new DefinitionStartAttempts(() => `start-${made += 1}`, async (seconds) => { waits.push(seconds); });
  let told = 0;
  const start = (value: string, version = 1) => attempts.start({
    start: async (_definition, startId) => {
      sent.push(startId);
      const answer = left.shift();
      if (answer instanceof Error || answer === undefined) throw answer;
      return answer;
    },
  }, { ...definition, version }, valued(value), () => { told += 1; }).then(({ status }) => status, messageOf);
  return { sent, waits, start, toldUndecided: () => told };
}
const unanswered = new DefinitionApiError(500, "internalFailure", "No answer in time.");

test("a start keeps its identity until its instance is known, and the next one gets another", async () => {
  const { sent, start } = page(unanswered, new TypeError("Failed to fetch"), started, started);
  assert.equal(await start("a"), `No answer in time. ${repeatStartHere("start-1")}`);
  assert.equal(await start("a"), `Failed to fetch. ${repeatStartHere("start-1")}`);
  assert.equal(await start("a"), "started");
  assert.equal(await start("a"), "started");
  assert.deepEqual(sent, ["start-1", "start-1", "start-1", "start-2"]);
});

test("a start that the engine refused has used its identity up, so the same values start anew under another", async () => {
  const { sent, start } = page({ status: "refused", definition, refusal: null }, rejected, started);
  assert.deepEqual([await start("a"), await start("a"), await start("a")], ["refused", "rejected", "started"]);
  assert.deepEqual(sent, ["start-1", "start-2", "start-2"]);
});

test("a start the engine keeps failing at is never to be started anew, and starting it again here repeats it", async () => {
  const failing = new DefinitionStartAttempts(() => "start-1").start(answering(503, "startFailing"), definition, valued("a")).then(() => null, messageOf);
  assert.equal(await failing, `The server's message. ${keepFailingStart("start-1")}`);
  assert.match(keepFailingStart("start-1"), /^Do not start it anew/u);
  assert.match(keepFailingStart("start-1"), /gives the same instance and no second one/u);
  assert.match(keepFailingStart("start-1"), /Give the operations group/u);
  assert.doesNotMatch(keepFailingStart("start-1"), /which is a new start|look for the instance/u);
  const { sent, start } = page(new DefinitionApiError(503, "startFailing", "It fails."), started);
  assert.equal(await start("a"), `It fails. ${keepFailingStart("start-1")}`);
  assert.equal(await start("a"), "started");
  assert.deepEqual(sent, ["start-1", "start-1"]);
});

const undecided = new DefinitionApiError(503, "startUndecided", "It cannot be confirmed yet.");

test("a start whose outcome is open is repeated by itself with the same identity until its instance is known", async () => {
  const { sent, waits, start, toldUndecided } = page(undecided, undecided, started, started);
  assert.equal(await start("a"), "started");
  assert.equal(toldUndecided(), 2);
  assert.deepEqual([sent, waits], [["start-1", "start-1", "start-1"], [undecidedStartRetrySeconds, undecidedStartRetrySeconds]]);
  await start("a");
  assert.equal(sent.at(-1), "start-2");
  assert.equal(toldUndecided(), 2, "a start that is answered at once is not told as open");
});

test("the page stops repeating a start and then tells that its outcome is unknown, not that it failed", async () => {
  const asked = Array.from({ length: undecidedStartRepeats + 1 }, () => undecided);
  const { sent, waits, start } = page(...asked, started);
  assert.equal(await start("a"), undecidedStart("start-1"));
  assert.deepEqual([sent.length, waits.length], [undecidedStartRepeats + 1, undecidedStartRepeats]);
  assert.match(undecidedStart("start-1"), /^It is not known yet whether the instance was started\. That does not mean that the start failed/u);
  assert.match(undecidedStart("start-1"), /gives the same instance and no second one/u);
  assert.doesNotMatch(undecidedStart("start-1"), /URL|startId/u);
  assert.equal(await start("a"), "started");
  assert.equal(new Set(sent).size, 1);
});

test("no advice after an open outcome leads to a second instance, and each names the start for whoever has to look it up", () => {
  for (const advice of [repeatStartHere, undecidedStart, keepFailingStart]) {
    const text = advice("the-start-id");
    assert.match(text, /gives the same instance and no second one/u);
    assert.match(text, /the start ID the-start-id\.$/u);
    assert.doesNotMatch(text, /if there is none|reload the page and start/u);
  }
  for (const advice of [repeatStartHere, undecidedStart]) {
    assert.match(advice(""), /also where Operations does not list it/u);
    assert.match(advice(""), /in another tab or browser, a start is a new one and may give a second instance/u);
  }
});

test("a start that waits for an operator is told in the server's words alone, also after another answer, and keeps its identity", async () => {
  const waiting = new DefinitionApiError(503, "operatorNeeded", "The start is stored and was not sent to the engine.");
  const { sent, waits, start } = page(waiting, unanswered, waiting, started);
  assert.equal(await start("a"), waiting.message);
  assert.equal(await start("a"), `No answer in time. ${repeatStartHere("start-1")}`);
  assert.equal(await start("a"), waiting.message);
  assert.equal(await start("a"), "started");
  assert.deepEqual([new Set(sent).size, waits], [1, []]);
});

test("another answer to a repeat of an open start is told as after any repeat", async () => {
  const { sent, start } = page(undecided, new DefinitionApiError(404, "notFound", "Not found."), undecided, new DefinitionApiError(503, "startFailing", "It fails."));
  assert.equal(await start("a"), `Not found. ${repeatStartHere("start-1")}`);
  assert.equal(await start("a"), `It fails. ${keepFailingStart("start-1")}`);
  assert.equal(new Set(sent).size, 1);
});

test("a start whose ID belongs to another one is told in the server's words and by its ID, without the advice to send it again", async () => {
  const held = new DefinitionApiError(409, "conflict", "This start ID was already used by another person.");
  let kept: string | null = null;
  const storage = { getItem: () => kept, setItem: (_key: string, value: string) => { kept = value; } };
  const answers = [unanswered, held, undecided, held, unanswered, started];
  const api = { start: async (): Promise<ProcessInstanceStartResult> => {
    const answer = answers.shift()!;
    if (answer instanceof Error) throw answer;
    return answer;
  } };
  const attempts = new DefinitionStartAttempts(() => "start-1", async () => undefined, new OpenRequests(storage));
  const start = () => attempts.start(api, definition, valued("a")).then(({ status }) => status, messageOf);
  const marks = () => [attempts.requests, new OpenRequests(storage)].map((requests) => requests.open(OpenRequestKind.Start, definition).map(({ id, taken }) => [id, taken]));
  await start();
  assert.deepEqual(marks(), [[["start-1", undefined]], [["start-1", undefined]]]);
  assert.equal(await start(), `${held.message} The start ID is start-1.`);
  assert.deepEqual(marks(), [[["start-1", true]], [["start-1", true]]], "it stays, since it may have been this person's own, and says what sending it again brings");
  assert.equal(await start(), `${held.message} The start ID is start-1.`, "also where the page repeated it by itself");
  await start();
  assert.deepEqual(marks()[0], [["start-1", true]], "an answer that never came changes nothing of that");
  assert.equal(await start(), "started");
  assert.deepEqual(marks(), [[], []]);
});

test("a changed form is another start", async () => {
  const { sent, start } = page(unanswered, started);
  await start("a");
  assert.equal(await start("b"), "started");
  assert.deepEqual(sent, ["start-1", "start-2"]);
});

test("a start without an instance keeps its identity while other values and another version are started", async () => {
  const { sent, start } = page(unanswered, started, unanswered, started, started);
  await start("a");
  assert.equal(await start("b"), "started");
  await start("a", 2);
  assert.equal(await start("a"), "started");
  assert.equal(await start("a", 2), "started");
  assert.deepEqual(sent, ["start-1", "start-2", "start-3", "start-1", "start-3"]);
});

test("the page remembers as many starts without an instance as it says, the oldest yielding first", async () => {
  assert.match(repeatStartHere("start-1"), new RegExp(`the last ${rememberedRequests} starts`, "u"));
  const { sent, start } = page();
  const values = Array.from({ length: rememberedRequests }, (_, index) => `v${index}`);
  for (const value of [...values, "v0", "one more", "v0", "v1"]) await start(value);
  // Sending "v0" again made it the youngest, so "v1" gave way.
  assert.deepEqual(sent.slice(rememberedRequests), ["start-1", `start-${rememberedRequests + 1}`, "start-1", `start-${rememberedRequests + 2}`]);
});

test("a late answer to a start ends no later one of the same values", async () => {
  const sent: string[] = [];
  const waiting: ((answer: ProcessInstanceStartResult) => void)[] = [];
  let made = 0;
  const attempts = new DefinitionStartAttempts(() => `start-${made += 1}`);
  const start = () => attempts.start({
    start: (_definition, startId) => {
      sent.push(startId);
      return new Promise((resolve) => { waiting.push(resolve); });
    },
  }, definition, valued("a"));
  // One after the other, since the digests of two are computed beside each other and the second can be there first.
  const first = start();
  await settled();
  const repeated = start();
  await settled();
  waiting[0]!(started);
  await first;
  const next = start();
  await settled();
  waiting[1]!(started);
  await repeated;
  const nextRepeated = start();
  await settled();
  for (const answer of waiting) answer(started);
  await Promise.all([next, nextRepeated]);
  assert.deepEqual(sent, ["start-1", "start-1", "start-2", "start-2"]);
});

test("a rejection does not end a start whose first sending may still be on its way", async () => {
  const { sent, start } = page(unanswered, rejected, new DefinitionApiError(404, "notFound", "Not found."), started);
  await start("a");
  assert.equal(await start("a"), "rejected");
  assert.equal(await start("a"), `Not found. ${repeatStartHere("start-1")}`);
  assert.equal(await start("a"), "started");
  assert.equal(new Set(sent).size, 1);
  assert.equal(await page(new DefinitionApiError(404, "notFound", "Not found.")).start("a"), "Not found.");
});

test("a start that the server could not read as a command says only why, as nothing was started", async () => {
  const attempts = new DefinitionStartAttempts(() => "start-1");
  assert.equal(await attempts.start(answering(422, "invalidRequest"), definition, valued("a")).then(() => null, messageOf), "The server's message.");
});

test("an undecided start whose repeat by the page is rejected keeps its identity, also over a reload", async () => {
  let kept: string | null = null;
  const storage = { getItem: () => kept, setItem: (_key: string, value: string) => { kept = value; } };
  let sendings = 0;
  let isEarlierOpen = false;
  const api = {
    start: async (): Promise<ProcessInstanceStartResult> => {
      if ((sendings += 1) === 1) throw new DefinitionApiError(503, "startUndecided", "It cannot be confirmed yet.");
      return rejected;
    },
  };
  const attempts = new DefinitionStartAttempts(() => "start-1", async () => undefined, new OpenRequests(storage));
  await attempts.start(api, definition, valued("a"), undefined, () => { isEarlierOpen = true; });
  assert.deepEqual([new OpenRequests(storage).open(OpenRequestKind.Start, definition).map(({ id }) => id), isEarlierOpen], [["start-1"], true]);
});

test("of two sendings under way, the one that gets no answer keeps the start open, whatever the other is told and when", async () => {
  for (const order of [["rejected", "lost"], ["lost", "rejected"]] as const) {
    const ends: { answer: (result: ProcessInstanceStartResult) => void; lose: () => void }[] = [];
    let kept: string | null = null;
    const storage = { getItem: () => kept, setItem: (_key: string, value: string) => { kept = value; } };
    const attempts = new DefinitionStartAttempts(() => "start-1", undefined, new OpenRequests(storage));
    const api = { start: () => new Promise<ProcessInstanceStartResult>((resolve, reject) => { ends.push({ answer: resolve, lose: () => { reject(unanswered); } }); }) };
    // Each is taken up at once, since one of them fails before the other is answered.
    const send = () => attempts.start(api, definition, valued("a")).then(({ status }) => status, messageOf);
    const sendings = [send()];
    await settled();
    sendings.push(send());
    await settled();
    for (const told of order) {
      if (told === "rejected") ends[0]!.answer(rejected);
      else ends[1]!.lose();
      await settled();
    }
    await Promise.all(sendings);
    assert.equal(attempts.requests.open(OpenRequestKind.Start, definition).length, 1, order.join(" then "));
    assert.equal(new OpenRequests(storage).open(OpenRequestKind.Start, definition).length, 1, order.join(" then "));
  }
});
