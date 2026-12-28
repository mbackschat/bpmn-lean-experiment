import assert from "node:assert/strict";
import { test } from "node:test";

import type { DeployedDefinitionVersion, ProcessInstanceStartResult } from "@bpmn-lean/platform-contracts";

import { DefinitionStartAttempt, repeatStartHere } from "../src/definition-start-attempt.ts";
import { DefinitionApiClient, DefinitionApiError } from "../src/definitions-api.ts";
import { adviseUnlessRefused, lookBeforeDeployingAgain } from "../src/submission-refusal.ts";

const input = { bytes: new Uint8Array([1]), sourceId: "a.bpmn", semanticProfile: "profile" };
const answering = (status: number, code: string) => new DefinitionApiClient("http://localhost", async () =>
  new Response(JSON.stringify({ error: { code, message: "The server's message." } }), { status, headers: { "content-type": "application/json" } }));
const deploying = (api: DefinitionApiClient) => adviseUnlessRefused(lookBeforeDeployingAgain, false, api.deploy(input));
const messageOf = (error: unknown): string => (error as Error).message;

test("a deployment that may have taken effect says where to look before it is sent again", async () => {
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
const started: ProcessInstanceStartResult = { status: "started", instance: { processInstanceId: "I", definition } };
const rejected: ProcessInstanceStartResult = { status: "rejected", definition, failure: { code: "definition-not-deployed", evidence: "not registered" } };

/** One page whose server gives `answers` in turn, and the identities that it was sent. */
function page(...answers: ReadonlyArray<ProcessInstanceStartResult | Error>) {
  const left = [...answers];
  const sent: string[] = [];
  let made = 0;
  const attempt = new DefinitionStartAttempt(() => `start-${made += 1}`);
  const start = (value: string) => attempt.start({
    start: async (_definition, startId) => {
      sent.push(startId);
      const answer = left.shift();
      if (answer instanceof Error || answer === undefined) throw answer;
      return answer;
    },
  }, definition, valued(value)).then(({ status }) => status, messageOf);
  return { sent, start };
}
const unanswered = new DefinitionApiError(500, "internalFailure", "No answer in time.");

test("a start keeps its identity until its instance is known, and the next one gets another", async () => {
  const { sent, start } = page(unanswered, new TypeError("Failed to fetch"), started, started);
  assert.equal(await start("a"), `No answer in time. ${repeatStartHere}`);
  assert.equal(await start("a"), `Failed to fetch. ${repeatStartHere}`);
  assert.equal(await start("a"), "started");
  assert.equal(await start("a"), "started");
  assert.deepEqual(sent, ["start-1", "start-1", "start-1", "start-2"]);
});

test("a changed form is another start", async () => {
  const { sent, start } = page(unanswered, started);
  await start("a");
  assert.equal(await start("b"), "started");
  assert.deepEqual(sent, ["start-1", "start-2"]);
});

test("a rejection does not end a start whose first sending may still be on its way", async () => {
  const { sent, start } = page(unanswered, rejected, new DefinitionApiError(404, "notFound", "Not found."), started);
  await start("a");
  assert.equal(await start("a"), "rejected");
  assert.equal(await start("a"), `Not found. ${repeatStartHere}`);
  assert.equal(await start("a"), "started");
  assert.equal(new Set(sent).size, 1);
  assert.equal(await page(new DefinitionApiError(404, "notFound", "Not found.")).start("a"), "Not found.");
});
