import assert from "node:assert/strict";
import { test } from "node:test";

import { DefinitionApiClient, DefinitionApiError } from "../src/definitions-api.ts";
import { lookBeforeDeployingAgain, lookBeforeStartingAgain, sentWithoutIdentity } from "../src/submission-refusal.ts";

const input = { bytes: new Uint8Array([1]), sourceId: "a.bpmn", semanticProfile: "profile" };
const answering = (status: number, code: string) => new DefinitionApiClient("http://localhost", async () =>
  new Response(JSON.stringify({ error: { code, message: "The server's message." } }), { status, headers: { "content-type": "application/json" } }));
const told = async (look: string, api: DefinitionApiClient): Promise<string> => {
  try {
    await sentWithoutIdentity(look, api.deploy(input));
  } catch (error) {
    return (error as Error).message;
  }
  return assert.fail("the submission succeeded");
};

test("a submission that may have taken effect says where to look before it is sent again", async () => {
  assert.equal(await told(lookBeforeDeployingAgain, answering(500, "internalFailure")), `The server's message. ${lookBeforeDeployingAgain}`);
  const unreachable = new DefinitionApiClient("http://localhost", async () => { throw new TypeError("Failed to fetch"); });
  assert.equal(await told(lookBeforeStartingAgain, unreachable), `Failed to fetch. ${lookBeforeStartingAgain}`);
});

test("a refused one says only why, as it did nothing", async () => {
  await assert.rejects(sentWithoutIdentity(lookBeforeDeployingAgain, answering(413, "payloadTooLarge").deploy(input)),
    (error: unknown) => error instanceof DefinitionApiError && error.message === "The server's message.");
});

test("a submission that succeeds is passed on", async () => {
  assert.equal(await sentWithoutIdentity(lookBeforeDeployingAgain, Promise.resolve("deployed")), "deployed");
});
