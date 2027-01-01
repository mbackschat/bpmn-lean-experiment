/** What a person reads where the browser computes no digest, as it does on a page opened over plain http from another computer. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";

import { DefinitionStartAttempts } from "../src/definition-start-attempt.ts";
import { DefinitionApiClient } from "../src/definitions-api.ts";

const definition = {
  processId: "Order", version: 2, semanticProfile: "profile", sourceOverlay: null,
  source: { kind: "bpmnSource", id: "a.bpmn", sha256: "a".repeat(64), byteLength: 4, declaredEncoding: null, decodedAs: "UTF-8" },
  startCapabilities: { messageStarts: [], timerStarts: [] },
} as const satisfies DeployedDefinitionVersion;

test("a download and a start say that they need https or the platform's own computer", async (t) => {
  Object.defineProperty(globalThis.crypto, "subtle", { value: undefined, configurable: true });
  t.after(() => { Reflect.deleteProperty(globalThis.crypto, "subtle"); });
  const client = new DefinitionApiClient("http://192.0.2.7:3000/", async () => new Response("<a/>", { headers: { "content-type": "application/xml" } }));
  const plain = { message: "Your browser allows this only on a page opened with https, or as localhost on the computer that runs the platform." };
  await assert.rejects(client.getDecisionFile({ processId: "Order", version: 2, name: "rate.dmn", byteLength: 4, sha256: "a".repeat(64) }), plain);
  let sent = 0;
  const api = { start: async () => { sent += 1; throw new Error("unexpected start"); } };
  await assert.rejects(new DefinitionStartAttempts().start(api, definition, { initialVariables: [] }), plain);
  assert.equal(sent, 0);
});
