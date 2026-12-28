import assert from "node:assert/strict";
import { test } from "node:test";

import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationDecision } from "@bpmn-lean/platform-identity-policy";
import { EnginePopulationHttpRoutes, type EnginePopulationFinding } from "@bpmn-lean/platform-operate";

import { knownEngine } from "./support/engine-population-repository-contract.ts";

const address = "http://platform.example/api/v1/engine-population";
const place = { namespace: "default", taskQueue: "bpmn" };
const shown = {
  firstRunId: "run-1", recordedAt: "1970-01-01T00:00:01.000Z", sameSince: "1970-01-01T00:00:02.000Z", runStartedAt: "1970-01-01T00:00:00.500Z",
  seenAt: "1970-01-01T00:00:03.000Z", olderSince: null,
};

async function ask(finding: () => Promise<EnginePopulationFinding>, { permitted = true, url = address, init = {} as RequestInit } = {}) {
  const internal = recordingInternalFailures();
  const response = await new EnginePopulationHttpRoutes({
    actors: { resolveActor: () => ({ id: "someone", groups: [] }) },
    authorization: { decide: () => permitted ? OperationsAuthorizationDecision.Permitted : OperationsAuthorizationDecision.Forbidden },
    population: { look: finding }, address: place, reportInternalFailure: internal.reporter,
  }).handle(new Request(url, init));
  return response === null ? null : { status: response.status, body: await response.json() as { error?: { code: string } }, reports: internal.reports.length };
}
const found = async (): Promise<EnginePopulationFinding> => ({ look: "same", known: knownEngine, failure: null });

test("an operator is told which engine it is, where it is looked for and since when it is known", async () => {
  assert.deepEqual(await ask(found), { status: 200, body: { look: "same", ...place, known: shown }, reports: 0 });
  assert.deepEqual(await ask(async () => ({ look: "absent", known: null, failure: null })), { status: 200, body: { look: "absent", ...place, known: null }, reports: 0 });
});

test("a Temporal that does not answer is an answer, whose cause only the log tells", async () => {
  const answered = await ask(async () => ({ look: "unanswered", known: knownEngine, failure: { error: new Error("private engine detail") } }));
  assert.deepEqual(answered, { status: 200, body: { look: "unanswered", ...place, known: shown }, reports: 1 });
});

test("only the operations group is told, by the exact request, and a store that fails is an internal failure", async () => {
  const refused = async (options: Parameters<typeof ask>[1], finding = found) => {
    const answer = await ask(finding, options);
    return answer && [answer.status, answer.body.error?.code];
  };
  assert.deepEqual(await refused({ permitted: false }), [403, "forbidden"]);
  assert.deepEqual(await refused({ url: `${address}?all=1` }), [400, "invalidRequest"]);
  assert.deepEqual(await refused({ init: { method: "POST" } }), [405, "methodNotAllowed"]);
  assert.deepEqual(await refused({}, async () => { throw new Error("private store detail"); }), [500, "internalFailure"]);
  assert.equal(await refused({ url: "http://platform.example/api/v1/incidents" }), null);
});
