import assert from "node:assert/strict";
import { test } from "node:test";

import type { PublicInstanceSearch } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationDecision } from "@bpmn-lean/platform-identity-policy";
import { InstanceSearchHttpRoutes } from "@bpmn-lean/platform-operate";

const address = "http://platform.example/api/v1/instance-search";
const told: PublicInstanceSearch = { looking: true, searchedAt: null, versions: [], moreVersions: false, startedByEngine: 0, undecided: 3, takenUp: 0, foreign: 0 };

async function ask(tell: () => Promise<PublicInstanceSearch>, { permitted = true, url = address, init = {} as RequestInit } = {}) {
  const internal = recordingInternalFailures();
  const response = await new InstanceSearchHttpRoutes({
    actors: { resolveActor: () => ({ id: "someone", groups: [] }) },
    authorization: { decide: () => permitted ? OperationsAuthorizationDecision.Permitted : OperationsAuthorizationDecision.Forbidden },
    search: { tell }, reportInternalFailure: internal.reporter,
  }).handle(new Request(url, init));
  return response === null ? null : { status: response.status, body: await response.json() as { error?: { code: string } }, reports: internal.reports.length };
}

test("the operations group is told how far the search is, by the exact request alone", async () => {
  assert.deepEqual(await ask(async () => told), { status: 200, body: told, reports: 0 });
  const refused = async (options: Parameters<typeof ask>[1], tell = async () => told) => {
    const answer = await ask(tell, options);
    return answer && [answer.status, answer.body.error?.code, answer.reports];
  };
  assert.deepEqual(await refused({ permitted: false }), [403, "forbidden", 0]);
  assert.deepEqual(await refused({ url: `${address}?all=1` }), [400, "invalidRequest", 0]);
  assert.deepEqual(await refused({ init: { method: "POST" } }), [405, "methodNotAllowed", 0]);
  assert.deepEqual(await refused({}, async () => { throw new Error("private store detail"); }), [500, "internalFailure", 1]);
  assert.equal(await refused({ url: "http://platform.example/api/v1/incidents" }), null);
});
