import assert from "node:assert/strict";
import { test } from "node:test";

import {
  decodeInstanceReleaseApiResponse, decodeInstanceReleaseRequest, decodePublicUnknownInstances, decodeUnknownInstancesApiResponse, instanceReleasePath,
  matchInstanceReleasePath, matchUnknownInstancesPath, maximumCountedHistories, unknownInstancesPath,
} from "@bpmn-lean/platform-contracts";

const at = "2026-12-28T10:00:00.000Z";
const releaseId = "0d9f6b54-6f0e-4a5b-9a53-0c1d2e3f4a5b";
const instance = (processInstanceId: string) => ({
  processInstanceId, definition: { processId: "Order_Process", version: 1, source: { kind: "bpmnSource", id: "order.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: null }, semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null },
});
const unknown = (id: string) => ({ instance: instance(id), cause: "tooEarly", unknownSince: at, lastReadAt: null, releasableFrom: at });
const release = { releaseId, actorId: "operator", recordedAt: at, instances: 2, temporalPutBack: false };
const list = { population: "same", olderSince: null, withoutEnd: 5, unknown: 1, tooEarly: 1, instances: [unknown("one")], unreadable: 0, releases: [release], unreadableReleases: 0, runningAgain: { count: 1, first: [instance("two")] } };

test("the list names the unknown instances only where Temporal shows the platform's engine", () => {
  for (const told of [list, { ...list, olderSince: at }, { ...list, unknown: 2, unreadable: 1 }, { ...list, unreadableReleases: 19 }, ...["other", "absent", "ended", "unanswered"].map((population) => ({ ...list, population, instances: [] }))]) {
    assert.deepEqual(decodePublicUnknownInstances(told), told);
  }
  const offered = (count: number) => Array.from({ length: count }, (_, index) => unknown(String(index)));
  const many = { ...list, withoutEnd: 500, unknown: 500 };
  for (const told of [{ ...many, instances: offered(200) }, { ...many, instances: offered(200), unreadable: 300 }, { ...many, instances: offered(199), unreadable: 301 }, { ...many, instances: [], unreadable: 500 }]) {
    assert.deepEqual(decodePublicUnknownInstances(told), told, "records that cannot be read take no place of the 200");
  }
  for (const wrong of [
    { ...many, instances: offered(201) }, { ...many, instances: offered(200), unreadable: 301 }, { ...many, instances: offered(199) }, { ...many, instances: offered(1), unreadable: 199 },
    { ...list, population: "copy" }, { ...list, population: "other" }, { ...list, instances: [] }, { ...list, unknown: 6 }, { ...list, unreadableReleases: 20 }, { ...list, unreadableReleases: -1 }, { ...list, unreadableReleases: undefined }, { ...list, unreadable: 1 }, { ...list, population: "other", instances: [], unreadable: 1 }, { ...list, tooEarly: 2 }, { ...list, withoutEnd: maximumCountedHistories + 1 },
    { ...list, instances: [{ ...unknown("one"), cause: "gone" }] }, { ...list, instances: [{ ...unknown("one"), workflowId: "one" }] }, { ...list, runningAgain: { count: 1, first: [] } },
    { ...list, releases: Array(21).fill(release) }, { ...list, releases: [{ ...release, instances: 201 }] }, { ...list, releases: [{ ...release, releaseId: "last" }] }, { ...list, more: true },
  ]) assert.throws(() => decodePublicUnknownInstances(wrong), TypeError);
  assert.deepEqual(decodeUnknownInstancesApiResponse({ error: { code: "forbidden", message: "no" } }), { error: { code: "forbidden", message: "no" } });
});

test("a release names 1 to 200 instances, each once, and confirms the older state or leaves that out", () => {
  const ids = Array.from({ length: 200 }, (_, index) => `instance-${index}`);
  for (const request of [{ processInstanceIds: ["one"] }, { processInstanceIds: ids, temporalPutBack: true }]) assert.deepEqual(decodeInstanceReleaseRequest(request), request);
  for (const wrong of [
    {}, { processInstanceIds: [] }, { processInstanceIds: [...ids, "one more"] }, { processInstanceIds: ["one", "one"] }, { processInstanceIds: [""] }, { processInstanceIds: ["\ud800"] },
    { processInstanceIds: "one" }, { processInstanceIds: ["one"], temporalPutBack: false }, { processInstanceIds: ["one"], actorId: "somebody" },
  ]) assert.throws(() => decodeInstanceReleaseRequest(wrong), TypeError);
});

test("the answer to a release is the release, why nothing was released, or an error", () => {
  for (const answer of [
    { releaseId, recordedAt: at, released: 200 },
    { refused: { reason: "unknownInstancesChanged", changed: ["known", "ended", "released", "tooRecent", "unrecorded", "unreadable"].map((why) => ({ processInstanceId: why, why })) } },
    ...["other", "absent", "ended"].map((population) => ({ refused: { reason: "populationNotConfirmed", population } })),
    { refused: { reason: "temporalStateOlder", olderSince: at } },
    { error: { code: "engineUnanswered", message: "no answer" } }, { error: { code: "conflict", message: "another release" } },
  ]) assert.deepEqual(decodeInstanceReleaseApiResponse(answer), answer);
  for (const wrong of [
    { releaseId, recordedAt: at, released: 0 }, { releaseId, recordedAt: at }, { refused: { reason: "unknownInstancesChanged", changed: [] } },
    { refused: { reason: "unknownInstancesChanged", changed: [{ processInstanceId: "one", why: "lost" }] } }, { refused: { reason: "populationNotConfirmed", population: "same" } },
    { refused: { reason: "populationNotConfirmed", population: "unanswered" } }, { refused: { reason: "temporalStateOlder" } }, { refused: { reason: "other" } }, { error: { code: "notFound", message: "no" } },
  ]) assert.throws(() => decodeInstanceReleaseApiResponse(wrong), TypeError);
});

test("the paths take no query, and a release has a UUID", () => {
  assert.equal(matchUnknownInstancesPath(unknownInstancesPath()), true);
  assert.equal(matchUnknownInstancesPath("/api/v1/unknown-instances/releases"), false);
  assert.throws(() => matchUnknownInstancesPath(`${unknownInstancesPath()}?all=1`), TypeError);
  assert.equal(matchInstanceReleasePath(instanceReleasePath(releaseId)), releaseId);
  assert.equal(matchInstanceReleasePath(unknownInstancesPath()), null);
  for (const path of [`${instanceReleasePath(releaseId)}?force=1`, "/api/v1/unknown-instances/releases/", instanceReleasePath(releaseId).toUpperCase().replace("/API/V1/UNKNOWN-INSTANCES/RELEASES/", "/api/v1/unknown-instances/releases/")]) {
    assert.throws(() => matchInstanceReleasePath(path), TypeError);
  }
});
