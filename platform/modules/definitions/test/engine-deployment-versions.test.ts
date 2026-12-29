/** Which stored version a deployment's number belongs to: what the engine is asked, and what happens where it gives no or another answer. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { RegisteredDefinitionVersion } from "@bpmn-lean/platform-engine-gateway";
import { EngineDeploymentVersions, SqliteDefinitionRepository } from "@bpmn-lean/platform-definitions";

const processId = "Order_Process";
const table = { name: "rate.dmn", sha256: "7a".repeat(32), byteLength: 1, decisions: [] };

/** `count` registered versions in local mode's store, which the engine holds under a hundred more than their version. */
async function platform(count: number) {
  const at = { asked: [] as number[], recorded: new Map<number, number | null>(), unrecorded: false, silent: new Set<number>(), held: new Map<number, RegisteredDefinitionVersion | null>(), whenAsked: () => {}, shown: true };
  const repository = new SqliteDefinitionRepository(":memory:");
  const told = (version: number, deploymentId: number, changed: Partial<RegisteredDefinitionVersion> = {}): RegisteredDefinitionVersion =>
    ({ processId, version, deploymentId, semanticProfile: "cibseven-2.2.0", sourceOverlay: null, sourceSha256: "5f".repeat(32), decisionFiles: [table.sha256], ...changed });
  const store = async (state: "registered" | "pending" = "registered") => {
    const definition = await repository.allocateNext({
      processId, semanticProfile: "cibseven-2.2.0", source: { kind: "bpmnSource", id: "order.bpmn", sha256: "5f".repeat(32), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
      sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
    }, null, [table]);
    if (state === "registered") await repository.recordEngineRegistration(definition, { state });
    at.held.set(100 + definition.version, told(definition.version, 100 + definition.version));
  };
  for (let version = 1; version <= count; version += 1) await store();
  const versions = new EngineDeploymentVersions({ repository, engine: { deployedVersion: async (deploymentId) => {
    at.asked.push(deploymentId);
    at.whenAsked();
    if (at.silent.has(deploymentId)) throw new Error("no Worker answers");
    return at.held.get(deploymentId) ?? null;
  }, recordedVersion: async ({ version }) => {
    if (at.unrecorded) throw new Error("no record was told");
    const deploymentId = at.recorded.get(version);
    return deploymentId === undefined ? null : { deploymentId };
  } } });
  /** The version of each number that is told, and whether an answer is missing. */
  const of = async (numbers: readonly number[], sendBefore = Infinity) => {
    const { versions: found, failure } = await versions.of({ firstRunId: "run-1", isShown: async () => at.shown }, numbers, sendBefore);
    return [Object.fromEntries([...found].map(([number, { version }]) => [number, version])), failure === null ? null : String((failure.error as Error).message)];
  };
  const known = async (number: number) => (await versions.known("run-1", number))?.version ?? null;
  return { at, told, store, of, known };
}

test("the engine is asked for each number alone, each time, and its answer is remembered", async () => {
  const { at, of, known } = await platform(35);
  assert.equal(await known(130), null);
  assert.deepEqual([await of([130, 200]), at.asked], [[{ 130: 30 }, null], [130, 200]], "one that the engine does not tell is left out");
  assert.deepEqual([await known(130), await known(101)], [30, null]);
  assert.deepEqual([await of([130]), at.asked.length], [[{ 130: 30 }, null], 3]);
});

test("a number that an older Temporal gave out again names the version that has it now", async () => {
  const { at, told, of, known } = await platform(3);
  assert.deepEqual(await of([101, 102]), [{ 101: 1, 102: 2 }, null]);
  at.held.set(101, told(3, 101)).set(102, told(1, 102));
  assert.deepEqual([await of([101, 102]), await known(101), await known(102)], [[{ 101: 3, 102: 1 }, null], 3, 1]);
  at.held.set(102, null);
  assert.deepEqual([await of([102]), await known(102)], [[{}, null], null], "and one that nobody can tell names none");
});

test("a deployment that no longer tells its version counts as the remembered one while the engine's record of that one names its number", async () => {
  const { at, of, known } = await platform(3);
  await of([101, 102]);
  at.held.clear();
  at.recorded.set(1, 101).set(2, 102).set(3, 103);
  assert.deepEqual(await of([101, 102, 103]), [{ 101: 1, 102: 2 }, null], "without a remembered one no other version is tried");
  at.unrecorded = true;
  assert.deepEqual([await of([102]), await known(102)], [[{}, "no record was told"], 2], "nothing is used or forgotten without an answer");
  at.unrecorded = false;
  at.recorded.set(1, null).set(2, 104);
  assert.deepEqual([await of([101, 102]), await known(101), await known(102)], [[{}, null], null, null], "a record of another number, or of a refusal, disproves it");
});

test("only the version with the very files that the engine names counts, and only once it is registered", async () => {
  const { at, told, store, of } = await platform(4);
  await store("pending");
  at.held.set(101, told(1, 101, { decisionFiles: ["0".repeat(64)] })).set(102, told(2, 102, { sourceSha256: "0".repeat(64) }))
    .set(103, told(9, 103)).set(104, told(4, 104, { processId: "Another_Process" }));
  assert.deepEqual(await of([101, 102, 103, 104, 105]), [{}, null]);
});

test("where the engine does not tell a version or the time is over that is said, and nothing is forgotten", async () => {
  const { at, of, known } = await platform(25);
  await of([102]);
  at.silent.add(102);
  assert.deepEqual(await of([101, 102, 103]), [{ 101: 1, 103: 3 }, "no Worker answers"], "and holds up no other");
  assert.equal(await known(102), 2);
  const now = Date.now;
  at.whenAsked = () => { Date.now = () => now() + 60_000; };
  try {
    const [found, failure] = await of(Array.from({ length: 12 }, (_, index) => 110 + index), now() + 1_000);
    assert.equal(Object.keys(found as object).length, 10);
    assert.match(String(failure), /in time/u);
  } finally {
    Date.now = now;
  }
});

test("no version is remembered or used that another engine may have told", async () => {
  const { at, of, known } = await platform(25);
  at.whenAsked = () => { at.shown = false; };
  const [found, failure] = await of([125]);
  assert.deepEqual([found, await known(125)], [{}, null]);
  assert.match(String(failure), /another engine/u);
});
