/** Which version a deployment's number belongs to: when the engine is asked, for which versions, and what happens where it gives no or another answer. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { EngineDeploymentVersions, SqliteDefinitionRepository } from "@bpmn-lean/platform-definitions";
import type { DefinitionDeploymentNumberRepository } from "@bpmn-lean/platform-definitions";

/** `count` registered versions in local mode's store, which the engine holds under a hundred more than their version. */
async function platform(count: number) {
  const at = { asked: [] as number[], silent: new Set<number>(), numbers: new Map<number, number | null>(), whenAsked: () => {}, shown: true };
  const repository = new SqliteDefinitionRepository(":memory:");
  const deploy = async () => {
    const definition = await repository.allocateNext({
      processId: "Order_Process", semanticProfile: "cibseven-2.2.0", source: { kind: "bpmnSource", id: "order.bpmn", sha256: "5f".repeat(32), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
      sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
    }, null, []);
    await repository.recordEngineRegistration(definition, { state: "registered" });
    at.numbers.set(definition.version, 100 + definition.version);
  };
  for (let version = 1; version <= count; version += 1) await deploy();
  const written: string[] = [];
  const watched: DefinitionDeploymentNumberRepository = {
    versionOfDeployment: async (engine, number) => await repository.versionOfDeployment(engine, number),
    listWithoutDeployment: async (engine) => await repository.listWithoutDeployment(engine),
    recordDeployment: async (engine, reference, number) => { written.push(`${String(reference.version)} is ${String(number)}`); await repository.recordDeployment(engine, reference, number); },
    forgetDeployment: async (engine, reference) => { written.push(`${String(reference.version)} is gone`); await repository.forgetDeployment(engine, reference); },
    unregisteredVersion: async (processId, sha256) => await repository.unregisteredVersion(processId, sha256),
  };
  const versions = new EngineDeploymentVersions({ repository: watched, engine: { deploymentNumber: async ({ ref: { version } }) => {
    at.asked.push(version);
    at.whenAsked();
    if (at.silent.has(version)) throw new Error("no Worker answers");
    return at.numbers.get(version) ?? null;
  } } });
  /** The version of each number that is told, and whether an answer is missing. */
  const of = async (numbers: readonly number[], sendBefore = Infinity) => {
    const { versions: told, failure } = await versions.of({ firstRunId: "run-1", isShown: async () => at.shown }, numbers, sendBefore);
    return [Object.fromEntries([...told].map(([number, { version }]) => [number, version])), failure === null ? null : String((failure.error as Error).message)];
  };
  const known = async (number: number) => (await versions.known("run-1", number))?.version ?? null;
  return { at, written, deploy, of, known };
}

test("a number is looked for among all versions once, newest first, and then the engine confirms its version alone", async () => {
  const { at, written, of, known } = await platform(35);
  assert.equal(await known(130), null);
  assert.deepEqual([await of([130, 100]), at.asked.length], [[{ 130: 30 }, null], 35], "one that no version has is left out after all were asked");
  assert.deepEqual([await known(101), written.length], [1, 35]);
  at.asked.length = 0;
  assert.deepEqual([await of([104, 130]), at.asked, written.length], [[{ 104: 4, 130: 30 }, null], [4, 30], 35], "and nothing is written again");
  const newest = await platform(35);
  assert.deepEqual([await newest.of([134]), newest.at.asked.length], [[{ 134: 34 }, null], 10], "the others are not asked for before they are needed");
});

test("a number that an older Temporal gave out again names the version that has it now", async () => {
  const { at, written, deploy, of, known } = await platform(2);
  assert.deepEqual(await of([102, 101]), [{ 101: 1, 102: 2 }, null]);
  at.numbers.set(2, null);
  await deploy();
  at.numbers.set(3, 102);
  written.length = 0;
  assert.deepEqual(await of([102]), [{ 102: 3 }, null]);
  assert.deepEqual([written, await known(102), await known(101)], [["2 is gone", "3 is 102"], 3, 1]);
  at.numbers.set(1, 102);
  at.numbers.set(3, 101);
  assert.deepEqual(await of([101, 102]), [{ 101: 3, 102: 1 }, null], "also where both were given to others");
  at.numbers.set(1, null);
  assert.deepEqual([await of([102]), await known(102)], [[{}, null], null], "and one that nobody has any more names none");
});

test("a remembered number that the engine does not confirm now is not used", async () => {
  const { at, of, known } = await platform(3);
  await of([101, 102, 103]);
  at.silent.add(2);
  assert.deepEqual(await of([101, 102]), [{ 101: 1 }, "no Worker answers"], "and holds up no other");
  assert.equal(await known(102), 2, "without an answer nothing is forgotten");
});

test("a version the engine does not hold keeps nobody else from its number, and is asked for again after ten minutes", async () => {
  const { at, of } = await platform(3);
  at.numbers.set(3, null);
  assert.deepEqual(await of([101]), [{ 101: 1 }, null]);
  at.asked.length = 0;
  assert.deepEqual([await of([100]), at.asked], [[{}, null], []]);
  const now = Date.now;
  Date.now = () => now() + 601_000;
  try {
    assert.deepEqual([await of([100]), at.asked], [[{}, null], [3]]);
  } finally {
    Date.now = now;
  }
});

test("where the engine tells no number or the time is over that is said, and what it told is kept for the next time", async () => {
  const { at, written, of } = await platform(25);
  at.silent.add(23);
  assert.deepEqual(await of([101, 100]), [{ 101: 1 }, "no Worker answers"]);
  assert.equal(written.length, 24, "the others were asked all the same");
  assert.deepEqual(await of([101]), [{ 101: 1 }, null]);
  at.silent.clear();
  assert.deepEqual(await of([100, 123]), [{ 123: 23 }, null]);
  const slow = await platform(25);
  const now = Date.now;
  slow.at.whenAsked = () => { Date.now = () => now() + 60_000; };
  try {
    const [told, failure] = await slow.of([101], now() + 1_000);
    assert.deepEqual(told, {});
    assert.match(String(failure), /in time/u);
  } finally {
    Date.now = now;
  }
  assert.equal(slow.written.length, 10);
});

test("no number is kept or used that another engine may have told", async () => {
  const { at, written, of } = await platform(25);
  at.whenAsked = () => { at.shown = false; };
  const [told, failure] = await of([125]);
  assert.deepEqual([told, at.asked.length, written], [{}, 10, []]);
  assert.match(String(failure), /another engine/u);
});
