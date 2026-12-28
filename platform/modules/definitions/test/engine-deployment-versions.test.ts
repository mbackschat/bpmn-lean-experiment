/** Which version a deployment's number belongs to: when the engine is asked, for which versions, and what happens where it gives no answer. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { EngineDeploymentVersions } from "@bpmn-lean/platform-definitions";
import type { DefinitionMetadata } from "@bpmn-lean/platform-definitions";

/** `count` registered versions, which the engine holds under a hundred more than their version; none is known here. */
function platform(count: number) {
  const at = { asked: [] as number[], silent: new Set<number>(), unheld: new Set<number>(), known: new Map<number, number>(), whenAsked: () => {}, shown: true };
  const definition = (version: number) => ({
    processId: "Order_Process", version, semanticProfile: "cibseven-2.2.0", source: { kind: "bpmnSource", id: "order.bpmn", sha256: "5f".repeat(32), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
    sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
  }) as DefinitionMetadata;
  const versions = new EngineDeploymentVersions({
    repository: {
      versionOfDeployment: async (_engine, number) => at.known.has(number) ? { processId: "Order_Process", version: at.known.get(number)! } : null,
      listWithoutDeployment: async () => Array.from({ length: count }, (_, index) => count - index).filter((version) => ![...at.known.values()].includes(version)).map(definition),
      recordDeployment: async (_engine, { version }, number) => { at.known.set(number, version); },
    },
    engine: { deploymentNumber: async ({ ref: { version } }) => {
      at.asked.push(version);
      at.whenAsked();
      if (at.silent.has(version)) throw new Error("no Worker answers");
      return at.unheld.has(version) ? null : 100 + version;
    } },
  });
  const of = async (numbers: readonly number[], sendBefore = Infinity) => [...await versions.of({ firstRunId: "run-1", isShown: async () => at.shown }, numbers, sendBefore)].map(([number, { version }]) => [number, version]);
  return { at, versions, of };
}

test("a number is looked up in the engine once, newest versions first, and then known", async () => {
  const { at, versions, of } = platform(35);
  assert.equal(await versions.known("run-1", 130), null);
  assert.deepEqual([await of([130, 100]), at.asked.length], [[[130, 30]], 35], "one that no version has is left out after all were asked");
  assert.deepEqual(await versions.known("run-1", 101), { processId: "Order_Process", version: 1 });
  assert.deepEqual([await of([104, 130, 100]), at.asked.length], [[[104, 4], [130, 30]], 35]);
  const { at: newest, of: ofNewest } = platform(35);
  assert.deepEqual([await ofNewest([134]), newest.asked.length], [[[134, 34]], 10], "the others are not asked for before they are needed");
});

test("a version the engine does not hold keeps nobody else from its number", async () => {
  const { at, of } = platform(3);
  at.unheld.add(3);
  assert.deepEqual(await of([101]), [[101, 1]]);
});

test("where the engine tells no number or the time is over it is thrown, and what it told is kept for the next time", async () => {
  const { at, of } = platform(25);
  at.silent.add(23);
  await assert.rejects(of([101, 100]), /no Worker/u);
  assert.equal(at.known.size, 24, "the others were asked all the same");
  assert.deepEqual(await of([101]), [[101, 1]]);
  at.silent.clear();
  assert.deepEqual(await of([100, 123]), [[123, 23]]);
  const { at: slow, of: ofSlow } = platform(25);
  const now = Date.now;
  slow.whenAsked = () => { Date.now = () => now() + 60_000; };
  try {
    await assert.rejects(ofSlow([101], now() + 1_000), /in time/u);
  } finally {
    Date.now = now;
  }
  assert.equal(slow.known.size, 10);
});

test("no number is kept that another engine may have told", async () => {
  const { at, of } = platform(25);
  at.whenAsked = () => { at.shown = false; };
  await assert.rejects(of([101]), /another engine/u);
  assert.deepEqual([at.asked.length, at.known.size], [10, 0]);
});
