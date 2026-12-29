/** What a server remembers of the engine's deployments, so that a deployment asks only for those it does not know yet. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { EngineHost } from "@bpmn-lean/engine-api";
import { EngineSightingKind, createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";

const { RegisteredVersions } = await import(new URL("../dist/registered-versions.js", import.meta.url).href) as typeof import("../src/registered-versions.ts");

const label = (version: number) => ({
  definition: { ref: { definitionKey: "P", version, sha256: "a".repeat(64) }, profile: "profile", sourceOverlay: null }, decisionFiles: [],
});

/** An engine with `count` deployments, whose reads are recorded; the Workflows of `lost` ones are gone, and `unlabelled` ones name no version. */
function engine(count: number, lost: readonly number[] = [], unlabelled: readonly number[] = []) {
  const state = { count, run: "first", hidden: false, deployed: new Map<number, string>(), asked: [] as number[], atOnce: 0, most: 0 };
  const { host } = createMemoryEngineHostRuntime();
  const population: EngineHost["population"] = {
    ...host.population,
    sighting: async () => {
      if (state.hidden) throw new Error("no right to read");
      return { kind: EngineSightingKind.Running, firstRunId: state.run, runStartedMs: 0, historyLength: 1 };
    },
    deploymentIds: async () => Array.from({ length: state.count }, (_, index) => index + 1),
    labelled: async (deploymentId) => {
      state.asked.push(deploymentId);
      state.most = Math.max(state.most, state.atOnce += 1);
      await new Promise(setImmediate);
      state.atOnce -= 1;
      return lost.includes(deploymentId) || deploymentId > state.count ? null : { deploymentId, runId: state.deployed.get(deploymentId) ?? state.run, label: unlabelled.includes(deploymentId) ? null : label(deploymentId) };
    },
  };
  return { state, versions: new RegisteredVersions({ ...host, population }) };
}

test("a deployment is read once, at most ten at a time, and one whose Workflow is gone each time", async () => {
  const { state, versions } = engine(25, [7]);
  const { versions: told, unreadable } = await versions.all(Infinity);
  assert.deepEqual([told.length, told.at(-1), unreadable, state.most],
    [24, { processId: "P", semanticProfile: "profile", sourceOverlay: null, deploymentId: 25, version: 25, sourceSha256: "a".repeat(64), decisionFiles: [] }, [7], 10]);
  state.count = 26;
  state.asked = [];
  assert.equal((await versions.all(Infinity)).versions.length, 25);
  assert.deepEqual(state.asked, [25, 7, 26], "the newest one proves the others");
});

test("a deployment that names no version is read once too, and proves the others where it is the newest", async () => {
  const { state, versions } = engine(3, [], [1, 3]);
  assert.deepEqual((await versions.all(Infinity)).unreadable, [1, 3]);
  state.asked = [];
  const { versions: told, unreadable } = await versions.all(Infinity);
  assert.deepEqual([told.map(({ version }) => version), unreadable, state.asked], [[2], [1, 3], [3]]);
});

test("nothing remembered is told of a Temporal put back to an older state, although it is the same engine", async () => {
  const { state, versions } = engine(4);
  await versions.all(Infinity);
  // It lost the last two and gave their numbers out again, the last one to the very version that had it.
  state.deployed.set(3, "later").set(4, "later");
  state.asked = [];
  await versions.all(Infinity);
  assert.deepEqual(state.asked, [4, 1, 2, 3, 4]);
  state.count = 2;
  state.asked = [];
  assert.deepEqual((await versions.all(Infinity)).versions.map(({ version }) => version), [1, 2]);
});

test("another engine under the same address is read anew, and one that changed during the question answers nothing", async () => {
  const { state, versions } = engine(2);
  await versions.all(Infinity);
  state.run = "second";
  state.asked = [];
  await versions.all(Infinity);
  assert.deepEqual(state.asked, [2, 1, 2]);
  const during = engine(1);
  const reading = during.versions.all(Infinity);
  during.state.run = "second";
  await assert.rejects(reading, /another engine/u);
});

test("an engine that does not say which one it is tells its versions, and one that does is still told apart", async () => {
  const { state, versions } = engine(2);
  state.hidden = true;
  assert.equal((await versions.all(Infinity)).versions.length, 2);
  state.asked = [];
  await versions.all(Infinity);
  assert.deepEqual(state.asked, [2]);
  state.run = "second";
  state.asked = [];
  await versions.all(Infinity);
  assert.deepEqual(state.asked, [2, 1, 2]);
});

test("a question under way leaves out no version when another one finds the memory outdated", async () => {
  const { state, versions } = engine(12);
  await versions.all(Infinity);
  state.count = 40;
  const long = versions.all(Infinity);
  while (state.asked.at(-1) !== 22) await new Promise(setImmediate);
  state.deployed.set(22, "later");
  const [first, second] = await Promise.all([long, versions.all(Infinity)]);
  assert.deepEqual([first.versions.length, second.versions.length], [40, 40]);
});

test("what was read before the time ended is not asked for again", async () => {
  const { state, versions } = engine(30);
  const clock = Date.now;
  let now = 0;
  Date.now = () => now += 1;
  try {
    await assert.rejects(versions.all(3), /in time/u);
  } finally {
    Date.now = clock;
  }
  assert.equal(state.asked.length, 20);
  state.asked = [];
  assert.equal((await versions.all(Infinity)).versions.length, 30);
  assert.equal(state.asked.length, 11);
});
