import assert from "node:assert/strict";

import type { PublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";
import type { InstanceSearchRepository, InstanceSearchState } from "@bpmn-lean/platform-operate";

export const orderVersion = (version: number, sha256 = "5f".repeat(32)): PublicationDefinitionIdentity =>
  ({ ref: { definitionKey: "Order_Process", version, sha256 }, profile: "cibseven-2.2.0", sourceOverlay: null });

const state: InstanceSearchState = {
  firstRunId: "run-1", searchedToEpochMs: null, dailyAtEpochMs: null, foreign: 0, away: true, round: { beganAtEpochMs: 1_000, fromEpochMs: null, page: "cGFnZQ==", foreign: 2 },
  restsUntilEpochMs: 1_000,
};
const searched: InstanceSearchState = { ...state, searchedToEpochMs: 1_000, dailyAtEpochMs: 1_000, foreign: 3, away: false, round: null, restsUntilEpochMs: 601_000 };

/**
 * What both stores do from an empty search on: one writer of each revision, whole changes only, and what is told of the
 * instances. `register` makes one of them an instance that Operate holds.
 */
export async function exerciseInstanceSearchRepository(repository: InstanceSearchRepository, register: (processInstanceId: string) => Promise<void>): Promise<void> {
  const read = async () => {
    const { revision, state: stored } = await repository.read();
    return [revision, stored];
  };
  const due = async (nowEpochMs: number, limit = 10) => (await repository.due(nowEpochMs, limit)).map(({ processInstanceId, committed }) => [processInstanceId, committed]);
  const nobody = { firstUnaskedAtEpochMs: null, unasked: 0, undecided: 0, startedByEngine: 0, versions: [] };
  const odd = "in\u0000stance \u{1F980}";
  assert.deepEqual(await read(), [0, null]);
  const found = [
    { processInstanceId: "a", definition: orderVersion(10), deploymentId: null, asksAtEpochMs: 1_000 },
    { processInstanceId: "b", definition: orderVersion(2), deploymentId: null, asksAtEpochMs: 1_001 },
    { processInstanceId: "c", definition: null, deploymentId: 7, asksAtEpochMs: 1_002 },
    { processInstanceId: odd, definition: orderVersion(2), deploymentId: null, asksAtEpochMs: 1_003 },
    { processInstanceId: "young", definition: orderVersion(2), deploymentId: null, asksAtEpochMs: 9_000 },
  ];
  assert.equal(await repository.write(0, { state, anew: true, found }), true);
  assert.deepEqual(await read(), [1, state]);
  assert.equal(await repository.write(0, { state: searched, settled: ["a"] }), false, "a writer who read no row finds one, and changes nothing");
  assert.deepEqual([await read(), await due(1_003)], [[1, state], [["a", false], ["b", false], ["c", false], [odd, false]]]);
  assert.deepEqual(await due(1_003, 1), [["a", false]]);
  assert.deepEqual(await repository.tell(1_003, 10), { ...nobody, firstUnaskedAtEpochMs: 1_000, unasked: 4 }, "the young one is not due yet");
  assert.equal(await repository.write(1, { state: searched, found: [{ ...found[0]!, asksAtEpochMs: 5 }], answered: [
    ...["a", "b", "c", odd].map((processInstanceId) => ({ processInstanceId, committed: true, asksAtEpochMs: 80_000 })),
    { processInstanceId: "young", committed: false, asksAtEpochMs: 9_500 },
  ] }), true);
  assert.deepEqual([await read(), await due(9_500)], [[2, searched], [["young", false]]], "one that was there stays as it is");
  assert.deepEqual(await repository.tell(-600_000, 10), {
    ...nobody, undecided: 1, startedByEngine: 1, versions: [{ definition: orderVersion(2), instances: 2 }, { definition: orderVersion(10), instances: 1 }],
  }, "in the order of the numbers and not of their digits");
  assert.equal((await repository.tell(2_000, 1)).versions.length, 1);
  const toldBefore = await repository.tell(2_000, 10);
  assert.equal(await repository.write(2, { state: searched, answered: ["a", "young"].map((processInstanceId) => ({ processInstanceId, committed: null, asksAtEpochMs: 90_000 })) }), true);
  assert.deepEqual([await repository.tell(2_000, 10), (await due(90_000)).slice(-2)], [toldBefore, [["a", true], ["young", false]]], "put off, and told as before");
  await register("a");
  assert.deepEqual((await repository.tell(2_000, 10)).versions, [{ definition: orderVersion(2), instances: 2 }]);
  assert.equal(await repository.write(3, { state: searched, settled: [odd, "never there"] }), true);
  assert.deepEqual((await repository.tell(2_000, 10)).versions, [{ definition: orderVersion(2), instances: 1 }]);
  const other = { ...state, firstRunId: "run-2", round: { ...state.round!, fromEpochMs: 0, page: null } };
  assert.equal(await repository.write(4, { state: other, anew: true, found: found.slice(1, 2) }), true);
  assert.deepEqual([await read(), await due(99_000), await repository.tell(1_001, 10)], [[5, other], [["b", false]], { ...nobody, firstUnaskedAtEpochMs: 1_001, unasked: 1 }]);
}
