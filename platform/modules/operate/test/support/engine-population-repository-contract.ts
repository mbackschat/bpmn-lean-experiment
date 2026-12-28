import assert from "node:assert/strict";

import type { EnginePopulationRepository, KnownEnginePopulation } from "@bpmn-lean/platform-operate";

export const knownEngine: KnownEnginePopulation = {
  firstRunId: "run-1", recordedAtEpochMs: 1_000, sameSinceEpochMs: 2_000, seenRunStartedAtEpochMs: 500, seenHistoryLength: 7, seenAtEpochMs: 3_000, olderSinceEpochMs: null,
};

/** What both stores do with an empty row store: one row, which only the writer who read it last replaces. */
export async function exerciseEnginePopulationRepository(repository: EnginePopulationRepository): Promise<void> {
  const stored = async () => {
    const { revision, known } = await repository.read();
    return { revision, known };
  };
  assert.deepEqual(await stored(), { revision: 0, known: null });
  assert.equal(await repository.replace(0, null, 1_000), true, "that Temporal has no engine is written too, or nobody could tell that it was looked for");
  assert.deepEqual(await stored(), { revision: 1, known: null });
  assert.equal(await repository.replace(0, knownEngine, 1_000), false, "a writer who read no row finds one");
  assert.equal(await repository.replace(1, knownEngine, 1_000), true);
  assert.deepEqual(await stored(), { revision: 2, known: knownEngine });
  const lost = { ...knownEngine, sameSinceEpochMs: null, olderSinceEpochMs: 4_000 };
  assert.equal(await repository.replace(1, lost, 5_000), false);
  assert.deepEqual(await stored(), { revision: 2, known: knownEngine });
  assert.equal(await repository.replace(2, lost, 5_000), true);
  assert.deepEqual(await stored(), { revision: 3, known: lost });
}
