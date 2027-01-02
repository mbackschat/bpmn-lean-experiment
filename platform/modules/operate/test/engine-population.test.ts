import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { EnginePopulationService, SqliteEnginePopulationRepository, enginePopulationLines } from "@bpmn-lean/platform-operate";
import type { EnginePopulationRepository, EngineSightingReading, KnownEnginePopulation } from "@bpmn-lean/platform-operate";

import { exerciseEnginePopulationRepository } from "./support/engine-population-repository-contract.ts";

const running = (firstRunId: string, runStartedMs = 100, historyLength = 10): EngineSightingReading => ({ kind: "running", firstRunId, runStartedMs, historyLength });

/** A service over local mode's store in memory, whose clock goes on by a second with each look. */
function platform() {
  let nowEpochMs = 0;
  const at = { sighting: running("run-1") as EngineSightingReading | Error, bound: true, recorded: [] as string[] };
  const store = new SqliteEnginePopulationRepository(":memory:", () => nowEpochMs);
  const sighted = async (): Promise<EngineSightingReading> => {
    if (at.sighting instanceof Error) throw at.sighting;
    return at.sighting;
  };
  const service = (repository: EnginePopulationRepository = store, sighting = sighted) => new EnginePopulationService({
    repository, engine: { sighting }, hasRegisteredVersion: async () => at.bound, recorded: ({ firstRunId }) => { at.recorded.push(firstRunId); },
  });
  const look = async (sighting: EngineSightingReading | Error) => {
    at.sighting = sighting;
    nowEpochMs += 1_000;
    const { look: found, known } = await service().look();
    return [found, known] as const;
  };
  return { at, look, store, service, passes: (ms: number) => { nowEpochMs += ms; } };
}
const first: KnownEnginePopulation = {
  firstRunId: "run-1", recordedAtEpochMs: 1_000, sameSinceEpochMs: 1_000, seenRunStartedAtEpochMs: 100, seenHistoryLength: 10, seenAtEpochMs: 1_000, olderSinceEpochMs: null,
};

test("the store takes the first engine it meets, and only that one is the same from the first registered version on", async () => {
  const { at, look } = platform();
  assert.deepEqual(await look(running("run-1")), ["same", first]);
  assert.deepEqual(await look(running("run-2")), ["other", { ...first, sameSinceEpochMs: null }]);
  assert.deepEqual(await look(running("run-1")), ["same", { ...first, sameSinceEpochMs: 3_000, seenAtEpochMs: 3_000 }], "the time the engine was away does not count");
  assert.deepEqual(at.recorded, ["run-1"]);
});

test("without a registered version the store follows the engine, so that a corrected address needs nothing else", async () => {
  const { at, look } = platform();
  at.bound = false;
  await look(running("run-1"));
  assert.deepEqual(await look(running("run-2", 50, 3)), ["same", {
    firstRunId: "run-2", recordedAtEpochMs: 2_000, sameSinceEpochMs: 2_000, seenRunStartedAtEpochMs: 50, seenHistoryLength: 3, seenAtEpochMs: 2_000, olderSinceEpochMs: null,
  }]);
  assert.deepEqual(at.recorded, ["run-1", "run-2"]);
});

test("before the first registered version an address without an engine forgets the one met before", async () => {
  for (const kind of ["absent", "ended"] as const) {
    const { at, look } = platform();
    at.bound = false;
    await look(running("run-1"));
    assert.deepEqual(await look({ kind }), [kind, null]);
    at.bound = true;
    assert.equal((await look(running("run-2")))[0], "same");
  }
});

test("each look tells whether a version is registered, also where no engine is known or no answer comes", async () => {
  const { at, service } = platform();
  for (const bound of [false, true]) {
    at.bound = bound;
    for (const sighting of [{ kind: "absent" } as const, new Error("unavailable"), running("run-1")]) {
      at.sighting = sighting;
      assert.equal((await service().look()).bound, bound);
    }
  }
});

test("the first registered version ties the store to the engine that took it, and one that does not say which it is to the next one met", async () => {
  const { at, look, service, store } = platform();
  at.bound = false;
  await look(running("wrong"));
  at.sighting = running("right");
  assert.equal((await service().follow())?.known?.firstRunId, "right");
  at.bound = true;
  assert.equal((await look(running("right")))[0], "same");
  assert.equal(await service().follow(), null, "a later version decides nothing");

  const other = platform();
  other.at.bound = false;
  await other.look(running("wrong"));
  const error = new Error("no right to read");
  other.at.sighting = error;
  assert.deepEqual(await other.service().follow(), { look: "unanswered", bound: false, known: null, failure: { error } });
  other.at.bound = true;
  assert.equal((await other.look(running("right")))[1]?.firstRunId, "right");
  assert.equal((await store.read()).known?.firstRunId, "right");
});

test("the log names the engine that is recorded and, once until the known one is found again, another one that is met", async () => {
  const lines: string[] = [];
  const at = { shown: running("run-1", 500) as EngineSightingReading | Error };
  const service = new EnginePopulationService({
    repository: new SqliteEnginePopulationRepository(":memory:", () => 1_000), hasRegisteredVersion: async () => true,
    engine: { sighting: async () => {
      if (at.shown instanceof Error) throw at.shown;
      return at.shown;
    } },
    ...enginePopulationLines({ temporalNamespace: "default", temporalTaskQueue: "bpmn" }, (line) => { lines.push(line); }),
  });
  for (const shown of [
    running("run-1", 500), running("run-2"), running("run-2"), new Error("unavailable"), { kind: "absent" } as const, running("run-2"),
    running("run-3"), running("run-1", 500), running("run-3"),
  ]) {
    at.shown = shown;
    await service.look();
  }
  const met = (metFirstRunId: string) => `{"event":"engineOther","temporalNamespace":"default","temporalTaskQueue":"bpmn","knownFirstRunId":"run-1","metFirstRunId":"${metFirstRunId}"}\n`;
  assert.deepEqual(lines, [
    '{"event":"engineRecorded","temporalNamespace":"default","temporalTaskQueue":"bpmn","firstRunId":"run-1","runStartedAt":"1970-01-01T00:00:00.500Z"}\n',
    met("run-2"), met("run-3"), met("run-3"),
  ]);
});

test("no line names another engine where the store went over to the one that is met before the look was written", async () => {
  const { at, look, store, service } = platform();
  at.bound = false;
  await look(running("wrong"));
  const lines: string[] = [];
  let overtaken = false;
  const slow = new EnginePopulationService({
    repository: store,
    // The first version is registered and recorded between this look's reading of the store and of the versions.
    hasRegisteredVersion: async () => {
      if (!overtaken) {
        overtaken = true;
        at.sighting = running("right");
        await service().follow();
        at.bound = true;
      }
      return at.bound;
    },
    engine: { sighting: async () => running("right") },
    other: (_known, met) => { lines.push(met); },
  });
  assert.deepEqual([(await slow.look()).look, lines], ["same", []]);
});

test("an engine that is absent or has ended breaks the time it was the same, and an answer that did not come breaks nothing", async () => {
  for (const kind of ["absent", "ended"] as const) {
    const { look } = platform();
    assert.deepEqual(await look({ kind }), [kind, null]);
    const known = { ...first, recordedAtEpochMs: 2_000, sameSinceEpochMs: 2_000, seenAtEpochMs: 2_000 };
    assert.deepEqual(await look(running("run-1")), ["same", known]);
    assert.deepEqual(await look(new Error("unavailable")), ["unanswered", known]);
    assert.deepEqual(await look(running("run-1")), ["same", { ...known, seenAtEpochMs: 4_000 }]);
    assert.deepEqual(await look({ kind }), [kind, { ...known, sameSinceEpochMs: null, seenAtEpochMs: 4_000 }]);
    assert.deepEqual(await look(new Error("unavailable")), ["unanswered", { ...known, sameSinceEpochMs: null, seenAtEpochMs: 4_000 }]);
  }
});

test("less of the ingress than was seen tells an older Temporal, until the ingress has passed that mark", async () => {
  const { look } = platform();
  await look(running("run-1", 200, 10));
  const seen = { ...first, seenRunStartedAtEpochMs: 200 };
  assert.deepEqual(await look(running("run-1", 100, 5_000)), ["same", { ...seen, olderSinceEpochMs: 2_000 }], "an earlier Run, however long");
  assert.deepEqual(await look(running("run-1", 200, 9)), ["same", { ...seen, olderSinceEpochMs: 2_000 }], "the same Run with fewer Events");
  assert.deepEqual(await look(running("run-2", 900, 9)), ["other", { ...seen, sameSinceEpochMs: null, olderSinceEpochMs: 2_000 }], "another engine says nothing of it");
  assert.deepEqual(await look(running("run-1", 200, 10)), ["same", { ...seen, sameSinceEpochMs: 5_000, seenAtEpochMs: 5_000 }]);
  assert.deepEqual(await look(running("run-1", 300, 1)), ["same", { ...seen, sameSinceEpochMs: 5_000, seenRunStartedAtEpochMs: 300, seenHistoryLength: 1, seenAtEpochMs: 6_000 }], "a new Run begins anew");
});

test("of two looks at the same time the slower one takes no sound Temporal for an older one", async () => {
  const { at, service, store, look } = platform();
  await look(running("run-1", 100, 10));
  let asked = 0;
  // The slower look is told 11 Events; before it writes, another one is told 12 and writes them.
  const slow = service(store, async () => {
    asked += 1;
    if (asked > 1) return running("run-1", 100, 12);
    at.sighting = running("run-1", 100, 12);
    await service().look();
    return running("run-1", 100, 11);
  });
  const { look: found, known } = await slow.look();
  assert.deepEqual([found, known?.seenHistoryLength, known?.olderSinceEpochMs, asked], ["same", 12, null, 2]);
});

test("a look that others overtake again and again still answers, and writes nothing over theirs", async () => {
  const { service, store } = platform();
  const { look, known, failure } = await service({ read: () => store.read(), replace: async () => false }).look();
  assert.deepEqual([look, known?.firstRunId, failure], ["same", "run-1", null]);
  assert.equal((await store.read()).revision, 0);
});

test("local mode keeps the one row over a restart", async () => {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-engine-population-"));
  try {
    const file = join(directory, "operate.sqlite");
    const repository = new SqliteEnginePopulationRepository(file);
    await exerciseEnginePopulationRepository(repository);
    const before = await repository.read();
    repository.close();
    const again = new SqliteEnginePopulationRepository(file);
    assert.deepEqual((await again.read()).known, before.known);
    again.close();
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});
