import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import { SqliteConfirmedProcessInstanceRepository, SqliteDefinitionRepository, SqliteDefinitionTimerStartRepository } from "@bpmn-lean/platform-definitions";

import { registerDefinitionTimerStartRepositoryContract } from "./support/definition-timer-start-repository-contract.ts";
import { timerMetadata } from "./support/definitions-repository-contract.ts";

async function repositories() {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-timer-start-rows-"));
  const definitions = new SqliteDefinitionRepository(join(root, "store.sqlite"));
  const timers = new SqliteDefinitionTimerStartRepository(join(root, "store.sqlite"));
  const instances = new SqliteConfirmedProcessInstanceRepository(join(root, "store.sqlite"));
  return { definitions, timers, instances, due: async () => await timers.listDue(Date.now(), 100), dispose: async () => {
    instances.close();
    timers.close();
    definitions.close();
    await rm(root, { recursive: true, force: true });
  } };
}

registerDefinitionTimerStartRepositoryContract("SQLite timers", repositories);

test("of the timers that are due, the unconfirmed ones come first, and then the one read longest ago", async () => {
  const { definitions, timers, dispose } = await repositories();
  const held = { state: "held", revision: 1, nextDueAt: null, startingDueAt: null, lastStart: null, notMade: [], stoppedBy: null } as const;
  try {
    for (const [processId, readAtEpochMs] of [["A", 30], ["B", 10], ["C", null], ["D", 20], ["E", 40]] as const) {
      await definitions.recordEngineRegistration(await definitions.allocateNext({ ...timerMetadata(), processId }, null, []), { state: "registered" });
      const stored = (await timers.ofProcess(processId)).timers[0]!;
      await timers.replace(stored, { ...stored, readAtEpochMs, ...(processId === "E" || processId === "C" ? {} : { confirmed: true, engine: held }) });
    }
    assert.deepEqual(await timers.listDue(1_000_000, 100), ["C", "E", "B", "D", "A"]);
    assert.deepEqual(await timers.listDue(1_000_000, 2), ["C", "E"]);
  } finally {
    await dispose();
  }
});
