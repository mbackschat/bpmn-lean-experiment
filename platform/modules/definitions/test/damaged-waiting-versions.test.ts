/** A version that waits for the engine and whose record cannot be read holds back its own process and the callers of it, and nothing else. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test, type TestContext } from "node:test";

import { DamagedEntryKind, DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DamagedEntry } from "@bpmn-lean/platform-contracts";
import { DefinitionVersionPendingError, PostgresqlDefinitionRepository } from "@bpmn-lean/platform-definitions";

import { callingFile, type CallingProcess } from "./support/calling-files.ts";
import { decisionPlatform } from "./support/decision-file-platform.ts";

/** A platform over a file whose engine answers nobody about the processes of `away`. */
async function platform(context: TestContext) {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-waiting-"));
  context.after(async () => { await rm(root, { recursive: true, force: true }); });
  const file = join(root, "definitions.sqlite");
  const { deployment, deploy, engine, definitions } = decisionPlatform(undefined, file);
  const [away, asked, told] = [new Set<string>(), [] as string[], [] as unknown[]];
  const register = engine.registerDefinitionVersion.bind(engine);
  engine.registerDefinitionVersion = async (request) => {
    asked.push(`${request.expectedProcessId}/${String(request.version)}`);
    if (away.has(request.expectedProcessId)) throw new Error("engine unavailable");
    return await register(request);
  };
  return {
    away, asked, deployment,
    deploy: async (...processes: readonly CallingProcess[]): Promise<string> => {
      try {
        return (await deploy(callingFile(...processes), [])).status;
      } catch (error: unknown) {
        if (error instanceof DefinitionVersionPendingError) return "saved";
        throw error;
      }
    },
    damage: (sql: string): void => {
      const database = new DatabaseSync(file);
      database.exec(sql);
      database.close();
    },
    round: async (): Promise<void> => { await deployment.reconcileAll({ reportFailure: (error) => { told.push(error); } }); },
    /** The entries named in what the operator was told, itself or as a cause. */
    named: (): readonly DamagedEntry[] => told.flatMap((error) => {
      for (let one = error; one instanceof Error; one = one.cause) if (one instanceof DiagnosedFailure && one.entry !== undefined) return [one.entry];
      return [];
    }),
    states: async (...versions: readonly (readonly [string, number])[]): Promise<readonly string[]> =>
      await Promise.all(versions.map(async ([processId, version]) => (await definitions.engineRegistration({ processId, version }))?.state ?? "waits")),
  };
}

for (const [column, damaged, whole] of [
  ["declared_json", `'[5]'`, `'["Check"]'`], ["called_json", `'[5]'`, `'[]'`],
] as const) {
  test(`a waiting version with an unreadable ${column} holds back its process and its callers alone, and all go on once it can be read`, async (context) => {
    const { away, asked, deploy, deployment, damage, round, named, states } = await platform(context);
    for (const processId of ["Check", "Score"]) {
      away.add(processId);
      assert.equal(await deploy({ id: processId }), "saved");
    }
    damage(`UPDATE definition_processes SET ${column} = ${damaged} WHERE process_id = 'Check'`);
    away.clear();
    asked.length = 0;

    assert.equal(await deploy({ id: "Other" }), "deployed", "a process that has nothing to do with it");
    assert.equal(await deploy({ id: "Shop", calls: ["Score"] }), "deployed", "a caller of another version that waited");
    assert.equal(await deploy({ id: "Order", calls: ["Check"] }), "saved", "a caller of it is not told that there is none");
    assert.equal(await deploy({ id: "Check" }), "saved", "no later version overtakes it, and none gets its number");
    await round();
    assert.deepEqual(await states(["Other", 1], ["Score", 1], ["Shop", 1], ["Order", 1], ["Check", 1], ["Check", 2]),
      ["registered", "registered", "registered", "waits", "waits", "waits"]);
    assert.ok(asked.every((version) => !version.startsWith("Check") && !version.startsWith("Order")), asked.toString());
    assert.deepEqual(named(), [{ kind: "definitionVersion", processId: "Check", version: 1 }]);
    const calls = await deployment.getCalls({ processId: "Order", version: 1 });
    assert.deepEqual([calls?.state, calls?.waitsFor], ["pending", { processId: "Check", file: "Check", version: 1 }]);

    damage(`UPDATE definition_processes SET ${column} = ${whole} WHERE process_id = 'Check' AND version = 1`);
    asked.length = 0;
    await round();
    assert.deepEqual(asked, ["Check/1", "Check/2", "Order/1"]);
    assert.deepEqual(await states(["Order", 1], ["Check", 1], ["Check", 2]), ["registered", "registered", "registered"]);
  });
}

test("a waiting version whose own row cannot be read is named to the operator, and an earlier one goes before it", async (context) => {
  const { away, asked, deploy, damage, round, named, states } = await platform(context);
  away.add("Check");
  for (const _ of [1, 2, 3]) assert.equal(await deploy({ id: "Check" }), "saved");
  damage(`UPDATE definition_versions SET start_capabilities_json = '{"timerStarts": []}' WHERE process_id = 'Check' AND version = 2`);
  away.clear();
  asked.length = 0;
  await round();
  assert.deepEqual([asked, await states(["Check", 1], ["Check", 2], ["Check", 3])], [["Check/1"], ["registered", "waits", "waits"]]);
  assert.deepEqual(named(), [{ kind: "definitionVersion", processId: "Check", version: 2 }]);
});

test("a waiting version that does not even tell its process lets none come into use, and closes neither the page of another nor a deployment", async (context) => {
  const { away, asked, deploy, deployment, damage, round, named, states } = await platform(context);
  assert.equal(await deploy({ id: "Check" }), "deployed");
  for (const processId of ["Score", "Waits"]) {
    away.add(processId);
    assert.equal(await deploy({ id: processId }), "saved");
  }
  damage("PRAGMA foreign_keys = OFF; UPDATE definition_versions SET process_id = CAST(x'ff' AS TEXT) WHERE process_id = 'Score'");
  away.clear();
  asked.length = 0;

  assert.equal((await deployment.getCalls({ processId: "Waits", version: 1 }))?.state, "pending");
  assert.equal(await deploy({ id: "Order", calls: ["Check"] }), "saved", "the file is stored and waits, and is not lost");
  await round();
  assert.deepEqual([asked, await states(["Waits", 1], ["Order", 1])], [[], ["waits", "waits"]], "the one without a name may be the earlier version of any process");
  assert.deepEqual(named(), [{ kind: "definitionVersion", version: 1 }]);

  damage("PRAGMA foreign_keys = OFF; UPDATE definition_versions SET process_id = 'Score' WHERE process_id = CAST(x'ff' AS TEXT)");
  await round();
  assert.deepEqual(await states(["Score", 1], ["Waits", 1], ["Order", 1]), ["registered", "registered", "registered"]);
});

test("the shared store tells a waiting version without a name to who can go on without it, and refuses the list to who cannot", async () => {
  const row = (process_id: Buffer, version: string) => ({ process_id, version, declared_json: null, called_json: null, refusal_json: null });
  const rows = [row(Buffer.from("Check"), "1"), row(Buffer.from([0xff]), "3"), row(Buffer.from("Order"), "2")];
  const definitions = new PostgresqlDefinitionRepository({ query: async () => ({ rows }) } as never);
  const passedOver: (DamagedEntry | undefined)[] = [];
  assert.deepEqual((await definitions.pendingProcesses(({ entry }) => { passedOver.push(entry); })).map(({ processId }) => processId), ["Check", "Order"]);
  const entry = { kind: DamagedEntryKind.DefinitionVersion, version: 3 };
  assert.deepEqual(passedOver, [entry]);
  for (const refused of [definitions.pendingProcesses(), definitions.listPendingEngineRegistrations()]) await assert.rejects(refused, { message: FailureDiagnosis.DefinitionEntryDamaged, entry });
});
