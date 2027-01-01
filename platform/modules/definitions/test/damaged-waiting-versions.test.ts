/** A version that waits for the engine and whose record cannot be read holds back its own process and the callers of it, and nothing else. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test, type TestContext } from "node:test";

import { DamagedEntryKind, DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DamagedEntry } from "@bpmn-lean/platform-contracts";
import { DefinitionHttpRoutes, DefinitionStartService, DefinitionVersionPendingError, PostgresqlDefinitionRepository } from "@bpmn-lean/platform-definitions";

import { callingFile, type CallingProcess } from "./support/calling-files.ts";
import { decisionPlatform, profile } from "./support/decision-file-platform.ts";

/** A platform over a file whose engine answers nobody about the processes of `away`. */
async function platform(context: TestContext) {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-waiting-"));
  context.after(async () => { await rm(root, { recursive: true, force: true }); });
  const file = join(root, "definitions.sqlite");
  const { deployment, deploy, engine, definitions, starts } = decisionPlatform(undefined, file);
  const [away, asked, told] = [new Set<string>(), [] as string[], [] as unknown[]];
  const routes = new DefinitionHttpRoutes(deployment, starts as DefinitionStartService, { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_048_576, reportInternalFailure: ({ error }) => { told.push(error); } });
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
    /** What the page answers to somebody who sends a file. */
    send: async (...processes: readonly CallingProcess[]): Promise<readonly [status: number, told: string]> => {
      const response = await routes.handle(new Request(`http://localhost/api/v1/definitions?sourceId=s&semanticProfile=${encodeURIComponent(profile.id)}`, {
        method: "POST", headers: { "content-type": "application/xml" }, body: Uint8Array.from(callingFile(...processes)) }));
      return [response!.status, (await response!.json() as Readonly<{ error?: Readonly<{ message: string }> }>).error?.message ?? ""];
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
    away.add("Later");
    assert.equal(await deploy({ id: "Later" }), "saved");
    const needsOperator = async (processId: string, version: number) => (await deployment.getCalls({ processId, version }))?.needsOperator;
    assert.deepEqual([await needsOperator("Check", 1), await needsOperator("Check", 2), calls?.needsOperator, await needsOperator("Later", 1)], [true, true, true, undefined]);
    away.clear();

    damage(`UPDATE definition_processes SET ${column} = ${whole} WHERE process_id = 'Check' AND version = 1`);
    asked.length = 0;
    await round();
    assert.deepEqual(asked.filter((version) => version !== "Later/1"), ["Check/1", "Check/2", "Order/1"]);
    assert.deepEqual(await states(["Order", 1], ["Check", 1], ["Check", 2]), ["registered", "registered", "registered"]);
  });
}

test("a waiting version whose own row cannot be read is named to the operator, and an earlier one goes before it", async (context) => {
  const { away, asked, deploy, send, deployment, damage, round, named, states } = await platform(context);
  away.add("Check");
  for (const _ of [1, 2, 3]) assert.equal(await deploy({ id: "Check" }), "saved");
  damage(`UPDATE definition_versions SET start_capabilities_json = '{"timerStarts": []}' WHERE process_id = 'Check' AND version = 2`);
  away.clear();
  asked.length = 0;
  await round();
  assert.deepEqual([asked, await states(["Check", 1], ["Check", 2], ["Check", 3])], [["Check/1"], ["registered", "waits", "waits"]]);
  assert.deepEqual(named(), [{ kind: "definitionVersion", processId: "Check", version: 2 }]);
  const needsOperator = async (processId: string, version: number) => (await deployment.getCalls({ processId, version }))?.needsOperator;
  assert.match((await send({ id: "Check" }))[1], /has not taken an earlier version yet, and waiting alone does not change that/u);
  assert.equal(await needsOperator("Check", 3), true, "the page says what the sender was told");
  damage("PRAGMA foreign_keys = OFF; DELETE FROM definition_engine_registrations; UPDATE definition_versions SET version = 9007199254740993 WHERE version = 4");
  assert.deepEqual([await needsOperator("Check", 1), await needsOperator("Check", 3)], [true, true], "the one of no usable number may be the earlier version of any");
});

test("a caller of a waiting version whose own row cannot be read is told on its page what its sender was told, also one step further", async (context) => {
  const { away, deploy, send, deployment, damage, round } = await platform(context);
  for (const processId of ["Check", "Other"]) {
    away.add(processId);
    assert.equal(await deploy({ id: processId }), "saved");
  }
  damage(`UPDATE definition_versions SET start_capabilities_json = '{"timerStarts": []}' WHERE process_id = 'Check'`);
  const needsOperator = async (processId: string) => (await deployment.getCalls({ processId, version: 1 }))?.needsOperator;
  for (const [processId, called, isHeld] of [["Order", "Check", true], ["Shop", "Order", true], ["Return", "Other", undefined]] as const) {
    const [status, words] = await send({ id: processId, calls: [called] });
    assert.deepEqual([status, words.includes("whoever operates this platform has to look at its log")], [409, isHeld === true], words);
    assert.equal(await needsOperator(processId), isHeld, processId);
  }
  damage(`UPDATE definition_versions SET start_capabilities_json = (SELECT start_capabilities_json FROM definition_versions WHERE process_id = 'Other') WHERE process_id = 'Check'`);
  away.clear();
  await round();
  assert.deepEqual([await needsOperator("Order"), await needsOperator("Shop")], [undefined, undefined]);
});

test("a waiting version that does not even tell its process lets none come into use, and closes neither the page of another nor a deployment", async (context) => {
  const { away, asked, deploy, send, deployment, damage, round, named, states } = await platform(context);
  assert.equal(await deploy({ id: "Check" }), "deployed");
  for (const processId of ["Score", "Waits"]) {
    away.add(processId);
    assert.equal(await deploy({ id: processId }), "saved");
  }
  damage("PRAGMA foreign_keys = OFF; UPDATE definition_versions SET process_id = CAST(x'ff' AS TEXT) WHERE process_id = 'Score'");
  away.clear();
  asked.length = 0;

  const page = await deployment.getCalls({ processId: "Waits", version: 1 });
  assert.deepEqual([page?.state, page?.needsOperator], ["pending", true]);
  const files: readonly CallingProcess[] = [{ id: "Order", calls: ["Check"] }, { id: "Alone" }, { id: "Shop", calls: ["Waits"] }];
  for (const [at, sent] of files.entries()) {
    assert.deepEqual(await send(sent), [409, `Version 1 of \`${sent.id}\` is saved. No version that waits comes into use at the moment, because the platform cannot read which process one of them belongs to, and waiting alone does not change that: whoever operates this platform has to look at its log. Do not send the file again.`]);
    assert.equal(named().length, at + 1, "the operator is told of each file that waits for this");
  }
  await round();
  assert.deepEqual([asked, await states(["Waits", 1], ["Order", 1], ["Alone", 1], ["Shop", 1])], [[], ["waits", "waits", "waits", "waits"]], "the one without a name may be the earlier version of any process");
  assert.deepEqual(new Set(named().map((entry) => JSON.stringify(entry))), new Set([JSON.stringify({ kind: "definitionVersion", version: 1 })]));

  damage("PRAGMA foreign_keys = OFF; UPDATE definition_versions SET process_id = 'Score' WHERE process_id = CAST(x'ff' AS TEXT)");
  await round();
  assert.deepEqual(await states(["Score", 1], ["Waits", 1], ["Order", 1], ["Alone", 1], ["Shop", 1]), ["registered", "registered", "registered", "registered", "registered"]);
});

test("the shared store tells a waiting version without a name to who can go on without it, and refuses the list to who cannot", async () => {
  const row = (process_id: Buffer, version: string) => ({ process_id, version, declared_json: null, called_json: null, refusal_json: null });
  const rows = [row(Buffer.from("Check"), "1"), row(Buffer.from([0xff]), "3"), row(Buffer.from("Order"), "2")];
  const definitions = new PostgresqlDefinitionRepository({ query: async () => ({ rows }) } as never);
  const passedOver: (DamagedEntry | undefined)[] = [];
  assert.deepEqual((await definitions.pendingProcesses(({ entry }) => { passedOver.push(entry); })).map(({ processId }) => processId), ["Check", "Order"]);
  const entry = { kind: DamagedEntryKind.DefinitionVersion, version: 3 };
  assert.deepEqual(passedOver, [entry]);
  for (const refused of [definitions.pendingProcesses(), definitions.listPendingEngineRegistrations()]) await assert.rejects(refused, { message: FailureDiagnosis.WaitingVersionNameless, entry });
});
