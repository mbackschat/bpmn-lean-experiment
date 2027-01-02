import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { OperatePostgresqlRecoveryFamily, PostgresqlEnginePopulationRepository, PostgresqlOperateRecoveryCandidateSource } from "@bpmn-lean/platform-operate";

import { exerciseEnginePopulationRepository, knownEngine } from "../support/engine-population-repository-contract.ts";
import { createOperateTestRuntime, migrateOperateDatabase } from "./postgresql-operate-test-support.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL engine population requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-engine-population", 6);
  const repository = new PostgresqlEnginePopulationRepository(runtime);
  const empty = async () => { await runtime.query({ text: "DELETE FROM bpmn_platform.operate_engine_population" }); };
  before(async () => { await migrateOperateDatabase(baseUrl); });
  after(async () => { await empty(); await runtime.close(); });

  test("PostgreSQL keeps one row, which only the writer who read it last replaces", async () => {
    await empty();
    await exerciseEnginePopulationRepository(repository);
  });

  test("of writers that read the same row at once one succeeds, with a row and without", async () => {
    await empty();
    for (const revision of [0, 1]) {
      const written = await Promise.all(Array.from({ length: 6 }, (_, index) => repository.replace(revision, { ...knownEngine, seenHistoryLength: index }, 1_000)));
      assert.equal(written.filter(Boolean).length, 1);
      assert.equal((await repository.read()).revision, revision + 1);
    }
  });

  test("a row that names an engine in part is refused", async () => {
    await empty();
    await assert.rejects(runtime.query({ text: "INSERT INTO bpmn_platform.operate_engine_population (revision, looked_at_epoch_ms, first_run_id) VALUES (1, 1, 'run-1')" }), /check constraint/u);
    await assert.rejects(runtime.query({ text: "INSERT INTO bpmn_platform.operate_engine_population (revision, looked_at_epoch_ms, same_since_epoch_ms) VALUES (1, 1, 1)" }), /check constraint/u);
  });

  test("a look is due where none was answered in the last ten minutes, and where the clock was put back", async () => {
    await empty();
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const due = async () => (await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.EnginePopulation, 10)).map((key) => new TextDecoder().decode(key));
    assert.deepEqual(await due(), ["population"]);
    for (const [ageMs, expected] of [[0, []], [540_000, []], [660_000, ["population"]], [-60_000, ["population"]]] as const) {
      const { revision, nowEpochMs } = await repository.read();
      assert.equal(await repository.replace(revision, null, nowEpochMs - ageMs), true);
      assert.deepEqual(await due(), expected, String(ageMs));
    }
  });
}
