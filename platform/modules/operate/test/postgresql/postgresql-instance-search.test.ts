import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import {
  OperatePostgresqlRecoveryFamily, PostgresqlInstanceSearchRepository, PostgresqlOperateRecoveryCandidateSource, PostgresqlProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { InstanceSearchState } from "@bpmn-lean/platform-operate";
import type { DiagnosedFailure } from "@bpmn-lean/platform-contracts";

import { registerSearchAnewContract } from "../support/instance-search-anew-contract.ts";
import { exerciseInstanceSearchRepository, orderVersion } from "../support/instance-search-repository-contract.ts";
import { processPublication } from "../support/process-instance-repository-contract.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL instance search requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-instance-search", 6);
  const repository = new PostgresqlInstanceSearchRepository(runtime);
  const state = (restsUntilEpochMs: number): InstanceSearchState =>
    ({ firstRunId: "run-1", searchedToEpochMs: 1, dailyAtEpochMs: 1, foreign: 0, away: false, round: null, restsUntilEpochMs });
  before(async () => { await migrateOperateDatabase(baseUrl); });
  after(async () => { await resetOperateDatabase(runtime); await runtime.close(); });

  registerSearchAnewContract("PostgreSQL", async () => {
    await resetOperateDatabase(runtime);
    return { repository, run: async (statement) => { await runtime.query({ text: statement }); }, close: async () => undefined };
  });

  test("PostgreSQL keeps whole changes of one writer at a time, and tells the instances that Operate does not hold", async () => {
    await resetOperateDatabase(runtime);
    const instances = new PostgresqlProcessInstanceRepository(runtime);
    await exerciseInstanceSearchRepository(repository, async (id, lost) => { await instances.takeUp(processPublication(id), false, lost); });
  });

  test("of steps that read the same row at once one writes, and what the others found is not kept", async () => {
    await resetOperateDatabase(runtime);
    for (const revision of [0, 1]) {
      const written = await Promise.all(Array.from({ length: 6 }, (_, index) => repository.write(revision, {
        state: state(1), found: [{ processInstanceId: `${String(revision)}-${String(index)}`, definition: orderVersion(1), deploymentId: null, asksAtEpochMs: 1 }],
      })));
      assert.equal(written.filter(Boolean).length, 1);
      assert.equal((await repository.due(1, 10)).length, revision + 1);
    }
  });

  test("instances found whose rows cannot be read hold up no other, however many are due before it", async () => {
    await resetOperateDatabase(runtime);
    const found = ["cut-1", "cut-2", "cut-3", "sound"].map((processInstanceId, index) => ({ processInstanceId, definition: orderVersion(index + 1), deploymentId: null, asksAtEpochMs: index }));
    assert.equal(await repository.write(0, { state: state(1), found }), true);
    await runtime.query({
      text: "UPDATE bpmn_platform.operate_unrecorded_instances SET definition_json = '{' WHERE process_instance_id <> $1", values: [Buffer.from("sound", "utf8")],
    });
    const damaged: DiagnosedFailure[] = [];
    assert.deepEqual((await repository.due(10, 2, (failure) => { damaged.push(failure); })).map(({ processInstanceId }) => processInstanceId), ["sound"]);
    assert.deepEqual(damaged.map(({ processInstanceId }) => processInstanceId), ["cut-1", "cut-2", "cut-3"]);
    await assert.rejects(repository.due(10, 2));

    assert.equal(await repository.write(1, { state: state(1), answered: found.map(({ processInstanceId }) => ({ processInstanceId, committed: true, asksAtEpochMs: 5 })) }), true);
    await runtime.query({
      text: "UPDATE bpmn_platform.operate_unrecorded_instances SET definition_json = $2 WHERE process_instance_id = $1",
      values: [Buffer.from("cut-1", "utf8"), '{"ref":{"definitionKey":"A","version":"no number"}}'],
    });
    damaged.length = 0;
    const { versions } = await repository.tell(0, 2, (failure) => { damaged.push(failure); });
    assert.deepEqual([versions.map(({ definition }) => definition.ref.version), damaged.length], [[4], 1], "what cannot be read comes behind what can, or stands in its own place");
    await assert.rejects(repository.tell(0, 10));
  });

  test("a step is due where none was made, where the rest is over, and where the clock was put back", async () => {
    await resetOperateDatabase(runtime);
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const due = async () => (await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.InstanceSearch, 10)).map((key) => new TextDecoder().decode(key));
    assert.deepEqual(await due(), ["search"]);
    for (const [restMs, expected] of [[0, ["search"]], [540_000, []], [-60_000, ["search"]], [1_200_000, ["search"]]] as const) {
      const { revision, nowEpochMs } = await repository.read();
      assert.equal(await repository.write(revision, { state: state(nowEpochMs + restMs) }), true);
      await repository.endShortRound(nowEpochMs + 25_000, []);
      assert.deepEqual(await due(), expected, String(restMs));
    }
  });

  test("a step is due as well where the short round is, also after a round that failed, unless none came through yet", async () => {
    await resetOperateDatabase(runtime);
    const source = new PostgresqlOperateRecoveryCandidateSource(runtime);
    const due = async () => (await source.listCandidateKeys(OperatePostgresqlRecoveryFamily.InstanceSearch, 10)).length;
    const { nowEpochMs } = await repository.read();
    const rests = state(nowEpochMs + 540_000);
    assert.equal(await repository.write(0, { state: { ...rests, searchedToEpochMs: null, away: true } }), true);
    assert.equal(await due(), 0);
    for (const [index, away] of [true, false].entries()) {
      assert.equal(await repository.write(1 + index, { state: { ...rests, away } }), true);
      assert.equal(await due(), 1, "no short round was made yet");
    }
    for (const [restMs, expected] of [[25_000, 0], [0, 1], [60_000, 1]] as const) {
      await repository.endShortRound((await repository.read()).nowEpochMs + restMs, []);
      assert.equal(await due(), expected, String(restMs));
    }
  });

  test("an instance with both a definition and a deployment, or with neither, is refused", async () => {
    await resetOperateDatabase(runtime);
    for (const deploymentId of [7, null]) {
      const definition = deploymentId === null ? null : orderVersion(1);
      await assert.rejects(repository.write(0, { state: state(1), found: [{ processInstanceId: "a", definition, deploymentId, asksAtEpochMs: 1 }] }), { code: "23514" });
    }
    assert.equal((await repository.read()).revision, 0, "the whole change is undone");
  });
}
