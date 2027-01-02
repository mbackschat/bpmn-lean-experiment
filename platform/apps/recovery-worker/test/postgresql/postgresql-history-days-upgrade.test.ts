/** The recovery Worker itself over versions from before their days of history were stored: it reads each file once and then asks the engine nothing more. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";
import { setTimeout as pause } from "node:timers/promises";

import { PostgresqlDefinitionRepository } from "@bpmn-lean/platform-definitions";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { decisionPlatform, text } from "../../../../modules/definitions/test/support/decision-file-platform.ts";
import { days, model, storeVersionsFromBefore } from "../../../../modules/definitions/test/support/versions-from-before.ts";

const { createRecoveryWorker } = await import(new URL("../../dist/composition.js", import.meta.url).href) as typeof import("../../src/composition.ts");
const { readRecoveryWorkerConfig } = await import(new URL("../../dist/config.js", import.meta.url).href) as typeof import("../../src/config.ts");
const { RecoveryWorkerFamily } = await import(new URL("../../dist/family-loops.js", import.meta.url).href) as typeof import("../../src/family-loops.ts");

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
if (baseUrl === undefined) {
  test("reading the days of history of old versions requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = migratedDatabase(baseUrl, "history-days-worker");
  before(async () => {
    await create();
    await migrate(62);
    await storeVersionsFromBefore(runtime, [model(days("P30D")), model(""), text("<definitions/>"), model(days("P5D"))]);
    await migrate();
    // As a server from before the upgrade leaves it that stores a version while the new release runs.
    await runtime.query({ text: "DELETE FROM bpmn_platform.definition_history_days WHERE version = 4" });
  });
  after(drop);

  test("a Worker reads each old version once, also one that an old server stored without a row, and one that the engine cannot read is not read again in the rounds that follow", async () => {
    const { engine } = decisionPlatform();
    let read = 0;
    const gateway = { readDefinitionNotices: async (...asked: Parameters<typeof engine.readDefinitionNotices>) => { read += 1; return await engine.readDefinitionNotices(...asked); } };
    /** Whatever the other families ask gets no answer. */
    const silent: unknown = new Proxy(async () => { throw new Error("the engine is silent"); }, { get: (_, name) => name === "then" ? undefined : silent });
    const answering = (own: object): unknown => new Proxy(own, { get: (target, name) => Reflect.get(target, name) ?? silent });
    let rounds = 0;
    // The Worker closes what it was given, and the test still asks afterwards.
    const database: PostgresqlRuntime = {
      query: runtime.query.bind(runtime), transaction: runtime.transaction.bind(runtime), withDedicatedSession: runtime.withDedicatedSession.bind(runtime),
      databaseClockEpochMs: runtime.databaseClockEpochMs.bind(runtime), close: async () => undefined,
    };
    const worker = await createRecoveryWorker(readRecoveryWorkerConfig({
      PLATFORM_POSTGRESQL_RUNTIME_URL: "postgresql://runtime@127.0.0.1/platform", PLATFORM_RECOVERY_WORKER_ID: "history-days", PLATFORM_PROJECTION_REFRESH_AFTER_MS: "5000",
      PLATFORM_ENGINE_DEPLOYMENT_JSON: JSON.stringify({ profiles: {}, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } }),
    }), {
      createPostgresqlRuntime: () => database, createEngineRuntime: () => answering({ gateway: answering(gateway), close: async () => undefined }) as never,
      checkReadiness: async () => undefined, reportFailure: () => undefined,
      report: ({ family }) => { if (family === RecoveryWorkerFamily.DefinitionsHistoryDays) rounds += 1; },
    });
    let ended: unknown = null;
    worker.run().catch((error: unknown) => { ended = error; });
    const until = async (isReached: () => boolean): Promise<void> => {
      for (const deadline = Date.now() + 30_000; !isReached();) {
        assert.ok(ended === null && Date.now() < deadline, `${String(read)} read in ${String(rounds)} rounds; ended with ${String(ended)}`);
        await pause(20);
      }
    };
    try {
      await until(() => read === 4);
      const definitions = new PostgresqlDefinitionRepository(runtime);
      const roundsThen = rounds;
      await until(() => rounds >= roundsThen + 4);
      assert.equal(read, 4);
      assert.deepEqual(await Promise.all([1, 2, 3, 4].map(async (version) => await definitions.historyDays({ processId: "Kept", version }))),
        [{ kind: "days", days: 30 }, { kind: "none" }, { kind: "notRead" }, { kind: "days", days: 5 }]);
    } finally { await worker.close(); }
  });
}
