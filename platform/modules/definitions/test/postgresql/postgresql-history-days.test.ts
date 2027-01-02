/** The days of history of a version on a real database: stored with the version, and read from the stored files of the versions from before. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import {
  DefinitionDeploymentService, DefinitionsRecoveryFamily, decodeDefinitionsRecoveryCandidateKey, MissingHistoryDays, PostgresqlDefinitionRepository,
  PostgresqlDefinitionsRecoveryCandidateSource, PostgresqlHistoryDaysRecoveryStep,
} from "@bpmn-lean/platform-definitions";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { explainFor, waysToPlan } from "../../../../foundation/postgresql-runtime/test/support/general-plan.ts";
import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { decisionPlatform, standardReading, text } from "../support/decision-file-platform.ts";
import { days, model, storeVersionsFromBefore } from "../support/versions-from-before.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
if (baseUrl === undefined) {
  test("the days of history of a version require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = migratedDatabase(baseUrl, "history-days");
  const definitions = new PostgresqlDefinitionRepository(runtime);
  const artifacts = new PostgresqlExactArtifactStore(runtime);
  const { engine } = decisionPlatform();
  before(async () => {
    await create();
    await migrate(62);
    await storeVersionsFromBefore(runtime, [model(days("P30D")), model(""), model(days("P1Y")), text("<definitions/>")]);
    await migrate();
  });
  after(drop);

  const kept = async (version: number) => await definitions.historyDays({ processId: "Kept", version });
  const candidates = new PostgresqlDefinitionsRecoveryCandidateSource(runtime);
  /** One round of a recovery Worker, which answers the versions whose files it read. */
  const round = async (): Promise<readonly number[]> => {
    const read: number[] = [];
    const step = new PostgresqlHistoryDaysRecoveryStep({ runtime, artifacts, compiler: engine });
    for (const key of await candidates.listCandidateKeys(DefinitionsRecoveryFamily.HistoryDays, 100)) {
      const candidate = decodeDefinitionsRecoveryCandidateKey(DefinitionsRecoveryFamily.HistoryDays, key);
      assert.ok(candidate.family === DefinitionsRecoveryFamily.HistoryDays);
      read.push(candidate.reference.version);
      const result = await step.prepare(key);
      assert.ok(result.kind === "complete", result.kind);
      await runtime.transaction(result.apply);
    }
    return read.toSorted((one, other) => one - other);
  };

  test("the versions from before the upgrade are unread until a Worker reads each once, and one that the engine cannot read rests for a day", async () => {
    for (const version of [1, 2, 3, 4]) assert.deepEqual(await kept(version), { kind: "notRead" });
    assert.deepEqual(await round(), [1, 2, 3, 4]);
    const stored = [{ kind: "days", days: 30 }, { kind: "none" }, { kind: "notUnderstood", text: "P1Y" }, { kind: "notRead" }];
    assert.deepEqual(await Promise.all([1, 2, 3, 4].map(kept)), stored);
    assert.deepEqual([await round(), await round()], [[], []], "no file is read again and again");

    await runtime.query({ text: "UPDATE bpmn_platform.definition_history_days SET read_again_at_epoch_ms = read_again_at_epoch_ms - 86400000 WHERE kind = 'notRead'" });
    assert.deepEqual([await round(), await round()], [[4], []], "a day later it is read once more");
    assert.deepEqual(await Promise.all([1, 2, 3, 4].map(kept)), stored);
  });

  test("a deployment stores the days with its version, whatever its file says, and the page tells them as they are stored", async () => {
    const deployment = new DefinitionDeploymentService(engine, artifacts, definitions);
    for (const [attribute, expected] of [
      [days("P7D"), { kind: "days", days: 7 }], [days("0"), { kind: "days", days: 0 }], [days("2147483647"), { kind: "days", days: 2_147_483_647 }], ["", { kind: "none" }],
      [days("P2M"), { kind: "notUnderstood", text: "P2M" }], [days(""), { kind: "notUnderstood", text: "" }], [days("&#0;"), { kind: "notUnderstood", text: "\0" }],
    ] as const) {
      const result = await deployment.deploy({ bytes: model(attribute, "Told"), decisionFiles: [], sourceId: "s", semanticProfile: standardReading, expectedSha256: undefined });
      assert.ok(result.status === "deployed", JSON.stringify(result));
      const { version } = result.definition;
      const place = { processId: "Told", version };
      assert.deepEqual([result.historyDays, await definitions.historyDays(place), (await deployment.getNotices(place))?.historyDays], [expected, expected, expected]);
    }
    assert.deepEqual(await round(), []);
  });

  test("a version and its days are stored together or not at all", async () => {
    const before = await definitions.listVersions("Kept");
    const { processId, source, semanticProfile, startCapabilities, sourceOverlay } = before.find(({ version }) => version === 1)!;
    const store = async (historyDays: Parameters<typeof definitions.allocateNext>[6]) =>
      await definitions.allocateNext({ processId, source, semanticProfile, startCapabilities, sourceOverlay }, null, [], undefined, undefined, undefined, historyDays);
    await assert.rejects(store({ kind: "days", days: 2_147_483_648 }));
    assert.deepEqual(await definitions.listVersions("Kept"), before);
    const { version } = await store(undefined);
    assert.deepEqual([await kept(version), await round()], [{ kind: "notRead" }, [version]], "a version stored without them is read as one from before");
  });

  test("a version that an old server stored after the upgrade is unread, gets its row once and is then read once", async () => {
    const before = await definitions.listVersions("Kept");
    const { processId, source, semanticProfile, startCapabilities, sourceOverlay } = before.find(({ version }) => version === 1)!;
    const { version } = await definitions.allocateNext({ processId, source, semanticProfile, startCapabilities, sourceOverlay }, null, []);
    await runtime.query({ text: "DELETE FROM bpmn_platform.definition_history_days WHERE process_id = $1 AND version = $2", values: [Buffer.from("Kept"), version] });
    const rows = async (): Promise<unknown> =>
      (await runtime.query({ text: "SELECT process_id, version, kind, days, stated, read_again_at_epoch_ms FROM bpmn_platform.definition_history_days ORDER BY process_id, version" })).rows;
    const others = await rows();
    const pages = new DefinitionDeploymentService(engine, artifacts, definitions);
    assert.deepEqual([await kept(version), (await pages.getNotices({ processId: "Kept", version }))?.historyDays], [{ kind: "notRead" }, { kind: "notRead" }],
      "an operator's default must not reach a version whose file nobody has read");
    assert.deepEqual(await round(), [], "without a row nothing would ever read it");

    const add = async (): Promise<void> => { await new MissingHistoryDays({ runtime, now: () => 0, reportFailure: (error) => { throw error; } }).addWhenDue(); };
    await Promise.all([add(), add()]);
    assert.deepEqual([await kept(version), await round(), await kept(version)], [{ kind: "notRead" }, [version], { kind: "days", days: 30 }]);
    await add();
    assert.deepEqual([await round(), await round()], [[], []]);
    await runtime.query({ text: "DELETE FROM bpmn_platform.definition_history_days WHERE process_id = $1 AND version = $2", values: [Buffer.from("Kept"), version] });
    assert.deepEqual(await rows(), others, "no other version was touched");
    await add();
    assert.deepEqual(await round(), [version]);
  });

  test("a version whose name a disk damaged gets no row under that name, which would keep the repair in the backup guide from writing the right one", async () => {
    const [right, damaged] = [Buffer.from("Kept"), Buffer.from("\u00ffept", "latin1")];
    const rename = (from: Uint8Array, to: Uint8Array) => ({ text: "UPDATE bpmn_platform.definition_versions SET process_id = $2 WHERE process_id = $1 AND version = 1", values: [from, to] });
    await runtime.transaction(async (session) => {
      await session.query({ text: "SET LOCAL session_replication_role = replica" });
      await session.query(rename(right, damaged));
    });
    await new MissingHistoryDays({ runtime, now: () => 0, reportFailure: (error) => { throw error; } }).addWhenDue();
    assert.equal((await runtime.query(rename(damaged, right))).rowCount, 1);
    assert.deepEqual(await kept(1), { kind: "days", days: 30 });
  });

  test("what every Worker asks several times a second reads a few pages, however many versions were read before", async (context) => {
    const asked: PostgresqlQuery[] = [];
    const watched: PostgresqlRuntime = {
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { asked.push(query); return await runtime.query<Row>(query); },
      transaction: async () => assert.fail("the list of what is due needs no transaction"), withDedicatedSession: async () => assert.fail("nor a session of its own"),
      databaseClockEpochMs: async () => await runtime.databaseClockEpochMs(), close: async () => undefined,
    };
    await new PostgresqlDefinitionsRecoveryCandidateSource(watched).listCandidateKeys(DefinitionsRecoveryFamily.HistoryDays, 100);
    await runtime.transaction(async (session) => {
      await session.query({ text: "SET LOCAL session_replication_role = replica" });
      await session.query({ text: `INSERT INTO bpmn_platform.definition_history_days (process_id, version, kind)
        SELECT convert_to('Many', 'UTF8'), number, 'none' FROM generate_series(1, 50000) AS number` });
    });
    await runtime.query({ text: "VACUUM (ANALYZE) bpmn_platform.definition_history_days" });
    const { rows: [size] } = await runtime.query({ text: "SELECT relpages FROM pg_class WHERE oid = 'bpmn_platform.definition_history_days'::regclass" });
    assert.ok(Number(size!.relpages) > 200, "the table is large enough to tell a look at all of it");
    assert.ok(asked.length > 0);
    for (const query of asked) for (const way of waysToPlan(query)) {
      const { Plan: plan } = await runtime.transaction(async (session) => await explainFor(way, session, "ANALYZE, BUFFERS", query)) as { Plan: Readonly<Record<string, number>> };
      const pages = plan["Shared Hit Blocks"]! + plan["Shared Read Blocks"]!;
      context.diagnostic(`${String(pages)} pages of ${String(size!.relpages)}`);
      assert.ok(pages <= 10, `${String(pages)} pages: ${query.text}`);
    }
  });
}
