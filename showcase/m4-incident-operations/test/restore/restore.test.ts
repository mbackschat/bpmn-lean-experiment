/**
 * What the backup and restore guide promises, over a real Temporal and a real PostgreSQL: the platform's database put back from an older
 * backup, Temporal put back to an older state, and Temporal emptied. All begin at one installation that went on after its backups
 * were made. Beside them an instance that somebody deleted in Temporal, since a release rests on the same answer of the server.
 */
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import {
  decodeDefinitionDeployResult, decodeInstanceReleaseRefusal, decodeInstanceReleaseResult, decodeLostDefinitionVersionsResponse, decodeProcessInstanceSearchPage, decodeProcessInstanceStartResult,
  decodePublicEnginePopulation, decodePublicUnknownInstances, decodeWorkTaskSnapshot, definitionVersionStartPath, enginePopulationPath, instanceReleasePath, lostDefinitionVersionsPath, processInstancesPath, unknownInstancesPath, workTasksPath,
} from "@bpmn-lean/platform-contracts";

import { backUpTemporal, migrate, startTemporal, withDatabase, withPlatform } from "./restore-support.ts";
import type { Answer, Platform, Temporal } from "./restore-support.ts";

const base = process.env.BPMN_TEST_POSTGRES_URL;
if (base === undefined) throw new TypeError("BPMN_TEST_POSTGRES_URL is required");
const source = await readFile(new URL("../../../../scenarios/user-task-assignment-form-metadata/process.bpmn", import.meta.url), "utf8");
const changed = `${source}\n<!-- another version -->\n`;
const processId = "Process_UserTaskMetadata";

const databases = ["live", "backup"].map((name) => `bpmn_restore_${name}_${String(process.pid)}`);
const [live, backup] = databases.map((name) => {
  const url = new URL(base);
  url.pathname = `/${name}`;
  return url.toString();
}) as [string, string];

const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-restore-"));
const [temporalFile, temporalBackup] = [join(directory, "temporal.db"), join(directory, "temporal-backup.db")];
let temporal: Temporal | null = null;
/** The instances that began before the backups, and since then in the first and in the second version. */
let known: string;
let since: readonly string[];

before(async () => {
  await withDatabase(base, async (sql) => await sql(`CREATE DATABASE ${databases[0]!}`));
  await migrate(live);
  temporal = await startTemporal(temporalFile);
  await temporal.serve();
  known = await withPlatform(live, temporal, async (platform) => {
    assert.deepEqual(await deploy(platform, source), [1]);
    const instance = await start(platform, 1, "before");
    await untilTasksOf(platform, [instance]);
    return instance;
  });
  await copyDatabase();
  backUpTemporal(temporalFile, temporalBackup);
  since = await withPlatform(live, temporal, async (platform) => {
    const first = await start(platform, 1, "since");
    assert.deepEqual(await deploy(platform, changed), [2]);
    const instances = [first, await start(platform, 2, "since")];
    await untilTasksOf(platform, [known, ...instances]);
    // The platform now saw how far the engine is.
    assert.equal((await engine(platform)).look, "same");
    return instances;
  });
});

after(async () => {
  try {
    await temporal?.stop();
  } finally {
    await withDatabase(base, async (sql) => { for (const name of databases) await sql(`DROP DATABASE IF EXISTS ${name} WITH (FORCE)`); });
    await rm(directory, { recursive: true, force: true });
  }
});

test("a platform put back from an older backup gets its lost version back under its number, and every instance with its task", async () => {
  await withPlatform(backup, temporal!, async (platform) => {
    const { body } = await platform.ask("GET", lostDefinitionVersionsPath());
    assert.deepEqual(decodeLostDefinitionVersionsResponse(body).versions.map(({ version, current }) => [version, current]), [[2, true]]);
    assert.deepEqual(await deploy(platform, changed), [2, "platform.versionRestored"]);
    await untilTasksOf(platform, [known, ...since], letTheSearchGoOn);
    const { instances, takenUp } = decodeProcessInstanceSearchPage((await platform.ask("GET", processInstancesPath({}))).body);
    assert.deepEqual(instances.map(({ processInstanceId }) => processInstanceId).sort(), [known, ...since].sort());
    assert.deepEqual([...takenUp].sort(), [...since].sort(), "only what the backup lacked is marked");
  });
});

test("an instance deleted in Temporal is missed alone and released, and is asked for later without coming back", async () => {
  await temporal!.forget(known);
  await withPlatform(backup, temporal!, async (platform) => {
    await untilUnknown(platform, [known]);
    await letAnHourPass(backup);
    const refused = await release(platform, 1, [known, ...since]);
    assert.deepEqual([refused.status, decodeInstanceReleaseRefusal(refused.body).refused], [409, {
      reason: "unknownInstancesChanged", changed: since.map((processInstanceId) => ({ processInstanceId, why: "known" })),
    }]);
    assert.equal((await release(platform, 2, [known])).status, 200);
    await untilTasksOf(platform, since);
    await untilAskedAgain(platform);
    const { unknown, runningAgain } = decodePublicUnknownInstances((await platform.ask("GET", unknownInstancesPath())).body);
    assert.deepEqual([unknown, runningAgain], [0, { count: 0, first: [] }]);
    await untilTasksOf(platform, since);
  });
});

test("after Temporal is put back alone, the instances it lost are found, released with a confirmation, and the lists are whole again", async () => {
  await temporal!.stop();
  temporal = null;
  temporal = await startTemporal(temporalBackup);
  await temporal.serve();
  await withPlatform(live, temporal, async (platform) => {
    const { look, known: seen } = await engine(platform);
    assert.equal(look, "same");
    assert.notEqual(seen?.olderSince ?? null, null, "the platform saw more of the engine than Temporal shows");
    await untilUnknown(platform, since);
    await platform.until(workTasksPath(), "a task list that says what it lacks", (body) =>
      decodeWorkTaskSnapshot(body).unread?.causes.some(({ cause, processInstances }) => cause === "unknown" && processInstances === 2) === true);
    await letAnHourPass(live);
    const refused = await release(platform, 1, since);
    assert.equal(refused.status, 409, JSON.stringify(refused.body));
    assert.equal(decodeInstanceReleaseRefusal(refused.body).refused.reason, "temporalStateOlder");
    const released = await release(platform, 2, since, { temporalPutBack: true });
    assert.equal(released.status, 200, JSON.stringify(released.body));
    assert.equal(decodeInstanceReleaseResult(released.body).released, 2);
    await untilTasksOf(platform, [known]);
  });
});

test("an emptied Temporal is told as one without the engine, one set up there again as another engine, and neither lets anything be released", async () => {
  await temporal!.stop();
  temporal = null;
  const emptied = temporal = await startTemporal(join(directory, "temporal-emptied.db"));
  await withPlatform(live, emptied, async (platform) => {
    const refusal = async (attempt: number) => {
      const { status, body } = await release(platform, attempt, [known]);
      return [status, decodeInstanceReleaseRefusal(body).refused];
    };
    const told = async () => {
      const { look, hasRegisteredVersion } = await engine(platform);
      const { population, instances } = decodePublicUnknownInstances((await platform.ask("GET", unknownInstancesPath())).body);
      return [look, hasRegisteredVersion, population, instances];
    };
    assert.deepEqual(await told(), ["absent", true, "absent", []]);
    assert.deepEqual(await refusal(3), [409, { reason: "populationNotConfirmed", population: "absent" }]);
    await emptied.serve();
    assert.deepEqual(await told(), ["other", true, "other", []]);
    assert.deepEqual(await refusal(4), [409, { reason: "populationNotConfirmed", population: "other" }]);
  });
});

async function deploy(platform: Platform, content: string): Promise<readonly unknown[]> {
  const { status, body } = await platform.ask("POST", "/api/v1/definitions?sourceId=restore.bpmn&semanticProfile=cibseven-2.2.0", { type: "application/bpmn+xml", content });
  assert.equal(status, 201, JSON.stringify(body));
  const result = decodeDefinitionDeployResult(body);
  if (result.status !== "deployed") throw new Error(JSON.stringify(result));
  return [result.definition.version, ...result.notices.map(({ code }) => code)];
}

async function start(platform: Platform, version: number, startId: string): Promise<string> {
  const { status, body } = await platform.ask("PUT", definitionVersionStartPath(processId, version, startId), { type: "application/json", content: '{"initialVariables":[]}' });
  assert.equal(status, 201, JSON.stringify(body));
  const result = decodeProcessInstanceStartResult(body);
  if (result.status !== "started") throw new Error(JSON.stringify(result));
  return result.instance.processInstanceId;
}

/** Asks for a release; `attempt` makes its ID, which is another one for each question to one database. */
async function release(platform: Platform, attempt: number, processInstanceIds: readonly string[], confirmed: Readonly<{ temporalPutBack?: true }> = {}): Promise<Answer> {
  return await platform.ask("PUT", instanceReleasePath(`00000000-0000-4000-8000-00000000000${String(attempt)}`), {
    type: "application/json", content: JSON.stringify({ processInstanceIds, ...confirmed }),
  });
}

/** Waits until exactly `instances` are told as unknown to the engine. */
async function untilUnknown(platform: Platform, instances: readonly string[]): Promise<void> {
  await platform.until(unknownInstancesPath(), `${String(instances.length)} instances alone as unknown`, (body) => JSON.stringify(
    decodePublicUnknownInstances(body).instances.map(({ instance }) => instance.processInstanceId).sort()) === JSON.stringify([...instances].sort()));
}

/** Makes the released instance due, which else is looked for once a day, and waits until it was asked for. */
async function untilAskedAgain(platform: Platform): Promise<void> {
  const watch = "bpmn_platform.operate_released_instance_watch";
  await withDatabase(backup, async (sql) => {
    await sql(`UPDATE ${watch} SET asks_at_epoch_ms = 0`);
    let asked = false;
    await platform.until(enginePopulationPath(), "the question for the released instance", () => asked, async () => {
      await letTheSearchGoOn();
      asked = (await sql(`SELECT 1 FROM ${watch} WHERE asks_at_epoch_ms = 0`)).length === 0;
    });
  });
}

async function engine(platform: Platform) {
  return decodePublicEnginePopulation((await platform.ask("GET", enginePopulationPath())).body);
}

/** Waits until the task list is whole and holds one task of each of `instances` and no other. */
async function untilTasksOf(platform: Platform, instances: readonly string[], between?: () => Promise<void>): Promise<void> {
  await platform.until(workTasksPath(), `the tasks of ${String(instances.length)} instances alone`, (body) => {
    const { tasks, unread, unrecordedInstances } = decodeWorkTaskSnapshot(body);
    return unread === undefined && unrecordedInstances === undefined &&
      JSON.stringify(tasks.map(({ hostingInstance }) => hostingInstance.processInstanceId).sort()) === JSON.stringify([...instances].sort());
  }, between);
}

/** Copies the live database, which nobody may be connected to; a connection can end a moment later than its process. */
async function copyDatabase(): Promise<void> {
  await withDatabase(base!, async (sql) => {
    for (let left = 20; ; left -= 1) {
      try {
        await sql(`CREATE DATABASE ${databases[1]!} TEMPLATE ${databases[0]!}`);
        return;
      } catch (error: unknown) {
        if (left === 0) throw error;
        await delay(250);
      }
    }
  });
}

/** Ends the ten minutes between two rounds of the search, and those for which it leaves a young instance to its caller. */
async function letTheSearchGoOn(): Promise<void> {
  await withDatabase(backup, async (sql) => {
    await sql(`UPDATE bpmn_platform.operate_instance_search SET rests_until_epoch_ms = 0, revision = revision + 1 WHERE rests_until_epoch_ms > floor(extract(epoch FROM clock_timestamp()) * 1000)`);
    await sql(`UPDATE bpmn_platform.operate_unrecorded_instances SET asks_at_epoch_ms = 0 WHERE asks_at_epoch_ms > floor(extract(epoch FROM clock_timestamp()) * 1000)`);
  });
}

/** Puts back by two hours since when the engine was found and the instances were missed; a release asks for one hour of each. */
async function letAnHourPass(database: string): Promise<void> {
  await withDatabase(database, async (sql) => {
    await sql("UPDATE bpmn_platform.operate_engine_population SET same_since_epoch_ms = same_since_epoch_ms - 7200000, revision = revision + 1");
    await sql("UPDATE bpmn_platform.operate_process_instances SET unknown_to_engine_since_epoch_ms = unknown_to_engine_since_epoch_ms - 7200000 WHERE unknown_to_engine_since_epoch_ms IS NOT NULL");
  });
}
