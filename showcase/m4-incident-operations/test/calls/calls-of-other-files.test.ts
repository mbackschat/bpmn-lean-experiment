/**
 * Processes that call processes of other files, over a real Temporal and a real PostgreSQL in shared mode: called from an installation that
 * is older than such calls, through three files with a form in the innermost, after newer versions of what they call, by a version that the
 * engine could not take at first, after the platform's database was put back from a backup made before any of them, and as a caller that is
 * cancelled or goes on in a new Temporal Run while it waits in a called file.
 */
import assert from "node:assert/strict";
import { mkdtemp, readdir, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import {
  decodeDefinitionCallsResponse, decodeDefinitionDeployResult, decodeFlowNodeMetricsResult, decodeIncidentActionApiResponse, decodeLostDefinitionVersionsResponse,
  decodeProcessInstanceStartResult, decodePublicExecutionPublicationPage, decodePublicTaskDetail, decodeWorkTaskSnapshot, definitionCallsPath, definitionVersionStartPath,
  executionPublicationPath, flowNodeMetricsPath, incidentActionPath, lostDefinitionVersionsPath, workTaskPath, workTasksPath,
} from "@bpmn-lean/platform-contracts";
import type { DefinitionCallsResponse, DeployedDefinitionVersion, PublicWorkTask } from "@bpmn-lean/platform-contracts";

import { completeTask, copyDatabase, letTenMinutesPass, migrate, startTemporal, withDatabase, withPlatform } from "../restore/restore-support.ts";
import type { Platform, Temporal } from "../restore/restore-support.ts";

const base = process.env.BPMN_TEST_POSTGRES_URL;
if (base === undefined) throw new TypeError("BPMN_TEST_POSTGRES_URL is required");
const databases = ["live", "backup", "second"].map((name) => `bpmn_calls_${name}_${String(process.pid)}`);
const [live, backup, second] = databases.map((name) => {
  const url = new URL(base);
  url.pathname = `/${name}`;
  return url.toString();
}) as [string, string, string];

/** A file of one process that takes `steps` one after the other. */
const file = (processId: string, ...steps: readonly Readonly<{ id: string; xml: string }>[]) => {
  const order = ["Start", ...steps.map(({ id }) => id), "End"];
  const flows = order.slice(1).map((to, at) => `<bpmn:sequenceFlow id="To${to}" sourceRef="${order[at]!}" targetRef="${to}"/>`);
  return `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
    id="Definitions" targetNamespace="urn:calls-of-other-files"><bpmn:process id="${processId}" isExecutable="true"><bpmn:startEvent id="Start"/>
    ${[...steps.map(({ xml }) => xml), ...flows].reduce((all, one) => all + one, "")}<bpmn:endEvent id="End"/></bpmn:process></bpmn:definitions>`;
};
const call = (called: string) => ({ id: "Call", xml: `<bpmn:callActivity id="Call" calledElement="${called}"><bpmn:extensionElements>
  <camunda:in source="granted" target="granted"/><camunda:out source="granted" target="granted"/></bpmn:extensionElements></bpmn:callActivity>` });
const review = (name: string, form = "") => ({ id: "Review", xml: `<bpmn:userTask id="Review" name="${name}" camunda:candidateGroups="reviewers">${form}</bpmn:userTask>` });
const decision = '<bpmn:extensionElements><camunda:formData><camunda:formField id="granted" type="boolean"/></camunda:formData></bpmn:extensionElements>';
const credit = (name: string) => file("Credit", review(name, decision));
const payment = file("Payment", call("Credit"));
const order = file("Order", call("Payment"), review("Send the goods", decision));
const [limit, risk] = [file("Limit"), file("Risk", call("Limit"))];
const granted = (value: boolean) => ({ kind: "boolean", value });
/** The form of both tasks while `granted` has the value. */
const shows = (value: boolean) => [{ key: "granted", type: "boolean", currentValue: granted(value), compatibility: "compatible" }];
/** The Events after which this server suggests a new Run: more than a fresh Run has, and few enough to reach by hand. */
const eventsOfARun = 500;

const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-calls-"));
let temporal: Temporal | null = null;
/** An instance of `Credit` from before the upgrade, and one of `Order` that waits in the version of `Credit` of that time. */
let old: string;
let waiting: string;
let ordered: DeployedDefinitionVersion;

before(async () => {
  await withDatabase(base, async (sql) => await sql(`CREATE DATABASE ${databases[0]!}`));
  await migrate(live);
  temporal = await startTemporal(join(directory, "temporal.db"), ["--dynamic-config-value", `limit.historyCount.suggestContinueAsNew=${String(eventsOfARun)}`]);
  await temporal.serve();
  old = await withPlatform(live, temporal, async (platform) => {
    await deploy(platform, credit("Check the credit"));
    const instance = await start(platform, "Credit", "old");
    await untilTasksOf(platform, [instance]);
    return instance;
  });
  await repeatMigration51(live);
  for (const copy of databases.slice(1)) await copyDatabase(base, databases[0]!, copy);
});

after(async () => {
  try {
    await temporal?.stop();
  } finally {
    await withDatabase(base, async (sql) => { for (const name of databases) await sql(`DROP DATABASE IF EXISTS ${name} WITH (FORCE)`); });
    await rm(directory, { recursive: true, force: true });
  }
});

test("a process from before the upgrade is called by a new file and then tells its caller, and its old instance goes on", async () => {
  await withPlatform(live, temporal!, async (platform) => {
    assert.deepEqual(callersOf(await callsOf(platform, "Credit", 1)), { numbers: [], callers: [], behind: 0 });
    assert.deepEqual((await deploy(platform, payment)).notices, ["platform.calls Payment version 1: Credit version 1"]);
    assert.deepEqual(callersOf(await callsOf(platform, "Credit", 1)), { numbers: ["Credit 1 of 1"], callers: ["Payment"], behind: 0 });
    await untilTasksOf(platform, [old]);
  });
});

test("a form in the innermost of three files is completed to the end of the order, in the version it began with, while a newer one shows who is behind", async () => {
  await withPlatform(live, temporal!, async (platform) => {
    ({ definition: ordered } = await deploy(platform, order));
    const instance = await start(platform, "Order", "one");
    waiting = await start(platform, "Order", "two");
    await untilTasksOf(platform, [old, instance, waiting]);

    assert.equal((await deploy(platform, credit("Check the credit twice"))).callersBehind, 2);
    const newest = await callsOf(platform, "Credit", 2);
    assert.deepEqual(callersOf(newest), { numbers: ["Credit 2 of 2"], callers: ["Order", "Payment"], behind: 2 });
    const steps = newest.callersInForce.listed.find(({ caller }) => caller.processId === "Order")?.steps;
    assert.deepEqual(steps, { listed: [{ processId: "Payment", file: "Payment" }, { processId: "Order", file: "Order" }], more: 0, cycle: null });

    const asked = await taskOf(platform, instance);
    assert.deepEqual([asked.task.name, asked.task.calledProcess?.processId], ["Check the credit", "Credit"]);
    assert.deepEqual(await formOf(platform, asked), shows(false));
    await completeOrder(platform, instance);
    await untilTasksOf(platform, [old, waiting]);
    await untilOrdersEnd(platform, 1);
  });
});

test("a platform put back from a backup from before all calls gets the files back from the outermost, with what they call, and the order that waits", async () => {
  await withPlatform(backup, temporal!, async (platform) => {
    const { versions } = decodeLostDefinitionVersionsResponse((await platform.ask("GET", lostDefinitionVersionsPath())).body);
    assert.deepEqual(versions.map(({ processId, version }) => `${processId} ${String(version)}`).sort(), ["Credit 2", "Order 1", "Payment 1"]);
    // The outermost comes first: the engine has it with the versions it calls.
    assert.deepEqual((await deploy(platform, order)).notices, ["platform.versionRestored Order: 1", "platform.calls Order version 1: Payment version 1"]);
    const uploads = async () => (await callsOf(platform, "Order", 1)).calls!.listed.map(({ path }) => path.at(-1)!)
      .map(({ processId, version, upload }) => `${processId} ${String(version)} ${upload === null ? "unknown" : "known"}`).sort();
    assert.deepEqual(await uploads(), ["Credit 1 known", "Payment 1 unknown"]);
    for (const [source, processId] of [[payment, "Payment"], [credit("Check the credit twice"), "Credit"]] as const) {
      assert.equal((await deploy(platform, source)).notices[0], `platform.versionRestored ${processId}: ${processId === "Credit" ? "2" : "1"}`);
    }
    assert.deepEqual(await uploads(), ["Credit 1 known", "Payment 1 known"]);
    await untilOrderWaits(platform, backup);
  });
});

test("the same backup gets the files back from the innermost, where each finds what it calls", async () => {
  await withPlatform(second, temporal!, async (platform) => {
    const told: (readonly string[])[] = [];
    for (const source of [credit("Check the credit twice"), payment, order]) told.push((await deploy(platform, source)).notices);
    assert.deepEqual(told, [
      ["platform.versionRestored Credit: 2"],
      ["platform.versionRestored Payment: 1", "platform.calls Payment version 1: Credit version 1"],
      ["platform.versionRestored Order: 1", "platform.calls Order version 1: Payment version 1"],
    ]);
    await untilOrderWaits(platform, second);
  });
});

test("an order that waits in a called file is cancelled with what it called, and the others go on", async () => {
  await withPlatform(live, temporal!, async (platform) => {
    const instance = await start(platform, "Order", "cancelled");
    await untilTasksOf(platform, [old, waiting, instance]);
    const cancel = async () => {
      const content = JSON.stringify({ kind: "cancelInstance", processInstanceId: instance });
      const answer = decodeIncidentActionApiResponse((await platform.ask("PUT", incidentActionPath("cancel-order"), { type: "application/json", content })).body);
      return "error" in answer ? JSON.stringify(answer) : answer.state;
    };
    let state = await cancel();
    for (let left = 40; state === "indeterminate" && left > 0; left -= 1) {
      await delay(250);
      state = await cancel();
    }
    assert.equal(state, "committed");
    await untilTasksOf(platform, [old, waiting]);
    const { processId: definitionKey, version, source: { sha256 }, semanticProfile: profile, sourceOverlay } = ordered;
    const definition = { ref: { definitionKey, version, sha256 }, profile, sourceOverlay };
    await platform.until(executionPublicationPath({ processInstanceId: instance, afterRevision: 0 }), "the cancelled order", (body) =>
      decodePublicExecutionPublicationPage(body, { definition, processInstanceId: instance, afterRevision: 0 }).current?.state.status === "cancelled");
  });
});

test("an order whose Temporal Run ends for a next one while it waits in a called file goes on to its end", async (context) => {
  await withPlatform(live, temporal!, async (platform) => {
    const instance = await start(platform, "Order", "long");
    await untilTasksOf(platform, [old, waiting, instance]);
    context.diagnostic(`a new Run after ${String(await temporal!.rollOver(instance, eventsOfARun))} changes`);
    assert.deepEqual(await formOf(platform, await taskOf(platform, instance)), shows(false));
    await completeOrder(platform, instance);
    await untilTasksOf(platform, [old, waiting]);
    await untilOrdersEnd(platform, 2);
  });
});

test("a version that the engine could not take with what it calls comes into use by itself once a deployment ends the reason", async (context) => {
  await withPlatform(live, temporal!, async (platform) => {
    await deploy(platform, limit);
    await deploy(platform, risk);
    // With the options of another profile, none of the profile of `Risk` can call it.
    await deploy(platform, limit, "bpmn-2.0.2");
    await storeUntaken(live, "Risk");
    await platform.until(definitionCallsPath("Risk", 2), "why the version is held back", (body) => {
      const { state, refusal } = decodeDefinitionCallsResponse(body);
      return state === "pending" && refusal?.code === "host.call.options";
    });
    await deploy(platform, limit);
    const freedAt = Date.now();
    const taken = decodeDefinitionCallsResponse(await platform.until(definitionCallsPath("Risk", 2), "the version in use", (body) => decodeDefinitionCallsResponse(body).state === "registered"));
    context.diagnostic(`in use ${String(Date.now() - freedAt)} ms after the reason ended`);
    assert.deepEqual([taken.refusal, taken.calls?.listed.map(({ path }) => path.at(-1)?.version)], [null, [3]]);
  });
});

async function deploy(platform: Platform, content: string, profile = "cibseven-2.2.0"): Promise<Readonly<{ definition: DeployedDefinitionVersion; notices: readonly string[]; callersBehind: number | null }>> {
  const { status, body } = await platform.ask("POST", `/api/v1/definitions?sourceId=calls.bpmn&semanticProfile=${profile}`, { type: "application/bpmn+xml", content });
  assert.equal(status, 201, JSON.stringify(body));
  const result = decodeDefinitionDeployResult(body);
  if (result.status !== "deployed") throw new Error(JSON.stringify(result));
  return { definition: result.definition, notices: result.notices.map(({ code, element, detail }) => `${code} ${element}: ${detail}`), callersBehind: result.callersBehind ?? null };
}

async function start(platform: Platform, processId: string, startId: string): Promise<string> {
  const content = JSON.stringify({ initialVariables: [{ name: "granted", value: granted(false) }] });
  const { status, body } = await platform.ask("PUT", definitionVersionStartPath(processId, 1, startId), { type: "application/json", content });
  assert.equal(status, 201, JSON.stringify(body));
  const result = decodeProcessInstanceStartResult(body);
  if (result.status !== "started") throw new Error(JSON.stringify(result));
  return result.instance.processInstanceId;
}

async function callsOf(platform: Platform, processId: string, version: number): Promise<DefinitionCallsResponse> {
  const { status, body } = await platform.ask("GET", definitionCallsPath(processId, version));
  assert.equal(status, 200, JSON.stringify(body));
  return decodeDefinitionCallsResponse(body);
}

function callersOf({ numbers, callersInForce: { listed, behind } }: DefinitionCallsResponse) {
  return { numbers: numbers.map(({ processId, version, newest }) => `${processId} ${String(version)} of ${String(newest)}`), callers: listed.map(({ caller }) => caller.processId).sort(), behind };
}

/** Waits until the task list is whole and holds one task of each of `instances` and no other. */
async function untilTasksOf(platform: Platform, instances: readonly string[], between?: () => Promise<void>): Promise<void> {
  await platform.until(workTasksPath(), `the tasks of ${String(instances.length)} instances alone`, (body) => {
    const { tasks, unread, unrecordedInstances } = decodeWorkTaskSnapshot(body);
    return unread === undefined && unrecordedInstances === undefined &&
      JSON.stringify(tasks.map(({ hostingInstance }) => hostingInstance.processInstanceId).sort()) === JSON.stringify([...instances].sort());
  }, between);
}

async function taskOf(platform: Platform, instance: string): Promise<PublicWorkTask> {
  const { tasks } = decodeWorkTaskSnapshot((await platform.ask("GET", workTasksPath())).body);
  return tasks.find(({ hostingInstance }) => hostingInstance.processInstanceId === instance) ?? assert.fail("the instance has no task");
}

/** Grants the credit in the innermost file and completes the order's own task, which shows that the answer came back through both calls. */
async function completeOrder(platform: Platform, instance: string): Promise<void> {
  await completeTask(platform, (await taskOf(platform, instance)).task.id, `grant-${instance}`, [{ key: "granted", value: granted(true) }]);
  await platform.until(workTasksPath(), "the last task of the order", (body) => decodeWorkTaskSnapshot(body).tasks.some(({ task }) => task.name === "Send the goods"));
  const last = await taskOf(platform, instance);
  assert.deepEqual(await formOf(platform, last), shows(true));
  await completeTask(platform, last.task.id, `send-${instance}`, [{ key: "granted", value: granted(true) }]);
}

/** Waits until a platform that was put back finds the order that waits in `Credit`, with its form. */
async function untilOrderWaits(platform: Platform, database: string): Promise<void> {
  await untilTasksOf(platform, [old, waiting], async () => { await letTenMinutesPass(database); });
  const asked = await taskOf(platform, waiting);
  assert.deepEqual([asked.task.name, await formOf(platform, asked)], ["Check the credit", shows(false)]);
}

/** Waits until the statistics tell that `count` orders came to their end, for which every Run of theirs is read. */
async function untilOrdersEnd(platform: Platform, count: number): Promise<void> {
  await platform.until(flowNodeMetricsPath("Order", 1), "the end of the order", (body) => {
    const metrics = decodeFlowNodeMetricsResult(body, ordered);
    return metrics.kind === "available" && metrics.snapshot.flowNodes.some(({ elementId, completed }) => elementId === "End" && completed === count);
  });
}

async function formOf(platform: Platform, { task }: PublicWorkTask) {
  const { status, body } = await platform.ask("GET", workTaskPath(task.id));
  assert.equal(status, 200, JSON.stringify(body));
  return decodePublicTaskDetail(body).form?.fields ?? [];
}

/**
 * Leaves the database as an update from the release before migration 0051 does: that one only added what is dropped here, so its own
 * statements, run once more, make it anew and empty. The later migrations stay as they are, since none of them touches it.
 */
async function repeatMigration51(database: string): Promise<void> {
  const directory = new URL("../../../../platform/modules/definitions/migrations/", import.meta.url);
  const name = (await readdir(directory)).find((candidate) => candidate.startsWith("0051_")) ?? assert.fail("migration 0051 is gone");
  const migration = await readFile(new URL(name, directory), "utf8");
  await withDatabase(database, async (sql) => {
    const setEpoch = async (epoch: number) => {
      await sql("ALTER TABLE bpmn_platform_meta.schema_epoch DROP CONSTRAINT schema_epoch_epoch_check");
      await sql(`UPDATE bpmn_platform_meta.schema_epoch SET epoch = ${String(epoch)}`);
      await sql(`ALTER TABLE bpmn_platform_meta.schema_epoch ADD CONSTRAINT schema_epoch_epoch_check CHECK (epoch = ${String(epoch)})`);
    };
    const present = Number((await sql("SELECT epoch FROM bpmn_platform_meta.schema_epoch"))[0]?.epoch);
    await sql("DROP TABLE bpmn_platform.definition_reached_processes, bpmn_platform.definition_newest_processes, bpmn_platform.definition_processes");
    await sql("DROP SEQUENCE bpmn_platform.definition_saved_order");
    await setEpoch(50);
    await sql(migration);
    await setEpoch(present);
  });
}

/** Stores version 1 of `processId` once more as version 2, as a server leaves it that stops before it asks the engine. */
async function storeUntaken(database: string, processId: string): Promise<void> {
  const first = `process_id = convert_to('${processId}', 'UTF8') AND version = 1`;
  await withDatabase(database, async (sql) => {
    await sql(`
      WITH stored AS (
        INSERT INTO bpmn_platform.definition_versions
        SELECT (jsonb_populate_record(version_one, '{"version": 2}')).* FROM bpmn_platform.definition_versions AS version_one WHERE ${first}
        RETURNING process_id
      )
      UPDATE bpmn_platform.definition_version_heads SET next_version = 3 WHERE process_id IN (SELECT process_id FROM stored)
    `);
    await sql(`
      INSERT INTO bpmn_platform.definition_processes (process_id, version, declared_json, called_json, saved_order)
      SELECT process_id, 2, declared_json, called_json, nextval('bpmn_platform.definition_saved_order') FROM bpmn_platform.definition_processes WHERE ${first}
    `);
  });
}
