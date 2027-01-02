/**
 * Runs the repository's invoice model twice over a real Temporal, a real PostgreSQL and the product's own server and recovery Worker, and tells how many
 * rows the product itself wrote for each instance: once on the straight way, and once with one rework. The second is what the trial copies.
 *
 * usage: node sample.ts <name of the database that it creates and leaves>
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { setTimeout as delay } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { decodeDefinitionDeployResult, decodeProcessInstanceStartResult, decodeWorkTaskSnapshot, definitionVersionStartPath, workTasksPath } from "@bpmn-lean/platform-contracts";
import { EffectResultKind } from "@bpmn-lean/temporal-host/worker";

import type { EffectRegistration } from "../../src/host-worker.ts";
import { completeTask, migrate, startTemporal, withDatabase, withPlatform } from "../restore/restore-support.ts";
import type { Platform } from "../restore/restore-support.ts";

const [databaseName] = process.argv.slice(2);
assert.ok(databaseName !== undefined && /^[a-z_]+$/u.test(databaseName));
const base = process.env.BPMN_TEST_POSTGRES_URL!;
const database = Object.assign(new URL(base), { pathname: `/${databaseName}` }).toString();
const fixtures = new URL("../../../../packages/bpmn-source/test/fixtures/", import.meta.url);
const model = "business-public-delivery/invoice-rework.bpmn";

/** An entry of about the length of an invoice's own text. Every identifier of the trial ends with 32 digits that the copies replace. */
const entry = (number: string) => `${number}: 10 boxes of paper A4 at 4.50, freight 12.00, supplier Nordlicht Papier GmbH, due in 30 days, cost centre 4711`;
const digits = (name: string) => createHash("sha256").update(name).digest("hex").slice(0, 32);

const validator: EffectRegistration = {
  protocol: "urn:bpmn-lean:effect-protocol:activity-v1", operation: "invoiceValidator",
  handler: async ({ arguments: inputs }) => ({
    kind: EffectResultKind.Success,
    outputs: [{ name: "result", value: { kind: "string", value: JSON.stringify(inputs).includes("DRAFT") ? "rework" : "valid" } }],
  }),
};

async function deploy(platform: Platform): Promise<Readonly<{ processId: string; version: number }>> {
  const overlay = await readFile(new URL("mixed-task-invoice-rework.overlay.json", fixtures));
  const form = new FormData();
  form.append("bpmn", new Blob([await readFile(new URL(model, fixtures))], { type: "application/bpmn+xml" }), "invoice-rework.bpmn");
  form.append("sourceOverlay", new Blob([overlay], { type: "application/json" }), "source-overlay.json");
  form.append("sourceOverlayId", new Blob(["invoice-handlers"], { type: "text/plain" }), "source-overlay-id.txt");
  form.append("sourceOverlaySha256", createHash("sha256").update(overlay).digest("hex"));
  const body = new Response(form);
  const { status, body: answer } = await platform.ask("POST", "/api/v1/definitions?sourceId=invoice-rework.bpmn&semanticProfile=cibseven-2.2.0", {
    type: body.headers.get("content-type")!, content: await body.text(),
  });
  assert.equal(status, 201, JSON.stringify(answer));
  const result = decodeDefinitionDeployResult(answer);
  if (result.status !== "deployed") throw new Error(JSON.stringify(result));
  return result.definition;
}

/** Starts an instance as a person does, and claims and completes each of its tasks with one of `entries`. */
async function run(platform: Platform, kind: string, { processId, version }: Readonly<{ processId: string; version: number }>, entries: readonly string[]) {
  const startId = `start-${digits(kind)}`;
  const { status, body } = await platform.ask("PUT", definitionVersionStartPath(processId, version, startId), {
    type: "application/json", content: JSON.stringify({ initialVariables: [{ name: "request", value: { kind: "string", value: entry("INV-2026-0416") } }] }),
  });
  assert.ok(status === 200 || status === 201, JSON.stringify(body));
  const started = decodeProcessInstanceStartResult(body);
  if (started.status !== "started") throw new Error(JSON.stringify(started));
  const { processInstanceId } = started.instance;
  let last = "";
  for (const [index, text] of entries.entries()) {
    const found = await platform.until(workTasksPath(), `task ${String(index + 1)} of ${kind}`, (shown) =>
      decodeWorkTaskSnapshot(shown).tasks.some(({ hostingInstance, task }) => hostingInstance.processInstanceId === processInstanceId && JSON.stringify(task.id) !== last));
    const open = decodeWorkTaskSnapshot(found).tasks.find(({ hostingInstance }) => hostingInstance.processInstanceId === processInstanceId)!;
    last = JSON.stringify(open.task.id);
    await completeTask(platform, open.task.id, `complete-${digits(`${kind}-${String(index)}`)}`, [{ key: "request", value: { kind: "string", value: text } }]);
  }
  return { kind, processInstanceId, startId };
}

/** What is still missing until the product has done all that it does for ended instances. */
const unsettled = (ids: readonly string[]) => {
  const named = ids.map((id) => `'${id.replaceAll("'", "''")}'::bytea`).toString();
  return `
    SELECT what FROM (
      SELECT 'not closed in the list of instances' AS what, count(*) FILTER (WHERE observation = 'closed') <> ${String(ids.length)} AS is_open FROM bpmn_platform.operate_process_instances WHERE process_instance_id IN (${named})
      UNION ALL SELECT 'not closed in Work', count(*) FILTER (WHERE observation = 'closed') <> ${String(ids.length)} FROM bpmn_platform.work_processes WHERE process_instance_id IN (${named})
      UNION ALL SELECT 'steps not counted', bool_or(NOT counted) FROM bpmn_platform.operate_process_instances WHERE process_instance_id IN (${named})
      UNION ALL SELECT 'a history not read to its end', count(*) FILTER (WHERE status = 'healthy' AND head_revision = producer_head_revision) <> ${String(ids.length)} FROM bpmn_platform.operate_execution_publications WHERE process_instance_id IN (${named})
      UNION ALL SELECT 'steps not read to their end', count(*) FILTER (WHERE status = 'healthy' AND head_revision = producer_head_revision) <> ${String(ids.length)} FROM bpmn_platform.operate_flow_node_occurrence_publications WHERE process_instance_id IN (${named})
      UNION ALL SELECT 'a start not told to both lists', count(*) FILTER (WHERE state = 'confirmed' AND NOT operate_pending AND NOT work_pending) <> ${String(ids.length)} FROM bpmn_platform.confirmed_process_instances WHERE process_instance_id IN (${named})
      UNION ALL SELECT 'a reading that no whole look took away yet', count(*) > 0 FROM bpmn_platform.instance_readings WHERE process_instance_id IN (${named})
      UNION ALL SELECT 'an action not copied', count(*) > 0 FROM bpmn_platform.work_audit_outbox WHERE NOT delivered
    ) AS each WHERE is_open IS NOT FALSE`;
};

const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-deletion-"));
await withDatabase(base, async (sql) => await sql(`CREATE DATABASE ${databaseName}`));
await migrate(database);
const temporal = await startTemporal(join(directory, "temporal.db"));
try {
  await temporal.serve([validator]);
  const ran = await withPlatform(database, temporal, async (platform) => {
    const definition = await deploy(platform);
    const all = [
      await run(platform, "straight", definition, [entry("INV-2026-0417"), entry("INV-2026-0417 booked")]),
      await run(platform, "rework", definition, [entry("DRAFT of INV-2026-0417"), entry("INV-2026-0417"), entry("INV-2026-0417 booked")]),
    ];
    for (const endsAt = Date.now() + 240_000; ;) {
      const open = await withDatabase(database, async (sql) => await sql(unsettled(all.map(({ processInstanceId }) => processInstanceId))));
      if (open.length === 0) return all;
      if (Date.now() > endsAt) throw new Error(`the ended instances never came to rest: ${JSON.stringify(open)}`);
      await delay(500);
    }
  });
  await withDatabase(database, async (sql) => {
    await sql("CREATE SCHEMA bpmn_trial");
    await sql("CREATE TABLE bpmn_trial.samples (kind text PRIMARY KEY, process_instance_id text NOT NULL, start_id text NOT NULL)");
    for (const { kind, processInstanceId, startId } of ran) {
      await sql(`INSERT INTO bpmn_trial.samples VALUES ('${kind}', '${processInstanceId.replaceAll("'", "''")}', '${startId}')`);
    }
  });
  console.log(`READING sample: the product ran ${fileURLToPath(new URL(model, fixtures)).split("/").slice(-5).join("/")}, ${String(ran.length)} instances, to their end, and has read and copied everything of them`);
} finally {
  await temporal.stop();
  await rm(directory, { recursive: true, force: true });
}
