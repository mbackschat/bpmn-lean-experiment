/**
 * Whether everything that people gave an instance whose engine Worker hung ends right through the product itself (`.github/completions-beside-2.md`).
 * usage: node hangs-through-product.measure.ts. A figure begins with READING, a verdict with RESULT.
 * The platform's server and its recovery Worker are the built programs over PostgreSQL, Temporal is a real server, and this program only gives, looks and lets the Worker hang.
 */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { setTimeout as pause } from "node:timers/promises";

import { completeWork, createEngineHostRuntime, engineProcessLocatorForCanonicalProcess, engineProcessWorkflowId } from "@bpmn-lean/engine-api";
import {
  decodeDefinitionDeployResult, decodeProcessInstanceStartResult, decodePublicIncidentSnapshot, decodeWorkClaimResult, decodeWorkTaskSnapshot, definitionVersionStartPath, executionPublicationPath,
  incidentActionPath, incidentsPath, workTaskClaimPath, workTaskCompletionPath, workTasksPath,
} from "@bpmn-lean/platform-contracts";
import { sendingOnce } from "@bpmn-lean/temporal-host/host";
import { EffectResultKind } from "@bpmn-lean/temporal-host/worker";

import { createCachedLocalEnvironment, environmentNamespace, ShowcaseWorker } from "../../src/host-worker.ts";
import type { EffectRegistration } from "../../src/host-worker.ts";
import { migrate, withDatabase, withPlatform } from "./restore-support.ts";
import type { Platform, Temporal } from "./restore-support.ts";

const names = ["P0", "P1", "P2", "P3", "P4"] as const;
const results = new Map<string, string>(names.map((name) => [name, "NOT MEASURED"]));
const tell = (text: string) => { console.log(`READING product: ${text}`); };
const bar = (name: typeof names[number], holds: boolean, figures: string) => {
  results.set(name, `${holds ? "HOLDS" : "FALLS"}: ${figures}`);
  console.log(`RESULT product: ${name}: ${results.get(name)!}`);
};
const s = (ms: number): string => `${(ms / 1_000).toFixed(1)} s`;

const base = process.env.BPMN_TEST_POSTGRES_URL!;
const databaseName = `bpmn_hangs_${String(process.pid)}`;
const databaseUrl = new URL(base);
databaseUrl.pathname = `/${databaseName}`;
const database = databaseUrl.toString();
/** The queue that `withPlatform` names to the platform. */
const taskQueue = "bpmn-semantic";

const steps = ["Call1", "Call2", "Call3"];
const tasks = ["Task1", "Task2", "Task3", "Task4"];
const all = [...steps, ...tasks];
const model = `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:hangs">
  <bpmn:process id="Hangs" isExecutable="true"><bpmn:startEvent id="Start"/><bpmn:parallelGateway id="Split"/><bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Split"/>
  ${steps.map((id) => `<bpmn:serviceTask id="${id}" camunda:type="external" camunda:topic="mail"/>`).join("")}
  ${tasks.map((id) => `<bpmn:userTask id="${id}" name="${id}" camunda:candidateGroups="reviewers"/>`).join("")}
  ${all.map((id) => `<bpmn:endEvent id="End${id}"/><bpmn:sequenceFlow id="To${id}" sourceRef="Split" targetRef="${id}"/><bpmn:sequenceFlow id="From${id}" sourceRef="${id}" targetRef="End${id}"/>`).join("")}
  </bpmn:process></bpmn:definitions>`;

let isMended = false;
const calls = new Map<string, number>();
const mail: EffectRegistration = {
  protocol: "urn:bpmn-lean:effect-protocol:camunda-external-task-v1", operation: "mail",
  handler: async ({ occurrence }) => {
    const key = `${occurrence.processInstanceId}/${occurrence.elementId}`;
    calls.set(key, (calls.get(key) ?? 0) + 1);
    return await Promise.resolve(isMended ? { kind: EffectResultKind.Success, outputs: [] } : { kind: EffectResultKind.TechnicalFailure });
  },
};
const json = (value: object) => ({ type: "application/json", content: JSON.stringify(value) });

const environment = await createCachedLocalEnvironment({ identity: "hangs-through-product", downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
const namespace = environmentNamespace(environment);
const serve = async () => await ShowcaseWorker.start(environment, { taskQueue, identity: "hangs-through-product-worker", effects: [mail] });

/** Takes every Task of the queue and answers none, as a Worker that hangs, until `signal`. */
async function hanging(signal: AbortSignal): Promise<number> {
  const { connection, workflowService } = environment.client;
  let taken = 0;
  while (!signal.aborted) {
    try {
      const { workflowExecution } = await connection.withAbortSignal(signal, () => connection.withDeadline(Date.now() + 30_000, () =>
        workflowService.pollWorkflowTaskQueue({ namespace, taskQueue: { name: taskQueue }, identity: "hangs" })));
      if ((workflowExecution?.workflowId ?? "") !== "") taken += 1;
    } catch (error) {
      if (!signal.aborted) { tell(`the Worker that hangs could not ask: ${String(error).slice(0, 200)}`); await pause(1_000); }
    }
  }
  return taken;
}

async function until(what: string, limitMs: number, isSo: () => Promise<boolean>): Promise<boolean> {
  for (const stop = Date.now() + limitMs; Date.now() < stop; await pause(500)) if (await isSo()) return true;
  tell(`${what} was not seen within ${s(limitMs)}`);
  return false;
}

/** What one direct sending is told at this moment, with the server's whole words. It names a task that does not exist, so a sending that is taken changes nothing. */
async function probed(instance: string): Promise<string> {
  const runtime = createEngineHostRuntime({ address: environment.address, tls: null, namespace, taskQueue, connectTimeoutMs: 5_000, reportFailure: () => undefined,
    served: { timers: true, messages: true, effects: true, userTasks: true, calls: true } });
  const began = Date.now();
  try {
    const answer = await sendingOnce(async () => await completeWork({
      host: runtime.host, locator: engineProcessLocatorForCanonicalProcess(taskQueue, instance), hostingProcessInstanceId: instance,
      completion: { commandId: "probe-of-nobody", taskId: { processInstanceId: instance, elementId: "Nobody", activation: 1 }, values: [] },
    }, Date.now() + 7_500));
    return `answered after ${s(Date.now() - began)}: ${JSON.stringify(answer)}`;
  } catch (error) {
    const told: string[] = [];
    for (let cause = error; cause instanceof Error; cause = cause.cause) told.push(`${cause.name} ${String((cause as { code?: unknown }).code ?? "")}: ${cause.message}`);
    return `refused after ${s(Date.now() - began)}: ${told.join("; ")}`;
  } finally {
    await runtime.close();
  }
}

type End = Readonly<{ id: string; outcome: string }>;
/** Every end that the platform recorded, of actions and of completions. */
async function ends(): Promise<readonly End[]> {
  return await withDatabase(database, async (sql) => (await sql(`
    SELECT convert_from(action_id, 'UTF8') AS id, action_outcome AS outcome FROM bpmn_platform.operate_incident_action_audit_outbox WHERE action_outcome IN ('committed', 'rejected', 'outcomeUnknown')
    UNION ALL SELECT convert_from(action_id, 'UTF8'), action_outcome FROM bpmn_platform.work_audit_outbox WHERE action_outcome IN ('committed', 'rejected', 'outcomeUnknown')
  `)).map(({ id, outcome }) => ({ id: String(id), outcome: String(outcome) })));
}

async function play(platform: Platform): Promise<void> {
  const deployed = await platform.ask("POST", "/api/v1/definitions?sourceId=hangs.bpmn&semanticProfile=cibseven-2.2.0", { type: "application/bpmn+xml", content: model });
  assert.equal(deployed.status, 201, JSON.stringify(deployed.body));
  assert.equal(decodeDefinitionDeployResult(deployed.body).status, "deployed");
  const start = async (startId: string): Promise<string> => {
    const { status, body } = await platform.ask("PUT", definitionVersionStartPath("Hangs", 1, startId), json({ initialVariables: [] }));
    const result = decodeProcessInstanceStartResult(body);
    if (status !== 201 || result.status !== "started") throw new Error(JSON.stringify(body));
    return result.instance.processInstanceId;
  };
  const [worked, cancelled] = [await start("worked"), await start("cancelled")];
  const incidentsOf = async (instance: string) => decodePublicIncidentSnapshot((await platform.ask("GET", incidentsPath())).body).incidents.filter(({ hostingInstance }) => hostingInstance.processInstanceId === instance);
  const tasksOf = async (instance: string) => decodeWorkTaskSnapshot((await platform.ask("GET", workTasksPath())).body).tasks.filter(({ task }) => task.id.processInstanceId === instance);
  const isFilled = async () => (await Promise.all([worked, cancelled].map(async (instance) => (await incidentsOf(instance)).length === steps.length && (await tasksOf(instance)).length === tasks.length))).every(Boolean);
  assert.ok(await until("three incidents and four tasks of each instance", 150_000, isFilled), "THE FILL IS WRONG, nothing was measured");
  isMended = true;
  tell("each of the two instances has three incidents and four tasks, as the platform lists them");
  const given: (() => Promise<string>)[] = [];
  const told = async (id: string, path: string, body: object) => { const began = Date.now(); const { status } = await platform.ask("PUT", path, json(body)); return `${id} ${String(status)} ${s(Date.now() - began)}`; };
  for (const { task } of await tasksOf(worked)) {
    const id = `complete-${task.id.elementId}`;
    const claim = await platform.ask("PUT", workTaskClaimPath(task.id), json({ actionId: `claim-${id}`, expectedGeneration: 0 }));
    assert.equal(claim.status, 201, JSON.stringify(claim.body));
    const { generation } = decodeWorkClaimResult(claim.body).claim;
    given.push(async () => await told(id, workTaskCompletionPath(id), { taskId: task.id, expectedClaimGeneration: generation, submittedValues: [] }));
  }
  for (const [name, instance] of [["worked", worked], ["cancelled", cancelled]] as const) {
    const found = await incidentsOf(instance);
    for (const { incident, availableInteractions: [retry] } of found) given.push(async () => await told(`retry-${name}-${incident.id.effectId.elementId}`, incidentActionPath(`retry-${name}-${incident.id.effectId.elementId}`), retry!));
    if (name === "cancelled") given.push(async () => await told("cancel", incidentActionPath("cancel"), found[0]!.availableInteractions[1]!));
  }
  assert.equal(given.length, 11);

  await worker!.shutdown();
  worker = null;
  const over = new AbortController();
  const hangs = hanging(over.signal);
  const fellSilent = Date.now();
  const answers = Promise.all(given.map(async (give, place) => { await pause(place * 50); return await give(); }));
  const attemptOf = async (instance: string) => Number((await environment.client.workflowService.describeWorkflowExecution({ namespace, execution: { workflowId: engineProcessWorkflowId(taskQueue, instance) } })).pendingWorkflowTask?.attempt ?? 0);
  // Server 1.31.2 refuses each Update from the third attempt on (`service/history/api/updateworkflow/api.go`, `failUpdateWorkflowTaskAttemptCount`).
  const hasFailed = await until("the third attempt of the Workflow Task", 120_000, async () => await attemptOf(worked) >= 3 && await attemptOf(cancelled) >= 3);
  tell(`the attempts of the two Workflow Tasks ${s(Date.now() - fellSilent)} after the Worker hung: ${String(await attemptOf(worked))} and ${String(await attemptOf(cancelled))}`);
  const probe = await probed(worked);
  if (hasFailed) bar("P0", probe.includes("Workflow Task in failed state"), `a sending to the instance was ${probe}`);
  tell(`what the people were told: ${(await answers).join(" | ")}`);
  // The recovery Worker meets the refusal as well.
  await pause(20_000);
  const early = await ends();
  over.abort();
  tell(`the Worker hung for ${s(Date.now() - fellSilent)} and took ${String(await hangs)} Tasks; ends recorded meanwhile: ${JSON.stringify(early)}`);
  const back = Date.now();
  worker = await serve();
  const isOver = await until("an end of each of the eleven", 240_000, async () => new Set((await ends()).map(({ id }) => id).filter((id) => !id.startsWith("claim-"))).size === 11);
  const tookMs = Date.now() - back;
  await pause(15_000);
  const found = (await ends()).filter(({ id }) => !id.startsWith("claim-"));
  const of = (id: string) => found.filter((end) => end.id === id).map(({ outcome }) => outcome);
  const wanted = [...tasks.map((id) => `complete-${id}`), ...steps.map((id) => `retry-worked-${id}`)];
  tell(`the ends: ${JSON.stringify(found)}`);
  bar("P1", isOver && tookMs <= 180_000 && wanted.every((id) => of(id).join() === "committed"), `${String(wanted.filter((id) => of(id).join() === "committed").length)} of 7 of the instance that goes on have one end, committed, and the last of all eleven came ${s(tookMs)} after the Worker was back; at most 180 s is allowed`);
  const callsOf = (instance: string) => steps.map((id) => calls.get(`${instance}/${id}`) ?? 0);
  const stillOpen = [(await tasksOf(worked)).length, (await incidentsOf(worked)).length];
  bar("P2", callsOf(worked).every((times) => times === 4) && stillOpen.every((count) => count === 0), `its three steps were called ${callsOf(worked).join(", ")} times, 4 each are wanted, three until the incident and one for the Retry; ${String(stillOpen[0])} tasks and ${String(stillOpen[1])} incidents are open, none is wanted`);
  const status = async (instance: string) => ((await platform.ask("GET", executionPublicationPath({ processInstanceId: instance, afterRevision: 0 }))).body as Readonly<{ current?: Readonly<{ state?: Readonly<{ status?: string }> }> }>).current?.state?.status;
  const retries = steps.map((id) => `retry-cancelled-${id}`);
  bar("P3", of("cancel").join() === "committed" && retries.every((id) => of(id).length === 1) && await status(cancelled) === "cancelled" && callsOf(cancelled).every((times) => times <= 4),
    `the other instance is ${String(await status(cancelled))}; its Cancel: ${of("cancel").join()}; its Retries: ${retries.map((id) => of(id).join("+") || "no end").join(", ")}; its steps were called ${callsOf(cancelled).join(", ")} times`);
  const open = await withDatabase(database, async (sql) => await sql(`
    SELECT convert_from(action_id, 'UTF8') AS id, state FROM bpmn_platform.operate_incident_actions WHERE state IN ('reserved', 'submitting', 'indeterminate')
    UNION ALL SELECT convert_from(action_id, 'UTF8'), state FROM bpmn_platform.work_completions WHERE state IN ('reserved', 'submitting', 'indeterminate')`));
  const twice = [...new Set(found.map(({ id }) => id))].filter((id) => of(id).length > 1);
  bar("P4", open.length === 0 && twice.length === 0, `${String(open.length)} are still open ${JSON.stringify(open)}, and ${String(twice.length)} have more than one end ${JSON.stringify(twice)}; none is wanted of either`);
  const lines = platform.output().split("\n").filter((line) => /incident-action|work\.completion/u.test(line));
  tell(`what the platform's log says of these families, ${String(lines.length)} lines: ${lines.slice(0, 4).map((line) => line.slice(0, 500)).join(" | ")}`);
}

let worker: ShowcaseWorker | null = null;
const limit = setTimeout(() => { console.log("READING product: PART NOT WHOLE, cut off after 800 s"); process.exit(1); }, 800_000);
try {
  await withDatabase(base, async (sql) => await sql(`CREATE DATABASE ${databaseName}`));
  await migrate(database);
  worker = await serve();
  await withPlatform(database, { address: environment.address, namespace } as Temporal, play);
} catch (error) {
  tell(`PART NOT WHOLE: ${String(error instanceof Error ? error.stack : error).slice(0, 3_000)}`);
}
clearTimeout(limit);
for (const [name, result] of results) if (result === "NOT MEASURED") console.log(`RESULT product: ${name}: NOT MEASURED`);
await Promise.race([(async () => { await worker?.shutdown(); await environment.teardown(); })().catch(() => undefined), pause(20_000)]);
process.exit([...results.values()].includes("NOT MEASURED") ? 1 : 0);
