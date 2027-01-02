/**
 * Whether everything that people gave an instance whose engine Worker hung ends right through the product itself (`.github/completions-beside-3.md`).
 * usage: node hangs-through-product.measure.ts. A figure begins with READING, a verdict with RESULT.
 * The platform's server and its recovery Worker are the built programs over PostgreSQL, Temporal is a real server, and this program only gives, looks and lets the Worker hang.
 */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { setTimeout as pause } from "node:timers/promises";

import { completeWork, createEngineHostRuntime, engineProcessLocatorForCanonicalProcess, engineProcessWorkflowId } from "@bpmn-lean/engine-api";
import {
  decodeDefinitionDeployResult, decodeProcessInstanceStartResult, decodePublicIncidentSnapshot, decodeWorkClaimResult, decodeWorkTaskSnapshot, definitionVersionStartPath, executionPublicationPath,
  incidentActionPath, incidentsPath, workTaskClaimPath, workTaskCompletionPath, workTaskPath, workTasksPath,
} from "@bpmn-lean/platform-contracts";
import { sendingOnce } from "@bpmn-lean/temporal-host/host";
import { EffectResultKind } from "@bpmn-lean/temporal-host/worker";

import { createCachedLocalEnvironment, environmentNamespace, ShowcaseWorker } from "../../src/host-worker.ts";
import type { EffectRegistration } from "../../src/host-worker.ts";
import { migrate, withDatabase, withPlatform } from "./restore-support.ts";
import type { Platform, Temporal } from "./restore-support.ts";

const names = ["P0", "Q1", "T1", "P1", "P2", "T2", "P3", "P5", "P4"] as const;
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

const gate = 4_711;
/** Has each new completion wait before it is stored, after the engine was asked about its task, until nobody holds the lock `gate`, and 4.2 s at most, since the server gives up a statement after 5 s. */
const gateText = `
  CREATE FUNCTION public.hangs_wait() RETURNS trigger LANGUAGE plpgsql AS $$
  BEGIN
    WHILE clock_timestamp() < statement_timestamp() + interval '4.2 seconds' AND NOT pg_try_advisory_xact_lock_shared(${String(gate)}) LOOP PERFORM pg_sleep(0.05); END LOOP;
    RETURN NEW;
  END $$`;

type Update = Readonly<{ element: string; commandId: string; outcome: string }>;
/** Every completion of a task that the instance took as an Update, in all its Runs, with the answer that Temporal keeps of it. */
async function completionsTaken(instance: string): Promise<readonly Update[]> {
  const { client } = environment;
  const workflowId = engineProcessWorkflowId(taskQueue, instance);
  const read = (data: Uint8Array | null | undefined): unknown => JSON.parse(new TextDecoder().decode(data ?? new Uint8Array()));
  const taken: Update[] = [];
  let runs = 0;
  for (let runId: string | undefined, left = 20; left > 0; left -= 1) {
    const events = (await client.workflow.getHandle(workflowId, runId).fetchHistory()).events ?? [];
    runs += 1;
    const answers = new Map<string, string>();
    for (const { workflowExecutionUpdateCompletedEventAttributes: completed } of events) {
      const answer = completed?.outcome?.success?.payloads?.[0]?.data;
      if (completed != null) answers.set(completed.meta?.updateId ?? "", answer == null ? "failed" : String((read(answer) as Readonly<{ outcome?: unknown }>).outcome));
    }
    for (const { workflowExecutionUpdateAcceptedEventAttributes: accepted } of events) {
      const given = accepted?.acceptedRequest?.input?.args?.payloads?.[0]?.data;
      if (given == null) continue;
      const stimulus = read(given) as Readonly<{ commandId?: string; occurrence?: Readonly<{ elementId?: string }>; action?: Readonly<{ kind?: string }> }>;
      if (stimulus.action?.kind !== "completeUserTask") continue;
      taken.push({ element: String(stimulus.occurrence?.elementId), commandId: String(stimulus.commandId), outcome: answers.get(accepted?.acceptedRequest?.meta?.updateId ?? "") ?? "no answer" });
    }
    const before = events[0]?.workflowExecutionStartedEventAttributes?.continuedExecutionRunId ?? "";
    if (before === "") break;
    runId = before;
  }
  tell(`the history of ${String(runs)} Runs of the instance that goes on was read`);
  return taken;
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
  const beside = [await start("beside-1"), await start("beside-2")];
  const every = [worked, cancelled, ...beside];
  const incidentsOf = async (instance: string) => decodePublicIncidentSnapshot((await platform.ask("GET", incidentsPath())).body).incidents.filter(({ hostingInstance }) => hostingInstance.processInstanceId === instance);
  const tasksOf = async (instance: string) => decodeWorkTaskSnapshot((await platform.ask("GET", workTasksPath())).body).tasks.filter(({ task }) => task.id.processInstanceId === instance);
  const isFilled = async () => (await Promise.all(every.map(async (instance) => (await incidentsOf(instance)).length === steps.length && (await tasksOf(instance)).length === tasks.length))).every(Boolean);
  assert.ok(await until("three incidents and four tasks of each of the four instances", 150_000, isFilled), "THE FILL IS WRONG, nothing was measured");
  isMended = true;
  tell("each of the four instances has three incidents and four tasks, as the platform lists them");
  type Told = Readonly<{ id: string; status: number; code: string; tookMs: number }>;
  const press = async (id: string, path: string, body: object): Promise<Told> => {
    const began = Date.now();
    const answer = await platform.ask("PUT", path, json(body));
    return { id, status: answer.status, code: String((answer.body as Readonly<{ error?: Readonly<{ code?: unknown }> }>).error?.code ?? ""), tookMs: Date.now() - began };
  };
  const words = ({ id, status, code, tookMs }: Told): string => `${id} ${String(status)}${code === "" ? "" : ` ${code}`} ${s(tookMs)}`;
  const actions: (() => Promise<Told>)[] = [];
  const completions: { id: string; give: () => Promise<Told> }[] = [];
  const workedTasks = await tasksOf(worked);
  for (const { task } of workedTasks) {
    const id = `complete-${task.id.elementId}`;
    const claim = await platform.ask("PUT", workTaskClaimPath(task.id), json({ actionId: `claim-${id}`, expectedGeneration: 0 }));
    assert.equal(claim.status, 201, JSON.stringify(claim.body));
    const { generation } = decodeWorkClaimResult(claim.body).claim;
    completions.push({ id, give: async () => await press(id, workTaskCompletionPath(id), { taskId: task.id, expectedClaimGeneration: generation, submittedValues: [] }) });
  }
  const act = (id: string, interaction: object): void => { actions.push(async () => await press(id, incidentActionPath(id), interaction)); };
  for (const [name, instance] of [["worked", worked], ["cancelled", cancelled]] as const) {
    for (const { incident, availableInteractions } of await incidentsOf(instance)) act(`retry-${name}-${incident.id.effectId.elementId}`, availableInteractions.find(({ kind }) => kind === "retryIncident")!);
  }
  act("cancel", { kind: "cancelInstance", processInstanceId: cancelled });
  for (const [place, instance] of beside.entries()) {
    const [{ availableInteractions }] = await incidentsOf(instance) as [Awaited<ReturnType<typeof incidentsOf>>[number]];
    act(`retry-beside-${String(place + 1)}`, availableInteractions.find(({ kind }) => kind === "retryIncident")!);
    act(`cancel-beside-${String(place + 1)}`, availableInteractions.find(({ kind }) => kind === "cancelIncidentProcess")!);
  }
  assert.deepEqual([actions.length, completions.length], [11, 4]);
  const everyId = 15;

  // Two completions are held between the reading of their task and their storing, so that they are stored and sent once the engine is silent.
  await withDatabase(database, async (sql) => { await sql(gateText); await sql("CREATE TRIGGER hangs_wait BEFORE INSERT ON bpmn_platform.work_completions FOR EACH ROW EXECUTE FUNCTION public.hangs_wait()"); });
  const over = new AbortController();
  let held: Promise<readonly Told[]> = Promise.resolve([]);
  let hangs: Promise<number> = Promise.resolve(0);
  let fellSilent = Date.now();
  await withDatabase(database, async (sql) => {
    await sql(`SELECT pg_advisory_lock(${String(gate)})`);
    held = Promise.all(completions.slice(0, 2).map(async ({ give }) => await give()));
    const began = Date.now();
    const waiting = async () => Number((await sql("SELECT count(*) AS count FROM pg_stat_activity WHERE application_name = 'bpmn-platform-api' AND wait_event = 'PgSleep'"))[0]!.count);
    let most = 0;
    while (most < 2 && Date.now() - began < 3_000) { most = Math.max(most, await waiting()); await pause(10); }
    tell(`${String(most)} completions had read their task and waited to be stored ${s(Date.now() - began)} after they were given; 2 are wanted`);
    fellSilent = Date.now();
    const gone = worker!.shutdown().then(() => { tell(`the Worker was gone ${s(Date.now() - fellSilent)} after it was told to go`); });
    hangs = hanging(over.signal);
    // The connection keeps the lock for as long as it is used.
    for (let isGone = false; !isGone && Date.now() - fellSilent < 3_500; await sql("SELECT 1")) isGone = await Promise.race([gone.then(() => true), pause(100).then(() => false)]);
    void gone.catch((error: unknown) => { tell(`the Worker did not go: ${String(error).slice(0, 200)}`); });
  });
  worker = null;
  const answers = Promise.all([held, ...completions.slice(2).map(async ({ give }) => await give()), ...actions.map(async (give, place) => { await pause(place * 50); return await give(); })]);
  const page = Promise.all(([["a task", workTaskPath(workedTasks[3]!.task.id)], ["the tasks", workTasksPath()], ["the incidents", incidentsPath()], ["the instance", executionPublicationPath({ processInstanceId: worked, afterRevision: 0 })]] as const)
    .map(async ([name, path]) => { const began = Date.now(); const { status } = await platform.ask("GET", path); return `${name} ${String(status)} ${s(Date.now() - began)}`; }));
  const attemptOf = async (instance: string) => Number((await environment.client.workflowService.describeWorkflowExecution({ namespace, execution: { workflowId: engineProcessWorkflowId(taskQueue, instance) } })).pendingWorkflowTask?.attempt ?? 0);
  // Server 1.31.2 refuses each Update from the third attempt on (`service/history/api/updateworkflow/api.go`, `failUpdateWorkflowTaskAttemptCount`).
  const hasFailed = await until("the third attempt of the Workflow Task", 120_000, async () => await attemptOf(worked) >= 3 && await attemptOf(cancelled) >= 3);
  tell(`the attempts of the two Workflow Tasks ${s(Date.now() - fellSilent)} after the Worker hung: ${String(await attemptOf(worked))} and ${String(await attemptOf(cancelled))}`);
  const probe = await probed(worked);
  if (hasFailed) bar("P0", probe.includes("Workflow Task in failed state"), `a sending to the instance was ${probe}`);
  const told = (await answers).flat();
  tell(`what the people were told: ${told.map(words).join(" | ")}`);
  tell(`what the pages were told: ${(await page).join(" | ")}`);
  const stored = (await withDatabase(database, async (sql) => await sql("SELECT convert_from(action_id, 'UTF8') AS id, state FROM bpmn_platform.work_completions"))).map(({ id, state }) => ({ id: String(id), state: String(state) }));
  const unstored = completions.filter(({ id }) => !stored.some((one) => one.id === id));
  tell(`the completions that are stored while the engine is silent: ${JSON.stringify(stored)}`);
  const late = told.filter(({ tookMs }) => tookMs > 26_000);
  const wrong = told.filter(({ id, status, code }) => unstored.some((one) => one.id === id) ? status !== 503 || code !== "workSnapshotUnavailable" : status !== 202);
  const figures = `of ${String(told.length)} answers ${String(wrong.length)} are not the wanted ones and ${String(late.length)} came after more than 26 s; ${String(stored.length)} completions were stored, for which 202 is wanted as for the actions, and 503 workSnapshotUnavailable for the ${String(unstored.length)} others`;
  if (stored.some(({ state }) => state !== "committed") && unstored.length > 0) bar("Q1", wrong.length === 0 && late.length === 0, figures);
  else tell(`Q1 and T1 had no case of their own: ${figures}`);
  // The recovery Worker meets the refusal as well, and only its own lines say so: one line in five minutes for the same failure of a family.
  const families = ["operate.incident-action", "work.completion"];
  const refusedOnes = () => platform.output().split("\n").filter((line) => line.includes('"event":"recoveryFailure"') && /"code":9[,}]/u.test(line));
  const isMet = (family: string) => refusedOnes().some((line) => line.includes(`"family":"${family}"`));
  const areMet = hasFailed && await until("the refusal with code 9 in the log of the recovery Worker for both families", 150_000, async () => await Promise.resolve(families.every(isMet)));
  const early = (await ends()).filter(({ id }) => !id.startsWith("claim-"));
  if (areMet) bar("T1", early.length === 0, `the recovery Worker was refused with code 9 for actions and for completions while the engine was silent, and ${String(early.length)} ends were recorded by then ${JSON.stringify(early)}; none is wanted`);
  tell(`the recovery Worker was refused with code 9 for ${families.filter(isMet).join(" and ") || "no family"}`);
  over.abort();
  tell(`the Worker hung for ${s(Date.now() - fellSilent)} and took ${String(await hangs)} Tasks`);
  const back = Date.now();
  worker = await serve();
  const again = await Promise.all(unstored.map(async ({ give }) => {
    const met: Told[] = [];
    for (const stop = Date.now() + 120_000; Date.now() < stop && (met.length === 0 || met.at(-1)!.status === 503); await pause(1_000)) met.push(await give());
    return met.map(words).join(", ");
  }));
  tell(`the same presses again once the Worker was back: ${again.join(" | ")}`);
  const isOver = await until(`an end of each of the ${String(everyId)}`, 240_000, async () => new Set((await ends()).map(({ id }) => id).filter((id) => !id.startsWith("claim-"))).size === everyId);
  const tookMs = Date.now() - back;
  await pause(15_000);
  const found = (await ends()).filter(({ id }) => !id.startsWith("claim-"));
  const of = (id: string) => found.filter((end) => end.id === id).map(({ outcome }) => outcome);
  const wanted = [...tasks.map((id) => `complete-${id}`), ...steps.map((id) => `retry-worked-${id}`)];
  tell(`the ends: ${JSON.stringify(found)}`);
  bar("P1", isOver && tookMs <= 180_000 && wanted.every((id) => of(id).join() === "committed"), `${String(wanted.filter((id) => of(id).join() === "committed").length)} of 7 of the instance that goes on have one end, committed, and the last of all ${String(everyId)} came ${s(tookMs)} after the Worker was back; at most 180 s is allowed`);
  const callsOf = (instance: string) => steps.map((id) => calls.get(`${instance}/${id}`) ?? 0);
  const stillOpen = [(await tasksOf(worked)).length, (await incidentsOf(worked)).length];
  bar("P2", callsOf(worked).every((times) => times === 4) && stillOpen.every((count) => count === 0), `its three steps were called ${callsOf(worked).join(", ")} times, 4 each are wanted, three until the incident and one for the Retry; ${String(stillOpen[0])} tasks and ${String(stillOpen[1])} incidents are open, none is wanted`);
  const status = async (instance: string) => ((await platform.ask("GET", executionPublicationPath({ processInstanceId: instance, afterRevision: 0 }))).body as Readonly<{ current?: Readonly<{ state?: Readonly<{ status?: string }> }> }>).current?.state?.status;
  // The direct sending of P0 names a task that is none of these.
  const taken = (await completionsTaken(worked)).filter(({ element }) => tasks.includes(element));
  const workedIs = await status(worked);
  bar("T2", workedIs === "completed" && tasks.every((id) => taken.filter(({ element, outcome }) => element === id && outcome === "committed").length === 1) && taken.length === tasks.length,
    `the instance is ${String(workedIs)}, completed is wanted; Temporal took ${String(taken.length)} completions, one committed for each of the four tasks is wanted: ${JSON.stringify(taken)}`);
  const retries = steps.map((id) => `retry-cancelled-${id}`);
  bar("P3", of("cancel").join() === "committed" && retries.every((id) => of(id).length === 1) && await status(cancelled) === "cancelled" && callsOf(cancelled).every((times) => times <= 4),
    `the other instance is ${String(await status(cancelled))}; its Cancel: ${of("cancel").join()}; its Retries: ${retries.map((id) => of(id).join("+") || "no end").join(", ")}; its steps were called ${callsOf(cancelled).join(", ")} times`);
  const pairs = await Promise.all(beside.map(async (instance, place) => {
    const [retry, cancel, is] = [of(`retry-beside-${String(place + 1)}`).join("+"), of(`cancel-beside-${String(place + 1)}`).join("+"), String(await status(instance))];
    return { retry, cancel, is, retryWon: retry === "committed" && cancel === "rejected" && is === "running", cancelWon: cancel === "committed" && is === "cancelled" && retry !== "" && retry !== "committed" };
  }));
  const pairsTold = `the Retry and the Cancel of one and the same incident, and the instance: ${pairs.map(({ retry, cancel, is }) => `${retry || "no end"}, ${cancel || "no end"}, ${is}`).join(" | ")}; wanted is committed, rejected, running, or a Cancel that is committed and an instance that is cancelled`;
  if (pairs.every(({ cancelWon }) => cancelWon)) tell(`P5 had no case of its own, since each Cancel came first: ${pairsTold}`);
  else bar("P5", pairs.every(({ retryWon, cancelWon }) => retryWon || cancelWon), pairsTold);
  const open = await withDatabase(database, async (sql) => await sql(`
    SELECT convert_from(action_id, 'UTF8') AS id, state FROM bpmn_platform.operate_incident_actions WHERE state IN ('reserved', 'submitting', 'indeterminate')
    UNION ALL SELECT convert_from(action_id, 'UTF8'), state FROM bpmn_platform.work_completions WHERE state IN ('reserved', 'submitting', 'indeterminate')`));
  const twice = [...new Set(found.map(({ id }) => id))].filter((id) => of(id).length > 1);
  bar("P4", open.length === 0 && twice.length === 0, `${String(open.length)} are still open ${JSON.stringify(open)}, and ${String(twice.length)} have more than one end ${JSON.stringify(twice)}; none is wanted of either`);
  const lines = platform.output().split("\n").filter((line) => /incident-action|work\.completion/u.test(line));
  tell(`what the platform's log says of these families, ${String(lines.length)} lines: ${lines.slice(0, 4).map((line) => line.slice(0, 500)).join(" | ")}`);
}

let worker: ShowcaseWorker | null = null;
const limit = setTimeout(() => { console.log("READING product: PART NOT WHOLE, cut off after 1100 s"); process.exit(1); }, 1_100_000);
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
