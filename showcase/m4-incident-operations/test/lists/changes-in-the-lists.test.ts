/**
 * How soon a person sees what an instance did, with 500 open ones over a real Temporal and a real PostgreSQL in shared mode: from the start of an
 * instance, also while the lists fill for the first time, and from a step that the platform learns of from Temporal's list alone.
 *
 * It prints every time that it measures. A slow machine only makes it warn: it fails where a step is never seen, or where a list says that
 * it is newer than a step that it lacks. It takes about two minutes, and each wait ends by itself.
 */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import { createEngineHostRuntime, engineProcessWorkflowId, engineRunningInstances, EngineListRefusedError } from "@bpmn-lean/engine-api";
import type { EngineHost } from "@bpmn-lean/engine-api";
import {
  FailureDiagnosis, PublicApiErrorCode, decodeDefinitionDeployResult, decodeProcessInstanceStartResult, decodePublicIncidentSnapshot, decodeWorkTaskSnapshot, definitionVersionStartPath, incidentsPath,
  undecidedStartRetrySeconds, workTasksPath,
} from "@bpmn-lean/platform-contracts";
import { EffectResultKind } from "@bpmn-lean/temporal-host/worker";

import type { EffectRegistration } from "../../src/host-worker.ts";
import { migrate, startTemporal, withDatabase, withPlatform } from "../restore/restore-support.ts";
import type { Platform, Temporal } from "../restore/restore-support.ts";
import { lostFirstStep, workersWentOn } from "./lost-first-step.ts";
import type { LostFirstStep } from "./lost-first-step.ts";
import { againField, allOf, spreadOf, taskElement, WatchedSteps } from "./watched-steps.ts";
import type { SeenSteps } from "./watched-steps.ts";

const base = process.env.BPMN_TEST_POSTGRES_URL;
if (base === undefined) throw new TypeError("BPMN_TEST_POSTGRES_URL is required");
const databaseName = `bpmn_lists_${String(process.pid)}`;
const databaseUrl = new URL(base);
databaseUrl.pathname = `/${databaseName}`;
const database = databaseUrl.toString();
const taskQueue = "bpmn-semantic";

/** With the later ones as many as the list of tasks shows (`currentListSizes.shownEntries`), so that none is left out. */
const [firstInstances, laterInstances] = [495, 5];
const startsAtOnce = 20;
/** How often a start without a known outcome is asked for again, as the web page does (`undecidedStartRepeats`). */
const startRepeats = 3;
/**
 * So many starts Temporal may make late in one run by losing their first step (TD-011): three of 20 simultaneous ones are the most that
 * were seen, on 2027-01-01. Each must show that cause, while the Workers went on with others; a step that we lose now and then would pass this count.
 */
const lateStartsAtMost = 3;
/** The starts that were late for that, and when each question was asked that a Worker answered at once, by the clock that Temporal's Events go by. */
const lateStarts: (LostFirstStep & Readonly<{ startId: string }>)[] = [];
const askedMs: number[] = [];
const [workerAskedEveryMs, workerAnswersWithinMs] = [1_000, 5_000];
/** The instance that is asked for: any that has begun. */
let begunInstance: string | null = null;
/** From here on a time is worth a look, though it breaks nothing: about twice what is expected in the median, and three times in 95 %. */
const slowFrom = { shownMedianMs: 10_000, shownP95Ms: 20_000, listedP95Ms: 3_000, firstFillingMs: 90_000 };
/** By how much a list may claim to be newer than a step that it lacks. Temporal writes its list after the step: 871 ms at most when measured on 2026-12-31. */
const hiddenAtMostMs = 10_000;
const seenWithinMs = 45_000;

/** What a frontend of Temporal takes for one Namespace in a second and at once, where nobody sets it. */
const listQuestionsPerSecond = 10;

const model = `<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
  xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:changes-in-the-lists">
  <process id="Looked" isExecutable="true"><startEvent id="Start"/>
    <userTask id="${taskElement}" name="Look again" camunda:candidateGroups="reviewers"><extensionElements><camunda:formData><camunda:formField id="${againField}" type="boolean"/></camunda:formData></extensionElements></userTask>
    <exclusiveGateway id="Which" default="Out"/><serviceTask id="Send" name="Send it" camunda:type="external" camunda:topic="mail"/><endEvent id="End"/>
    <sequenceFlow id="In" sourceRef="Start" targetRef="${taskElement}"/><sequenceFlow id="Done" sourceRef="${taskElement}" targetRef="Which"/>
    <sequenceFlow id="Again" sourceRef="Which" targetRef="${taskElement}"><conditionExpression xsi:type="tFormalExpression">\${${againField}}</conditionExpression></sequenceFlow>
    <sequenceFlow id="Out" sourceRef="Which" targetRef="Send"/><sequenceFlow id="Sent" sourceRef="Send" targetRef="End"/></process></definitions>`;
const mail: EffectRegistration = {
  protocol: "urn:bpmn-lean:effect-protocol:camunda-external-task-v1", operation: "mail", handler: async () => ({ kind: EffectResultKind.TechnicalFailure }),
};

const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-lists-"));
let temporal: Temporal | null = null;

before(async () => {
  await withDatabase(base, async (sql) => await sql(`CREATE DATABASE ${databaseName}`));
  await migrate(database);
  // The development server takes 100 questions a second to its list; a server as it is installed takes these 10.
  temporal = await startTemporal(join(directory, "temporal.db"), ["--dynamic-config-value", `frontend.namespaceRPS.visibility=${String(listQuestionsPerSecond)}`]);
  await temporal.serve([mail]);
});

after(async () => {
  try {
    await temporal?.stop();
  } finally {
    await withDatabase(base, async (sql) => await sql(`DROP DATABASE IF EXISTS ${databaseName} WITH (FORCE)`));
    await rm(directory, { recursive: true, force: true });
  }
});

test("among 500 open instances a new one, a step and an incident show in the lists and on the page, and no list hides how old it is", async () => {
  const runtime = createEngineHostRuntime({
    address: temporal!.address, tls: null, namespace: temporal!.namespace, taskQueue, connectTimeoutMs: 5_000, reportFailure: (error) => { console.error(error); },
    served: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
  });
  try {
    await requireListLimit(runtime.host);
    await withPlatform(database, temporal!, async (platform) => {
      const deployed = await platform.ask("POST", "/api/v1/definitions?sourceId=looked.bpmn&semanticProfile=cibseven-2.2.0", { type: "application/bpmn+xml", content: model });
      assert.equal(deployed.status, 201, JSON.stringify(deployed.body));
      const result = decodeDefinitionDeployResult(deployed.body);
      if (result.status !== "deployed") throw new Error(JSON.stringify(result));

      const steps = new WatchedSteps(platform, runtime.host, taskQueue, result.definition);
      const filled = await startAndFind(platform, runtime.host, "first", firstInstances, 0);
      for (const id of filled.ids) steps.add(id);
      told("first filling", { instances: firstInstances, startedInMs: filled.startedInMs, firstInTheListAfterMs: filled.firstListedInMs, allInTheListAfterMs: filled.allListedInMs, eachInTheListAfterMs: spreadOf(filled.listedAfterMs) });
      warnFrom("the first filling of the lists", filled.allListedInMs, slowFrom.firstFillingMs);

      const [quiet, later] = await allOf([steps.take(20, 1_000, seenWithinMs), startAndFind(platform, runtime.host, "later", laterInstances, 2_000)]);
      told("new instances at rest", { eachInTheListAfterMs: spreadOf(later.listedAfterMs) });
      check("steps at rest, 1 a second", quiet);
      check("20 steps a second", await steps.take(600, 50, seenWithinMs));
      told("the lists", steps.lists);
      assert.ok(steps.lists.asked > 0 && steps.lists.refused === 0, "both lists always answered");
      assert.ok(steps.lists.longestHiddenMs <= hiddenAtMostMs, `a list claimed to be ${String(steps.lists.longestHiddenMs)} ms newer than a step that it lacked`);

      const failing = filled.ids.slice(0, 5);
      const from = performance.now();
      for (const id of failing) await steps.complete(id, false);
      await platform.until(incidentsPath(), "the incidents of the steps that failed", (body) => {
        const told_ = new Set(decodePublicIncidentSnapshot(body).incidents.map(({ hostingInstance }) => hostingInstance.processInstanceId));
        return failing.every((id) => told_.has(id));
      });
      const written = platform.output();
      // Such a line tells nothing private, and one of them may be why the lists came late.
      for (const line of written.split("\n")) if (/"event":"(recoverySummary|(recovery|service|internal)Failure)"/u.test(line)) console.log(line);
      assert.ok(!written.includes(FailureDiagnosis.InstanceListRefused), "Temporal had room for each look of the recovery Worker");
      if (written.includes(FailureDiagnosis.InstanceListSlow)) warn("a look at Temporal's list was too slow for the permitted age");
      told("incidents", { all: failing.length, afterMs: Math.round(performance.now() - from) });
    });
  } finally {
    await runtime.close();
  }
});

/**
 * Asks Temporal's list more often at once than the limit lets through. Without a refusal the limit is not in force, as where the development
 * server kept its own of 100, and all that is measured here would say nothing of a server as it is installed.
 */
async function requireListLimit(host: EngineHost): Promise<void> {
  const answers = await Promise.allSettled(Array.from({ length: 4 * listQuestionsPerSecond }, async () => await engineRunningInstances(host, null, Date.now() + 10_000)));
  const failures = answers.flatMap((answer) => answer.status === "rejected" ? [answer.reason as unknown] : []);
  const refused = failures.filter((reason) => reason instanceof EngineListRefusedError).length;
  if (refused < failures.length) throw new AggregateError(failures, "a question to Temporal's list failed other than for its limit");
  told("questions to Temporal's list at once", { asked: answers.length, refused });
  assert.ok(refused > 0, `the limit of ${String(listQuestionsPerSecond)} questions a second to Temporal's list is not in force`);
  // The allowance is full again after a second.
  await delay(2_000);
}

/** Starts `count` instances, one after the other in each of up to `startsAtOnce` lanes with `pauseMs` between two, and waits until the list has the task of each. */
async function startAndFind(platform: Platform, host: EngineHost, name: string, count: number, pauseMs: number) {
  const begunMs = performance.now();
  const startedMs = new Map<string, number>();
  const listedAfterMs = new Map<string, number>();
  let next = 0;
  let startedInMs = null as number | null;
  const lanes = allOf(Array.from({ length: pauseMs === 0 ? startsAtOnce : 1 }, async () => {
    while (next < count) {
      try {
        const id = await startOne(platform, `${name}-${String(next++)}`);
        startedMs.set(id, performance.now());
        begunInstance ??= id;
      } catch (error: unknown) {
        next = count;
        throw error;
      }
      await delay(pauseMs);
    }
  })).then(() => { startedInMs = Math.round(performance.now() - begunMs); });
  const look = async () => {
    const { status, body } = await platform.ask("GET", workTasksPath());
    if (status !== 200) return;
    const nowMs = performance.now();
    // An instance can be in the list before its start is answered.
    for (const { hostingInstance: { processInstanceId: id } } of decodeWorkTaskSnapshot(body).tasks) if (!listedAfterMs.has(id)) listedAfterMs.set(id, nowMs);
  };
  const isFound = () => startedInMs !== null && [...startedMs.keys()].every((id) => listedAfterMs.has(id));
  const failed = lanes.then(() => null, (error: unknown) => ({ error }));
  let isStarting = true;
  const asking = failed.then(() => { isStarting = false; });
  const askWorkers = async () => {
    for (; isStarting; await Promise.race([asking, delay(workerAskedEveryMs)])) {
      if (begunInstance !== null) await askWorker(host, begunInstance);
    }
  };
  const workersAsked = askWorkers();
  try {
    for (let endsMs = performance.now() + 120_000; !isFound(); await delay(250)) {
      const settled = await Promise.race([failed, Promise.resolve(undefined)]);
      if (settled !== null && settled !== undefined) throw settled.error;
      if (startedInMs !== null) endsMs = Math.min(endsMs, begunMs + startedInMs + seenWithinMs);
      assert.ok(performance.now() < endsMs, `${String([...startedMs.keys()].filter((id) => !listedAfterMs.has(id)).length)} of ${String(count)} new instances never came into the list`);
      await look();
    }
  } finally {
    next = count;
    await failed;
    await workersAsked;
  }
  for (const late of lateStarts) assert.ok(workersWentOn(late, askedMs), `no Worker answered while ${late.startId} was late, so one may have hung`);
  assert.ok(lateStarts.length <= lateStartsAtMost, `${String(lateStarts.length)} starts were late: ${lateStarts.map(({ startId }) => startId).join(", ")}`);
  return {
    ids: [...startedMs.keys()], startedInMs: startedInMs!, firstListedInMs: Math.round(Math.min(...listedAfterMs.values()) - begunMs), allListedInMs: Math.round(Math.max(...listedAfterMs.values()) - begunMs),
    listedAfterMs: [...startedMs].map(([id, ms]) => Math.max(0, listedAfterMs.get(id)! - ms)),
  };
}

/**
 * Asks the engine for the state of one instance, which shows that no Worker hangs, also where no other start is left: the question is a Query to
 * the instance's Workflow, which only a Worker answers. The platform would answer from its own database.
 */
async function askWorker(host: EngineHost, processInstanceId: string): Promise<void> {
  const [beganMs, begunMs] = [Date.now(), performance.now()];
  const isAnswered = await host.processes.observation(engineProcessWorkflowId(taskQueue, processInstanceId)).then(() => true, () => false);
  if (isAnswered && performance.now() - begunMs < workerAnswersWithinMs) askedMs.push(beganMs);
}

/**
 * Starts one instance and tells its ID. A start whose outcome the server does not know yet is asked for again under the same ID, as every
 * caller is told to. Only Temporal may have made it late, by a lost first step.
 */
async function startOne(platform: Platform, startId: string): Promise<string> {
  for (let repeats = 0; ; repeats += 1) {
    const { status, body } = await platform.ask("PUT", definitionVersionStartPath("Looked", 1, startId), { type: "application/json", content: '{"initialVariables":[]}' });
    // The ID of the start is of this test alone, so one that was there before the answer is its own, too, which took long.
    if (status === 201 || status === 200) {
      const result = decodeProcessInstanceStartResult(body);
      if (result.status !== "started") throw new Error(JSON.stringify(result));
      const { processInstanceId } = result.instance;
      if (repeats > 0) {
        warn(`the start ${startId} was told only when it was asked for again, ${String(repeats)} times; the Events of its instance are in the log`);
        const [events] = await tellEvents([processInstanceId]);
        const lost = lostFirstStep(events!);
        assert.ok(lost !== null, `the start ${startId} was late, and its Events, which are in the log, do not show a first step that Temporal lost`);
        lateStarts.push({ ...lost, startId });
      }
      return processInstanceId;
    }
    const isUndecided = status === 503 && (body as Readonly<{ error?: Readonly<{ code?: unknown }> }>).error?.code === PublicApiErrorCode.StartUndecided;
    if (!isUndecided || repeats === startRepeats) {
      const open = await withDatabase(database, async (sql) => await sql(
        `SELECT encode(process_instance_id, 'escape') AS id FROM bpmn_platform.confirmed_process_instances WHERE state <> 'confirmed' LIMIT ${String(startsAtOnce)}`));
      await tellEvents(open.map(({ id }) => String(id)));
      assert.fail(`the start ${startId} was answered ${String(status)} after ${String(repeats)} repeats: ${JSON.stringify(body)}`);
    }
    await delay(undecidedStartRetrySeconds * 1_000);
  }
}

/** Prints when each Event of these instances was written and its type, which tells whether Temporal lost a step: `workflowTaskStarted` and 30 s later `workflowTaskTimedOut`. */
async function tellEvents(processInstanceIds: readonly string[]): Promise<readonly (readonly string[])[]> {
  const all: (readonly string[])[] = [];
  for (const id of processInstanceIds) {
    const events = await temporal!.eventsOf(id).catch((error: unknown) => [`unknown: ${String(error)}`]);
    told(`the Events of ${id}`, events);
    all.push(events);
  }
  return all;
}

function check(name: string, { wanted, taken, failed, unseen, ...times }: SeenSteps): void {
  const spreads = Object.fromEntries(Object.entries(times).map(([what, each]) => [what, spreadOf(each)]));
  told(name, { wanted, taken, failed: failed.length, unseen: unseen.length, ...spreads });
  assert.deepEqual(failed, [], "every step was committed");
  assert.ok(taken > 0, "no step was taken, so nothing was measured");
  if (taken < wanted * 0.8) warn(`${name}: only ${String(taken)} of ${String(wanted)} steps could be taken`);
  assert.deepEqual(unseen, [], "every step was seen in Temporal's list, in the list of tasks and on the page");
  const [shown, listed] = [spreadOf(times.shown)!, spreadOf(times.listed)!];
  warnFrom(`${name}: half of the steps in the list`, shown.median, slowFrom.shownMedianMs);
  warnFrom(`${name}: 95 % of the steps in the list`, shown.p95, slowFrom.shownP95Ms);
  warnFrom(`${name}: 95 % of the steps in Temporal's own list`, listed.p95, slowFrom.listedP95Ms);
}

function told(what: string, value: object): void {
  console.log(`${what}: ${JSON.stringify(value)}`);
}

function warnFrom(what: string, ms: number, fromMs: number): void {
  if (ms >= fromMs) warn(`${what} took ${String(ms)} ms, from ${String(fromMs)} ms on it is worth a look`);
}

function warn(text: string): void {
  console.log(`::warning title=lists::${text}`);
}
