/** What a local server shows of an instance that stopped without a BPMN end while one of its steps was open. */
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  decodeCanonicalOperatorAuditExport,
  decodeFlowNodeMetricsResult,
  decodeProcessInstanceSearchPage,
  decodePublicStoppedInstances,
  decodePublicUnknownInstances,
  decodeWorkTaskSnapshot,
  definitionVersionStartPath,
  executionPublicationExportPath,
  incidentActionPath,
  instanceReleasePath,
  operatorAuditExportPath,
  processInstancesPath,
  stoppedInstancesPath,
  unknownInstancesPath,
  workTaskClaimPath,
  workTaskCompletionPath,
  workTaskPath,
  workTasksPath,
} from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import { ChainState, createMemoryEngineHostRuntime, EndedUnreadableError } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPlatformServer } from "@bpmn-lean/platform-server";

const profilePath = new URL("../../../../profiles/cibseven-2.2.0/profile.json", import.meta.url);
const processId = "Stopped_Process";
const source = `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:test:stopped">
  <bpmn:process id="${processId}" isExecutable="true">
    <bpmn:startEvent id="Start"/><bpmn:userTask id="Review" name="Review" camunda:candidateGroups="reviewers"><bpmn:extensionElements><camunda:formData><camunda:formField id="approved" type="boolean"/></camunda:formData></bpmn:extensionElements></bpmn:userTask><bpmn:endEvent id="End"/>
    <bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Review"/><bpmn:sequenceFlow id="Out" sourceRef="Review" targetRef="End"/>
  </bpmn:process>
</bpmn:definitions>`;

/** How the engine answers for every instance. Ended ones were terminated in Temporal. */
type Engine = "open" | "endedOutside" | "forgotten" | "endedUnreadable" | "silent" | "takesNoCommand";

type Platform = Readonly<{
  clock: { now: number };
  /** How many commands were sent to the engine. */
  sent: { commands: number };
  engine: (answers: Engine) => void;
  send: (method: string, path: string, body?: string, contentType?: string) => Promise<Readonly<{ status: number; body: unknown }>>;
  start: () => Promise<string>;
  /** The population and the counts of `Review` in the version's statistics, `null` where they are unavailable. */
  metrics: () => Promise<Readonly<{ population: object; review: object | null }> | null>;
}>;

/** Runs `use` over a local server with one deployed definition whose instances wait at `Review`. */
async function withPlatform(use: (platform: Platform) => Promise<void>): Promise<void> {
  const profile = JSON.parse(await readFile(profilePath, "utf8")) as Readonly<{ id: string; bpmn: Readonly<{ relationships: string[] }> }>;
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-stopped-instance-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const clock = { now: Date.now() };
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic", now: () => clock.now });
  const { processes } = memory.host;
  let retained: Engine = "open";
  const sent = { commands: 0 };
  const engineHostRuntime = { ...memory, host: { ...memory.host, processes: {
    start: (...given: Parameters<typeof processes.start>) => processes.start(...given),
    command: async (...given: Parameters<typeof processes.command>) => {
      sent.commands += 1;
      if (retained === "takesNoCommand") throw new Error("the connection is lost");
      return await processes.command(...given);
    },
    deliver: (...given: Parameters<typeof processes.deliver>) => processes.deliver(...given),
    release: (...given: Parameters<typeof processes.release>) => processes.release(...given),
    observation: (id: string) => processes.observation(id),
    taskObservation: (...given: Parameters<typeof processes.taskObservation>) => processes.taskObservation(...given),
    hostView: (id: string) => processes.hostView(id),
    failing: (taskQueue: string) => processes.failing(taskQueue),
    instancesSince: (...given: Parameters<typeof processes.instancesSince>) => processes.instancesSince(...given), endedSince: (...given: Parameters<typeof processes.endedSince>) => processes.endedSince(...given),
    startVerdict: (workflowId: string) => processes.startVerdict(workflowId),
    retentionMs: () => processes.retentionMs(),
    publication: async (...given: Parameters<typeof processes.publication>) => {
      if (retained === "endedUnreadable") throw new EndedUnreadableError(given[0], new Error("its Workflow Task kept failing"));
      if (retained === "silent") throw new Error("no Worker answers");
      return await processes.publication(...given);
    },
    describe: async (id: string) => {
      const described = await processes.describe(id);
      if (described === null || retained === "forgotten") return null;
      return retained === "open" || retained === "takesNoCommand" ? described : { ...described, chain: ChainState.EndedOutside };
    },
  } } };
  const runtime = await createPlatformServer({
    host: "127.0.0.1", port, publicOrigin: origin, dataDirectory, maxSourceBytes: 1024 * 1024,
    temporalAddress: "127.0.0.1:7233", temporalTls: null, temporalNamespace: "default", temporalTaskQueue: "bpmn-semantic", temporalConnectTimeoutMs: 5_000,
    engineDeployment: { profiles: { [profile.id]: profile.bpmn.relationships }, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
    fakeActorId: "demo-user", fakeActorGroups: ["reviewers", "operators"], operationsGroupId: "operators", maxWorkProcesses: 100, maxWorkTasks: 1_000,
  }, { engineHostRuntime, now: () => clock.now, writeEngineLine: () => undefined });
  const send: Platform["send"] = async (method, path, body, contentType = "application/json") => {
    const response = await fetch(`${origin}${path}`, {
      method,
      ...(body === undefined ? {} : { headers: { "content-type": contentType }, body }),
      signal: AbortSignal.timeout(2_000),
    });
    return { status: response.status, body: await response.json() as unknown };
  };
  try {
    await runtime.listen();
    const deployed = await send("POST", `/api/v1/definitions?sourceId=stopped.bpmn&semanticProfile=${profile.id}`, source, "application/bpmn+xml");
    assert.equal(deployed.status, 201, JSON.stringify(deployed.body));
    const { definition } = deployed.body as Readonly<{ definition: DeployedDefinitionVersion }>;
    await use({
      clock,
      sent,
      engine: (answers) => { retained = answers; },
      send,
      start: async () => {
        const started = await send("PUT", definitionVersionStartPath(processId, 1, crypto.randomUUID()), JSON.stringify({ initialVariables: [] }));
        assert.equal(started.status, 201, JSON.stringify(started.body));
        return (started.body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance.processInstanceId;
      },
      metrics: async () => {
        const read = await send("GET", `/api/v1/definitions/${processId}/versions/1/flow-node-metrics`);
        if (read.status === 503) return null;
        const result = decodeFlowNodeMetricsResult(read.body, definition);
        if (result.kind !== "available") return assert.fail(JSON.stringify(read));
        const { population: { label: _label, ...population }, flowNodes } = result.snapshot;
        const found = flowNodes.find(({ elementId }) => elementId === "Review");
        if (found === undefined) return { population, review: null };
        const { elementId: _element, completedDuration: _duration, ...review } = found;
        return { population, review };
      },
    });
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
}

const running = { stoppedByEngine: 0, endedOutsideEngine: 0, stoppedUnknown: 0 };
const review = (counts: object) => ({ frequency: 1, running: 0, completed: 0, cancelled: 0, stopped: 0, ...counts });

test("an instance ended outside the engine keeps its last state with a mark, and its open step counts as stopped", async () => {
  await withPlatform(async ({ engine, send, start, metrics }) => {
    const processInstanceId = await start();
    assert.deepEqual(await metrics(), { population: { processInstances: 1, stopped: running, withoutSteps: 0, notYetCounted: 0, withGap: 0, released: 0 }, review: review({ running: 1 }) });
    const listed = async () => decodePublicStoppedInstances((await send("GET", stoppedInstancesPath())).body);
    assert.deepEqual(await listed(), { count: 0, named: [], nextCursor: null, everyInstance: false });
    assert.equal(decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks.length, 1);

    engine("endedOutside");
    const ended = { population: { processInstances: 1, stopped: { ...running, endedOutsideEngine: 1 }, withoutSteps: 0, notYetCounted: 0, withGap: 0, released: 0 }, review: review({ stopped: 1 }) };
    assert.deepEqual(await metrics(), ended);
    const { count, named } = await listed();
    assert.deepEqual([count, named.map(({ instance, stopped, stopReason }) => [instance.processInstanceId, stopped, stopReason])], [1, [[processInstanceId, "endedOutsideEngine", null]]]);
    assert.deepEqual(decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks, []);
    const gone = await send("GET", workTaskPath({ processInstanceId, elementId: "Review", activation: 1 }));
    assert.equal(gone.status, 404);
    assert.match((gone.body as Readonly<{ error: Readonly<{ message: string }> }>).error.message, /may have gone on, ended or been stopped\. If you expected to find it here, ask an operator/u);

    engine("forgotten");
    assert.deepEqual(await metrics(), ended, "the mark was read in time");
  });
});

test("an instance that was ended and can be read no more keeps no statistics from its version, and says where its steps are missing", async () => {
  await withPlatform(async ({ engine, send, start, metrics }) => {
    await start();
    assert.deepEqual((await metrics())?.review, review({ running: 1 }));
    await start();
    engine("silent");
    assert.equal(await metrics(), null, "it may still run");

    engine("endedUnreadable");
    const ended = { population: { processInstances: 2, stopped: { ...running, endedOutsideEngine: 2 }, withoutSteps: 1, notYetCounted: 0, withGap: 0, released: 0 }, review: review({ stopped: 1 }) };
    assert.deepEqual(await metrics(), ended, "of the second nothing was read");
    for (const later of ["silent", "forgotten"] as const) {
      engine(later);
      assert.deepEqual(await metrics(), ended, later);
    }

    assert.equal(decodePublicStoppedInstances((await send("GET", stoppedInstancesPath())).body).count, 2);
    engine("open");
    assert.deepEqual(await metrics(), { population: { processInstances: 2, stopped: running, withoutSteps: 0, notYetCounted: 0, withGap: 0, released: 0 }, review: review({ frequency: 2, running: 2 }) },
      "a later reading replaces the mark");
    assert.equal(decodePublicStoppedInstances((await send("GET", stoppedInstancesPath())).body).count, 0, "and the instances are no stopped ones");
  });
});

test("instances the engine lost are released after an hour, and with them the tasks, the lists and the statistics go on", async () => {
  await withPlatform(async ({ clock, engine, send, start, metrics }) => {
    const [read, unread] = [await start(), await start()];
    assert.notEqual(await metrics(), null);
    engine("forgotten");
    assert.equal(await metrics(), null, "what became of them is not known");
    for (const id of [read, unread]) assert.equal((await send("GET", executionPublicationExportPath(id))).status, 503, "local mode notices one when somebody reads it");
    const unknown = async () => decodePublicUnknownInstances((await send("GET", unknownInstancesPath())).body);
    const { population, withoutEnd, instances } = await unknown();
    assert.deepEqual([population, withoutEnd, instances.map(({ instance, cause }) => [instance.processInstanceId, cause]).toSorted()], ["same", 2, [[read, "tooEarly"], [unread, "tooEarly"]].toSorted()]);
    const release = async (releaseId: string) => await send("PUT", instanceReleasePath(releaseId), JSON.stringify({ processInstanceIds: [read, unread] }));
    const early = await release(crypto.randomUUID());
    assert.deepEqual([early.status, early.body], [409, { refused: { reason: "unknownInstancesChanged", changed: [read, unread].map((processInstanceId) => ({ processInstanceId, why: "tooRecent" })) } }]);
    clock.now += 3_600_000;
    const releaseId = crypto.randomUUID();
    const recordedAt = new Date(clock.now).toISOString();
    for (const answer of [await release(releaseId), await release(releaseId)]) assert.deepEqual([answer.status, answer.body], [200, { releaseId, recordedAt, released: 2 }]);

    const left = { population: { processInstances: 2, stopped: running, withoutSteps: 0, notYetCounted: 0, withGap: 2, released: 2 }, review: null };
    assert.deepEqual(await metrics(), left);
    assert.deepEqual(decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks, []);
    const page = decodeProcessInstanceSearchPage((await send("GET", processInstancesPath({}))).body);
    assert.deepEqual(page.released.map(({ processInstanceId, releasedAt }) => [processInstanceId, releasedAt]).toSorted(), [[read, recordedAt], [unread, recordedAt]].toSorted());
    const { instance } = instances.find((one) => one.instance.processInstanceId === read)!;
    const audit = await send("GET", operatorAuditExportPath(read));
    assert.deepEqual(decodeCanonicalOperatorAuditExport(new TextEncoder().encode(JSON.stringify(audit.body)), instance).release, { releaseId, actorId: "demo-user", recordedAt, cause: "tooEarly", temporalPutBack: false });
    const cancelled = await send("PUT", incidentActionPath(crypto.randomUUID()), JSON.stringify({ kind: "cancelInstance", processInstanceId: read }));
    assert.equal(cancelled.status, 409, "a released instance takes no new action");
    const told = await unknown();
    assert.deepEqual([told.withoutEnd, told.unknown, told.releases], [0, 0, [{ releaseId, actorId: "demo-user", recordedAt, instances: 2, temporalPutBack: false }]]);

    engine("open");
    assert.deepEqual(await metrics(), left);
    assert.deepEqual(decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks, [], "one that comes back is not opened again");
  });
});

/** Claims the task of the instance and completes it under one action ID, however often it is asked. */
async function completion(send: Platform["send"], processInstanceId: string) {
  const taskId = { processInstanceId, elementId: "Review", activation: 1 };
  assert.equal((await send("GET", workTasksPath())).status, 200);
  assert.equal((await send("PUT", workTaskClaimPath(taskId), JSON.stringify({ actionId: "claim", expectedGeneration: 0 }))).status, 201);
  return async () => await send("PUT", workTaskCompletionPath("complete"), JSON.stringify({ taskId, expectedClaimGeneration: 1, submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }] }));
}

test("an ended instance that Temporal deleted before all its steps were read keeps the statistics from its version until the engine was found for an hour", async () => {
  await withPlatform(async ({ clock, engine, send, start, metrics }) => {
    const processInstanceId = await start();
    assert.notEqual(await metrics(), null);
    const complete = await completion(send, processInstanceId);
    assert.equal((await complete()).status, 200);
    assert.equal((await send("GET", executionPublicationExportPath(processInstanceId))).status, 200);
    engine("forgotten");
    assert.equal(await metrics(), null);
    clock.now += 3_600_000;
    assert.deepEqual(await metrics(), { population: { processInstances: 1, stopped: running, withoutSteps: 0, notYetCounted: 0, withGap: 1, released: 0 }, review: null });
  });
});

test("a completion without an answer is sent no more once its instance is released, also when its user asks again", async () => {
  await withPlatform(async ({ clock, sent, engine, send, start }) => {
    const processInstanceId = await start();
    const complete = await completion(send, processInstanceId);
    engine("takesNoCommand");
    for (const commands of [1, 2]) assert.deepEqual([(await complete()).status, sent.commands], [202, commands], "it is sent again as long as nobody released the instance");
    engine("forgotten");
    assert.equal((await send("GET", executionPublicationExportPath(processInstanceId))).status, 503);
    clock.now += 3_600_000;
    assert.equal((await send("PUT", instanceReleasePath(crypto.randomUUID()), JSON.stringify({ processInstanceIds: [processInstanceId] }))).status, 200);
    engine("open");
    assert.deepEqual([(await complete()).status, sent.commands], [202, 2]);
  });
});

async function allocatePort(): Promise<number> {
  const server = createServer();
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  const address = server.address();
  if (address === null || typeof address === "string") throw new TypeError("no port was allocated");
  await new Promise<void>((resolve) => { server.close(() => { resolve(); }); });
  return address.port;
}
