/** What a local server shows of an instance that stopped without a BPMN end while one of its steps was open. */
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  decodeFlowNodeMetricsResult,
  decodeWorkTaskSnapshot,
  definitionVersionStartPath,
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
    <bpmn:startEvent id="Start"/><bpmn:userTask id="Review" name="Review" camunda:candidateGroups="reviewers"/><bpmn:endEvent id="End"/>
    <bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Review"/><bpmn:sequenceFlow id="Out" sourceRef="Review" targetRef="End"/>
  </bpmn:process>
</bpmn:definitions>`;

/** How the engine answers for every instance. Ended ones were terminated in Temporal. */
type Engine = "open" | "endedOutside" | "forgotten" | "endedUnreadable" | "silent";

type Platform = Readonly<{
  engine: (answers: Engine) => void;
  send: (method: string, path: string, body?: string, contentType?: string) => Promise<Readonly<{ status: number; body: unknown }>>;
  start: () => Promise<string>;
  /** The population and the counts of `Review` in the version's statistics, `null` where they are unavailable. */
  metrics: () => Promise<Readonly<{ population: object; review: object }> | null>;
}>;

/** Runs `use` over a local server with one deployed definition whose instances wait at `Review`. */
async function withPlatform(use: (platform: Platform) => Promise<void>): Promise<void> {
  const profile = JSON.parse(await readFile(profilePath, "utf8")) as Readonly<{ id: string; bpmn: Readonly<{ relationships: string[] }> }>;
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-stopped-instance-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" });
  const { processes } = memory.host;
  let retained: Engine = "open";
  const engineHostRuntime = { ...memory, host: { ...memory.host, processes: {
    start: (...given: Parameters<typeof processes.start>) => processes.start(...given),
    command: (...given: Parameters<typeof processes.command>) => processes.command(...given),
    deliver: (...given: Parameters<typeof processes.deliver>) => processes.deliver(...given),
    release: (...given: Parameters<typeof processes.release>) => processes.release(...given),
    observation: (id: string) => processes.observation(id),
    hostView: (id: string) => processes.hostView(id),
    failing: (taskQueue: string) => processes.failing(taskQueue),
    instancesSince: (...given: Parameters<typeof processes.instancesSince>) => processes.instancesSince(...given),
    retentionMs: () => processes.retentionMs(),
    publication: async (...given: Parameters<typeof processes.publication>) => {
      if (retained === "endedUnreadable") throw new EndedUnreadableError(given[0], new Error("its Workflow Task kept failing"));
      if (retained === "silent") throw new Error("no Worker answers");
      return await processes.publication(...given);
    },
    describe: async (id: string) => {
      const described = await processes.describe(id);
      if (described === null || retained === "forgotten") return null;
      return retained === "open" ? described : { ...described, chain: ChainState.EndedOutside };
    },
  } } };
  const runtime = await createPlatformServer({
    host: "127.0.0.1", port, publicOrigin: origin, dataDirectory, maxSourceBytes: 1024 * 1024, parserDeadlineMs: 1_000,
    temporalAddress: "127.0.0.1:7233", temporalTls: null, temporalNamespace: "default", temporalTaskQueue: "bpmn-semantic", temporalConnectTimeoutMs: 5_000,
    engineDeployment: { profiles: { [profile.id]: profile.bpmn.relationships }, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
    fakeActorId: "demo-user", fakeActorGroups: ["reviewers", "operators"], operationsGroupId: "operators", maxWorkProcesses: 100, maxWorkTasks: 1_000,
  }, { engineHostRuntime });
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
        const { elementId: _element, completedDuration: _duration, ...review } = flowNodes.find(({ elementId }) => elementId === "Review")!;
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
    assert.equal(decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks.length, 1);

    engine("endedOutside");
    const ended = { population: { processInstances: 1, stopped: { ...running, endedOutsideEngine: 1 }, withoutSteps: 0, notYetCounted: 0, withGap: 0, released: 0 }, review: review({ stopped: 1 }) };
    assert.deepEqual(await metrics(), ended);
    assert.deepEqual(decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks, []);
    assert.equal((await send("GET", workTaskPath({ processInstanceId, elementId: "Review", activation: 1 }))).status, 404);

    engine("forgotten");
    assert.deepEqual(await metrics(), ended, "the mark was read in time");
  });
});

test("an instance that was ended and can be read no more keeps no statistics from its version, and says where its steps are missing", async () => {
  await withPlatform(async ({ engine, start, metrics }) => {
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

    engine("open");
    assert.deepEqual(await metrics(), { population: { processInstances: 2, stopped: running, withoutSteps: 0, notYetCounted: 0, withGap: 0, released: 0 }, review: review({ frequency: 2, running: 2 }) },
      "a later reading replaces the mark");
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
