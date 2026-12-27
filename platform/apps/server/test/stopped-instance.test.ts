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
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPlatformServer } from "@bpmn-lean/platform-server";

const profilePath = new URL("../../../../profiles/cibseven-2.2.0/profile.json", import.meta.url);
const processId = "Stopped_Process";
const source = `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:test:stopped">
  <bpmn:process id="${processId}" isExecutable="true">
    <bpmn:startEvent id="Start"/><bpmn:userTask id="Review" name="Review" camunda:candidateGroups="reviewers"/><bpmn:endEvent id="End"/>
    <bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Review"/><bpmn:sequenceFlow id="Out" sourceRef="Review" targetRef="End"/>
  </bpmn:process>
</bpmn:definitions>`;

test("an instance ended outside the engine keeps its last state with a mark, and its open step counts as stopped", async () => {
  const profile = JSON.parse(await readFile(profilePath, "utf8")) as Readonly<{ id: string; bpmn: Readonly<{ relationships: string[] }> }>;
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-stopped-instance-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" });
  const { processes } = memory.host;
  let retained: "open" | "endedOutside" | "forgotten" = "open";
  const engineHostRuntime = { ...memory, host: { ...memory.host, processes: {
    start: (...given: Parameters<typeof processes.start>) => processes.start(...given),
    command: (...given: Parameters<typeof processes.command>) => processes.command(...given),
    deliver: (...given: Parameters<typeof processes.deliver>) => processes.deliver(...given),
    observation: (id: string) => processes.observation(id),
    hostView: (id: string) => processes.hostView(id),
    publication: (...given: Parameters<typeof processes.publication>) => processes.publication(...given),
    describe: async (id: string) => {
      const described = await processes.describe(id);
      if (described === null || retained === "forgotten") return null;
      return retained === "open" ? described : { ...described, chain: "endedOutside" as typeof described.chain };
    },
  } } };
  const runtime = await createPlatformServer({
    host: "127.0.0.1", port, publicOrigin: origin, dataDirectory, maxSourceBytes: 1024 * 1024, parserDeadlineMs: 1_000,
    temporalAddress: "127.0.0.1:7233", temporalNamespace: "default", temporalTaskQueue: "bpmn-semantic", temporalConnectTimeoutMs: 5_000,
    engineDeployment: { profiles: { [profile.id]: profile.bpmn.relationships }, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true }, effectStartToCloseMs: 30_000 },
    fakeActorId: "demo-user", fakeActorGroups: ["reviewers", "operators"], operationsGroupId: "operators", maxWorkProcesses: 100, maxWorkTasks: 1_000,
  }, { engineHostRuntime });
  const send = async (method: string, path: string, body?: string, contentType = "application/json") => {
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
    const started = await send("POST", definitionVersionStartPath(processId, 1), JSON.stringify({ initialVariables: [] }));
    assert.equal(started.status, 201, JSON.stringify(started.body));
    const { processInstanceId } = (started.body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance;

    const metrics = async () => {
      const read = await send("GET", `/api/v1/definitions/${processId}/versions/1/flow-node-metrics`);
      const result = decodeFlowNodeMetricsResult(read.body, definition);
      return result.kind === "available" ? result.snapshot : assert.fail(JSON.stringify(read));
    };
    const review = async () => {
      const { elementId: _element, completedDuration: _duration, ...counts } =
        (await metrics()).flowNodes.find(({ elementId }) => elementId === "Review")!;
      return counts;
    };
    assert.deepEqual(await review(), { frequency: 1, running: 1, completed: 0, cancelled: 0, stopped: 0 });
    assert.equal(decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks.length, 1);

    retained = "endedOutside";
    assert.deepEqual(await review(), { frequency: 1, running: 0, completed: 0, cancelled: 0, stopped: 1 });
    assert.deepEqual((await metrics()).population, {
      processInstances: 1,
      label: "allRetainedEvidence",
      stopped: { stoppedByEngine: 0, endedOutsideEngine: 1, stoppedUnknown: 0 },
    });
    assert.deepEqual(decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks, []);
    assert.equal((await send("GET", workTaskPath({ processInstanceId, elementId: "Review", activation: 1 }))).status, 404);

    retained = "forgotten";
    assert.deepEqual(await review(), { frequency: 1, running: 0, completed: 0, cancelled: 0, stopped: 1 }, "the mark was read in time");
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

async function allocatePort(): Promise<number> {
  const server = createServer();
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  const address = server.address();
  if (address === null || typeof address === "string") throw new TypeError("no port was allocated");
  await new Promise<void>((resolve) => { server.close(() => { resolve(); }); });
  return address.port;
}
