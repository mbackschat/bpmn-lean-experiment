/** What a local server answers while it reads a history that takes longer than one request may last. */
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import { decodeWorkTaskSnapshot, definitionVersionStartPath, workTaskClaimPath, workTaskCompletionPath, workTasksPath } from "@bpmn-lean/platform-contracts";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPlatformServer, defaultAnswerLimitMs } from "@bpmn-lean/platform-server";
import type { PlatformServerCompositionOverrides } from "@bpmn-lean/platform-server";

const profilePath = new URL("../../../../profiles/cibseven-2.2.0/profile.json", import.meta.url);
const processId = "Long_History";
/** Each completed task is one input, and the engine below gives one input a page. */
const tasks = Array.from({ length: 9 }, (_, index) => `Task_${String(index + 1)}`);
const nodes = ["Start", ...tasks, "End"];
const source = `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:test:long">
  <bpmn:process id="${processId}" isExecutable="true">
    <bpmn:startEvent id="Start"/>${tasks.map((id) => `<bpmn:userTask id="${id}" name="${id}" camunda:candidateGroups="reviewers"/>`).join("")}<bpmn:endEvent id="End"/>
    ${nodes.slice(1).map((id, index) => `<bpmn:sequenceFlow id="To_${id}" sourceRef="${nodes[index]!}" targetRef="${id}"/>`).join("")}
  </bpmn:process>
</bpmn:definitions>`;

const answerLimitMs = 1_500;
const pageMs = 160;

type EngineFor = Extract<NonNullable<PlatformServerCompositionOverrides["engineHostRuntime"]>, (...given: never[]) => unknown>;

async function serverConfig(dataDirectory: string, port: number) {
  const profile = JSON.parse(await readFile(profilePath, "utf8")) as Readonly<{ id: string; bpmn: Readonly<{ relationships: string[] }> }>;
  return {
    host: "127.0.0.1", port, publicOrigin: `http://127.0.0.1:${port}`, dataDirectory, maxSourceBytes: 1024 * 1024, parserDeadlineMs: 1_000,
    temporalAddress: "127.0.0.1:7233", temporalTls: null, temporalNamespace: "default", temporalTaskQueue: "bpmn-semantic", temporalConnectTimeoutMs: 5_000,
    engineDeployment: { profiles: { [profile.id]: profile.bpmn.relationships }, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
    fakeActorId: "demo-user", fakeActorGroups: ["reviewers", "operators"], operationsGroupId: "operators", maxWorkProcesses: 100, maxWorkTasks: 1_000,
  };
}

test("a history that is merely long is not available yet, which a page asks for again, and each request goes on where the last one ended", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-long-history-"));
  const port = await allocatePort();
  const waits: unknown[] = [];
  let slow = false;
  const engineHostRuntime: EngineFor = (options) => {
    waits.push(options.earlierPublicationWaitMs);
    const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" });
    const { processes } = memory.host;
    return { ...memory, host: { ...memory.host, processes: {
      start: (...given) => processes.start(...given), command: (...given) => processes.command(...given),
      deliver: (...given) => processes.deliver(...given), release: (...given) => processes.release(...given),
      observation: (id) => processes.observation(id), hostView: (id) => processes.hostView(id),
      describe: (id) => processes.describe(id), failing: (taskQueue) => processes.failing(taskQueue),
      publication: async (id, afterRevision, limit) => {
        if (!slow) return await processes.publication(id, afterRevision, limit);
        await delay(pageMs);
        return await processes.publication(id, afterRevision, 1);
      },
    } } };
  };
  const config = await serverConfig(dataDirectory, port);
  const runtime = await createPlatformServer(config, { engineHostRuntime, answerLimitMs });
  const send = async (method: string, path: string, body?: unknown, contentType = "application/json") => {
    const response = await fetch(`${config.publicOrigin}${path}`, {
      method, signal: AbortSignal.timeout(5_000),
      ...(body === undefined ? {} : { headers: { "content-type": contentType }, body: typeof body === "string" ? body : JSON.stringify(body) }),
    });
    return { status: response.status, body: await response.json() as unknown };
  };
  try {
    await runtime.listen();
    assert.deepEqual(waits, [answerLimitMs / 6]);
    assert.equal(defaultAnswerLimitMs / 6, 5_000, "the engine reads one earlier part back in 3 to 4 s");
    const deployed = await send("POST", `/api/v1/definitions?sourceId=long.bpmn&semanticProfile=cibseven-2.2.0`, source, "application/bpmn+xml");
    assert.equal(deployed.status, 201, JSON.stringify(deployed.body));
    const started = await send("PUT", definitionVersionStartPath(processId, 1, crypto.randomUUID()), { initialVariables: [] });
    const { processInstanceId } = (started.body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance;
    for (const task of tasks) {
      const [open] = decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks;
      assert.equal(open?.task.id.elementId, task);
      assert.equal((await send("PUT", workTaskClaimPath(open.task.id), { actionId: `claim-${task}`, expectedGeneration: 0 })).status, 201);
      const completed = await send("PUT", workTaskCompletionPath(`complete-${task}`), { taskId: open.task.id, expectedClaimGeneration: 1, submittedValues: [] });
      assert.ok(completed.status < 300, JSON.stringify(completed));
    }

    slow = true;
    for (const [path, code] of [
      [`/api/v1/process-instances/${processInstanceId}/execution?afterRevision=0`, "executionPublicationUnavailable"],
      [`/api/v1/definitions/${processId}/versions/1/flow-node-metrics`, "flowNodeMetricsUnavailable"],
    ] as const) {
      const first = await send("GET", path);
      assert.deepEqual([first.status, (first.body as Readonly<{ error?: Readonly<{ code: string }> }>).error?.code], [503, code], JSON.stringify(first));
      let asked = 1;
      for (let status = 503; status !== 200; asked += 1) {
        assert.ok(asked < 5, `${path} is still not there`);
        ({ status } = await send("GET", path));
        assert.ok(status === 200 || status === 503, `${path} answered ${String(status)}`);
      }
    }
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
