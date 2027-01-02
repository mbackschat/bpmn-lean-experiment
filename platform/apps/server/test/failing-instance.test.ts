/**
 * An instance, a start and the engine's own ingress whose step the engine itself fails to carry out, over the local server and the in-process engine
 * made to read as Temporal does then: the chain answers nobody, and the server's description and list carry the mark.
 */
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { decodePublicEnginePopulation, decodePublicFailingInstances, definitionVersionStartPath, enginePopulationPath, failingInstancesPath, historyDeletionPath, historyLossesPath, instanceSearchPath, stoppedInstancesPath } from "@bpmn-lean/platform-contracts";
import { EngineFailingReason, EnginePart, createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPlatformServer } from "@bpmn-lean/platform-server";

import { privateFactPaths } from "@bpmn-lean/platform-contracts/testing";

const root = new URL("../../../../", import.meta.url);
const source = await readFile(new URL("scenarios/user-task-preserved-notation/process.bpmn", root));
const processId = "Process_SequentialUserTask";
const profile = "failing-instance-profile";

test("an instance, a start and the ingress the engine fails to carry on are told, and all go on once it succeeds", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-failing-instance-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" });
  const { processes } = memory.host;
  let failing = false;
  const chains = new Set<string>();
  const answered = <Given extends unknown[], Answer>(ask: (...given: Given) => Promise<Answer>) => async (...given: Given): Promise<Answer> => {
    if (failing) throw new Error("the chain answers nobody while its step fails");
    return await ask(...given);
  };
  const engineHostRuntime = { ...memory, host: { ...memory.host, processes: {
    start: async (...given: Parameters<typeof processes.start>) => {
      chains.add(given[0].workflowId);
      const answer = await processes.start(...given);
      if (failing) throw new Error("the start's answer never came");
      return answer;
    },
    command: answered((...given: Parameters<typeof processes.command>) => processes.command(...given)),
    deliver: answered((...given: Parameters<typeof processes.deliver>) => processes.deliver(...given)),
    release: answered((...given: Parameters<typeof processes.release>) => processes.release(...given)),
    startVerdict: answered((...given: Parameters<typeof processes.startVerdict>) => processes.startVerdict(...given)),
    observation: answered((id: string) => processes.observation(id)),
    taskObservation: answered((...given: Parameters<typeof processes.taskObservation>) => processes.taskObservation(...given)),
    hostView: answered((id: string) => processes.hostView(id)),
    publication: answered((...given: Parameters<typeof processes.publication>) => processes.publication(...given)),
    describe: async (id: string) => {
      const described = await processes.describe(id);
      return described && { ...described, failing: failing ? EngineFailingReason.Failed : null };
    },
    failing: async () => ({ more: false, population: { more: false, parts: failing ? [{ part: EnginePart.Ingress, reason: EngineFailingReason.Failed, sinceMs: 500 }] : [] }, chains: !failing ? [] : await Promise.all([...chains].map(async (workflowId, index) => ({
      workflowId, memo: (await processes.describe(workflowId))?.memo ?? null, reason: EngineFailingReason.Failed, sinceMs: 1_000 + index,
    }))) }),
    instancesSince: (...given: Parameters<typeof processes.instancesSince>) => processes.instancesSince(...given), endedSince: (...given: Parameters<typeof processes.endedSince>) => processes.endedSince(...given),
    retentionMs: async () => 604_800_000,
  } } };
  const runtime = await createPlatformServer({
    host: "127.0.0.1", port, publicOrigin: origin, dataDirectory, maxSourceBytes: 1024 * 1024,
    temporalAddress: "127.0.0.1:7233", temporalTls: null, temporalNamespace: "default", temporalTaskQueue: "bpmn-semantic", temporalConnectTimeoutMs: 5_000,
    engineDeployment: { profiles: { [profile]: [] }, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
    fakeActorId: "demo-user", fakeActorGroups: ["operators"], operationsGroupId: "operators", maxWorkProcesses: 100, maxWorkTasks: 1_000,
  }, { engineHostRuntime, reportInternalFailure: () => undefined, reportServiceFailure: () => undefined });
  const send = async (method: string, path: string, body?: string | Uint8Array<ArrayBuffer>, contentType = "application/json") => {
    const response = await fetch(`${origin}${path}`, {
      method, ...(body === undefined ? {} : { headers: { "content-type": contentType }, body }), signal: AbortSignal.timeout(2_000),
    });
    return { status: response.status, body: await response.json() as unknown };
  };
  const start = (startId: string) => send("PUT", definitionVersionStartPath(processId, 1, startId), JSON.stringify({ initialVariables: [] }));
  const listed = async () => {
    const read = await send("GET", failingInstancesPath());
    assert.equal(read.status, 200, JSON.stringify(read.body));
    return decodePublicFailingInstances(read.body);
  };
  const idOf = (body: unknown) => (body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance.processInstanceId;
  const ingress = { known: true, stands: [], waiting: { instances: { held: 0, limit: 8_192 }, addresses: { held: 0, limit: 65_536 } }, cutSignals: [], failedSignals: [], unansweredMessages: [], unansweredSince: null };
  try {
    await runtime.listen();
    const deployed = await send("POST", `/api/v1/definitions?sourceId=failing.bpmn&semanticProfile=${profile}`, Uint8Array.from(source), "application/bpmn+xml");
    assert.equal(deployed.status, 201, JSON.stringify(deployed.body));
    const first = await start("first");
    assert.equal(first.status, 201, JSON.stringify(first.body));
    assert.deepEqual(await listed(), { instances: [], unnamed: 0, more: false, engine: { parts: [], more: false, ingress } });
    assert.deepEqual(await send("GET", historyLossesPath()), { status: 200, body: { withGap: { count: 0, first: [] }, recovery: null, retentionMs: 604_800_000 } });
    assert.deepEqual(await send("GET", historyDeletionPath()), { status: 200, body: { deletion: null } });
    const engineOf = await send("GET", enginePopulationPath());
    assert.equal(engineOf.status, 200, JSON.stringify(engineOf.body));
    const { look, known } = decodePublicEnginePopulation(engineOf.body);
    assert.deepEqual([look, known?.olderSince], ["same", null]);
    for (const path of [failingInstancesPath(), historyLossesPath(), stoppedInstancesPath(), enginePopulationPath(), instanceSearchPath()]) {
      assert.deepEqual(privateFactPaths((await send("GET", path)).body), [], path);
    }

    failing = true;
    const open = await start("second");
    assert.deepEqual([open.status, (open.body as Readonly<{ error: Readonly<{ code: string }> }>).error.code], [503, "startFailing"]);
    const { instances, unnamed, engine } = await listed();
    assert.deepEqual(engine, { more: false, ingress, parts: [{ part: "ingress", reason: "failed", count: 1, since: "1970-01-01T00:00:00.500Z" }] });
    assert.deepEqual([instances.map(({ start: unconfirmed }) => unconfirmed), unnamed], [[false, true], 0]);
    assert.equal(instances[0]?.instance.processInstanceId, idOf(first.body));

    failing = false;
    const again = await start("second");
    assert.equal(again.status, 200, JSON.stringify(again.body));
    assert.equal(idOf(again.body), instances[1]?.instance.processInstanceId, "the start that was open, and no second instance");
    assert.deepEqual(await listed(), { instances: [], unnamed: 0, more: false, engine: { parts: [], more: false, ingress } });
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
