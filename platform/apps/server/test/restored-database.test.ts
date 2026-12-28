/** What a local platform tells after its own database was put back from a backup that is older than some of its instances and versions. */
import assert from "node:assert/strict";
import { cp, mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { decodePublicInstanceSearch, definitionVersionStartPath, instanceSearchPath } from "@bpmn-lean/platform-contracts";
import type { PublicInstanceSearch } from "@bpmn-lean/platform-contracts";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPlatformServer } from "@bpmn-lean/platform-server";

const root = new URL("../../../../", import.meta.url);
const source = await readFile(new URL("scenarios/user-task-preserved-notation/process.bpmn", root), "utf8");
const processId = "Process_SequentialUserTask";
const profile = "restored-database-profile";

test("instances and versions that are newer than the backup are found, and named until their file is deployed again", async () => {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-restored-database-"));
  const clock = { now: Date.now() };
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic", now: () => clock.now });
  const [live, backup] = [join(directory, "live"), join(directory, "backup")];
  try {
    await withPlatform(memory, live, clock, async ({ deploy, start }) => {
      await deploy(source);
      await start(1, "before");
    });
    await cp(live, backup, { recursive: true });
    const changed = `${source}\n<!-- another version -->\n`;
    await withPlatform(memory, live, clock, async ({ deploy, start, searched }) => {
      await start(1, "since");
      await deploy(changed);
      await start(2, "since");
      assert.deepEqual((await searched()).versions, []);
    });
    clock.now += 700_000;
    await withPlatform(memory, backup, clock, async ({ deploy, searched }) => {
      const { versions, ...rest } = await searched();
      assert.deepEqual(versions.map(({ version, state, instances }) => [version, state, instances]), [[1, "present", 1], [2, "missing", 1]]);
      assert.deepEqual([rest.undecided, rest.startedByEngine, rest.foreign], [0, 0, 0]);
      await deploy(changed);
      assert.deepEqual((await searched()).versions.map(({ state }) => state), ["present", "present"]);
    });
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

/** A local server over the engine `memory`, whose `clock` it shares, and the stores in `dataDirectory`, for as long as `use` runs. */
async function withPlatform(memory: ReturnType<typeof createMemoryEngineHostRuntime>, dataDirectory: string, clock: Readonly<{ now: number }>, use: (platform: Readonly<{
  deploy: (bpmn: string) => Promise<void>;
  start: (version: number, startId: string) => Promise<void>;
  /** The answer once the search at the start came through. */
  searched: () => Promise<PublicInstanceSearch>;
}>) => Promise<void>): Promise<void> {
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const failures: unknown[] = [];
  const runtime = await createPlatformServer({
    host: "127.0.0.1", port, publicOrigin: origin, dataDirectory, maxSourceBytes: 1024 * 1024, parserDeadlineMs: 1_000,
    temporalAddress: "127.0.0.1:7233", temporalTls: null, temporalNamespace: "default", temporalTaskQueue: "bpmn-semantic", temporalConnectTimeoutMs: 5_000,
    engineDeployment: { profiles: { [profile]: [] }, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
    fakeActorId: "demo-user", fakeActorGroups: ["operators"], operationsGroupId: "operators", maxWorkProcesses: 100, maxWorkTasks: 1_000,
  }, { engineHostRuntime: { ...memory, close: async () => undefined }, writeEngineLine: () => undefined, now: () => clock.now,
    reportInternalFailure: ({ error }) => { failures.push(error); }, reportServiceFailure: (_family, error) => { failures.push(error); } });
  const send = async (method: string, path: string, body?: string, contentType = "application/json") => {
    const response = await fetch(`${origin}${path}`, { method, ...(body === undefined ? {} : { headers: { "content-type": contentType }, body }), signal: AbortSignal.timeout(5_000) });
    const answer = await response.json() as unknown;
    assert.ok(response.status < 300, JSON.stringify(answer));
    return answer;
  };
  try {
    await runtime.listen();
    await use({
      deploy: async (bpmn) => { await send("POST", `/api/v1/definitions?sourceId=order.bpmn&semanticProfile=${profile}`, bpmn, "application/bpmn+xml"); },
      start: async (version, startId) => { await send("PUT", definitionVersionStartPath(processId, version, startId), JSON.stringify({ initialVariables: [] })); },
      searched: async () => {
        for (let asked = 0; asked < 200; asked += 1) {
          const told = decodePublicInstanceSearch(await send("GET", instanceSearchPath()));
          if (!told.looking && told.undecided === 0) return told;
          await new Promise((resolve) => { setTimeout(resolve, 10); });
        }
        throw new Error("the search did not come through");
      },
    });
    assert.deepEqual(failures, []);
  } finally {
    await runtime.close();
  }
}

async function allocatePort(): Promise<number> {
  const server = createServer();
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  const address = server.address();
  if (address === null || typeof address === "string") throw new TypeError("no port was allocated");
  await new Promise<void>((resolve) => { server.close(() => { resolve(); }); });
  return address.port;
}
