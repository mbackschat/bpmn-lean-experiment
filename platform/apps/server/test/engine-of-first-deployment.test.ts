/** Which engine a platform that was first pointed to a wrong address belongs to, over the local server and its real deployment. */
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { decodePublicEnginePopulation, enginePopulationPath } from "@bpmn-lean/platform-contracts";
import type { PublicEnginePopulation } from "@bpmn-lean/platform-contracts";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPlatformServer } from "@bpmn-lean/platform-server";

const root = new URL("../../../../", import.meta.url);
const source = await readFile(new URL("scenarios/user-task-preserved-notation/process.bpmn", root));
const profile = "first-deployment-profile";
type Memory = ReturnType<typeof createMemoryEngineHostRuntime>;
type Sighting = Awaited<ReturnType<Memory["host"]["population"]["sighting"]>>;
const running = (firstRunId: string) => ({ kind: "running", firstRunId, runStartedMs: 1, historyLength: 1 }) as Sighting;

/** A local server started where Temporal shows `at.shown`, and what its page and a deployment say. */
async function withPlatform(shown: Sighting | Error, use: (platform: Readonly<{
  at: { shown: Sighting | Error };
  page: () => Promise<PublicEnginePopulation>;
  deploy: () => Promise<number>;
  /** The lines of the log, each as its event and the Runs it names. */
  told: () => readonly (readonly (string | undefined)[])[];
}>) => Promise<void>): Promise<void> {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-first-deployment-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" });
  const at = { shown };
  const lines: string[] = [];
  const engineHostRuntime = { ...memory, host: { ...memory.host, population: { ...memory.host.population, sighting: async () => {
    if (at.shown instanceof Error) throw at.shown;
    return at.shown;
  } } } };
  const runtime = await createPlatformServer({
    host: "127.0.0.1", port, publicOrigin: origin, dataDirectory, maxSourceBytes: 1024 * 1024, parserDeadlineMs: 1_000,
    temporalAddress: "127.0.0.1:7233", temporalTls: null, temporalNamespace: "default", temporalTaskQueue: "bpmn-semantic", temporalConnectTimeoutMs: 5_000,
    engineDeployment: { profiles: { [profile]: [] }, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
    fakeActorId: "demo-user", fakeActorGroups: ["operators"], operationsGroupId: "operators", maxWorkProcesses: 100, maxWorkTasks: 1_000,
  }, { engineHostRuntime, reportInternalFailure: () => undefined, reportServiceFailure: () => undefined, writeEngineLine: (line) => { lines.push(line); } });
  const ask = (path: string, init: RequestInit = {}) => fetch(`${origin}${path}`, { ...init, signal: AbortSignal.timeout(5_000) });
  try {
    await runtime.listen();
    await use({
      at, told: () => lines.map((line) => {
        const { event, firstRunId, knownFirstRunId, metFirstRunId } = JSON.parse(line) as Record<string, string | undefined>;
        return [event, ...[firstRunId, knownFirstRunId, metFirstRunId].filter((run) => run !== undefined)];
      }),
      page: async () => decodePublicEnginePopulation(await (await ask(enginePopulationPath())).json()),
      deploy: async () => (await ask(`/api/v1/definitions?sourceId=first.bpmn&semanticProfile=${profile}`,
        { method: "POST", headers: { "content-type": "application/bpmn+xml" }, body: Uint8Array.from(source) })).status,
    });
  } finally {
    await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
}

test("a corrected address followed by the first deployment ties the platform to the engine that took it", async () => {
  await withPlatform(running("wrong"), async ({ at, page, deploy, told }) => {
    at.shown = running("right");
    assert.equal(await deploy(), 201);
    assert.equal((await page()).look, "same");
    assert.deepEqual(told(), [["engineRecorded", "wrong"], ["engineRecorded", "right"]]);
    at.shown = running("wrong");
    assert.equal(await deploy(), 201);
    assert.deepEqual([(await page()).look, (await page()).look], ["other", "other"], "a later deployment decides nothing");
    assert.deepEqual(told().slice(2), [["engineOther", "right", "wrong"]]);
  });
});

test("a first deployment whose engine does not say which one it is goes on, and forgets the engine met before", async () => {
  await withPlatform(running("wrong"), async ({ at, page, deploy }) => {
    at.shown = new Error("no right to read");
    assert.equal(await deploy(), 201);
    const { look, known } = await page();
    assert.deepEqual([look, known], ["unanswered", null]);
    at.shown = running("right");
    assert.equal((await page()).look, "same");
    at.shown = running("wrong");
    assert.equal((await page()).look, "other");
  });
});

test("before the first deployment an address without an engine is no lost engine", async () => {
  await withPlatform(running("trial"), async ({ at, page, deploy }) => {
    for (const kind of ["absent", "ended"] as const) {
      at.shown = running("trial");
      await page();
      at.shown = { kind } as Sighting;
      const { look, known } = await page();
      assert.deepEqual([look, known], [kind, null]);
    }
    at.shown = running("right");
    assert.equal(await deploy(), 201);
    at.shown = { kind: "absent" } as Sighting;
    const { look, known } = await page();
    assert.deepEqual([look, known?.sameSince], ["absent", null]);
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
