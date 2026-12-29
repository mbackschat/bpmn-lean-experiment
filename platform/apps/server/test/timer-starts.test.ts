/** A local server over the engine's timers: what it tells of them, and that its rounds carry on what a server before it left open. */
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  decodeDefinitionDeployResult, decodeTimerStartChangeResponse, decodeTimerStartListResponse, definitionTimerStartPath, timerStartsPath,
} from "@bpmn-lean/platform-contracts";
import type { PublicTimerStart, TimerStartWish } from "@bpmn-lean/platform-contracts";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPlatformServer } from "@bpmn-lean/platform-server";

const profile = JSON.parse(await readFile(new URL("../../../../profiles/cibseven-2.2.0/profile.json", import.meta.url), "utf8")) as
  Readonly<{ id: string; bpmn: Readonly<{ relationships: string[] }> }>;
const processId = "Nightly";
const source = `<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"><process id="${processId}" isExecutable="true">
<startEvent id="S"><timerEventDefinition id="T"><timeCycle>R/PT1H</timeCycle></timerEventDefinition></startEvent>
<sequenceFlow id="F" sourceRef="S" targetRef="E"/><endEvent id="E"/></process></definitions>`;

test("a local server tells and holds a timer, and the next one confirms at the engine what this one could not", async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-server-timers-"));
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" });
  let silent = false;
  const { timers } = memory.host;
  const told = <Answer>(ask: () => Promise<Answer>): Promise<Answer> => silent ? Promise.reject(new Error("no Worker answers")) : ask();
  const engineHostRuntime = { ...memory, host: { ...memory.host, timers: {
    order: (...given: Parameters<typeof timers.order>) => told(() => timers.order(...given)),
    read: (...given: Parameters<typeof timers.read>) => told(() => timers.read(...given)),
    run: () => timers.run(),
  } } };
  const failures: string[] = [];
  const withServer = async (groups: readonly string[], timerStartDefault: TimerStartWish, use: (
    send: (method: string, path: string, body?: string, contentType?: string) => Promise<Readonly<{ status: number; body: unknown }>>,
  ) => Promise<void>): Promise<void> => {
    const port = await allocatePort();
    const origin = `http://127.0.0.1:${port}`;
    const runtime = await createPlatformServer({
      host: "127.0.0.1", port, publicOrigin: origin, dataDirectory, maxSourceBytes: 1024 * 1024, parserDeadlineMs: 1_000,
      temporalAddress: "127.0.0.1:7233", temporalTls: null, temporalNamespace: "default", temporalTaskQueue: "bpmn-semantic", temporalConnectTimeoutMs: 5_000,
      engineDeployment: { profiles: { [profile.id]: profile.bpmn.relationships }, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
      fakeActorId: "olga", fakeActorGroups: groups, operationsGroupId: "operators", maxWorkProcesses: 100, maxWorkTasks: 1_000, timerStartDefault,
    }, { engineHostRuntime, reportServiceFailure: (family) => { failures.push(family); }, writeEngineLine: () => undefined });
    try {
      await runtime.listen();
      await use(async (method, path, body, contentType = "application/json") => {
        const response = await fetch(`${origin}${path}`, {
          method, ...(body === undefined ? {} : { headers: { "content-type": contentType }, body }), signal: AbortSignal.timeout(2_000),
        });
        return { status: response.status, body: await response.json() as unknown };
      });
    } finally {
      await runtime.close();
    }
  };
  const only = async (send: (method: string, path: string) => Promise<Readonly<{ body: unknown }>>): Promise<PublicTimerStart> => {
    const { timerStarts } = decodeTimerStartListResponse((await send("GET", timerStartsPath())).body);
    assert.equal(timerStarts.length, 1);
    return timerStarts[0]!;
  };
  try {
    await withServer(["operators"], "held", async (send) => {
      const deployed = await send("POST", `/api/v1/definitions?sourceId=s&semanticProfile=${profile.id}`, source, "application/bpmn+xml");
      assert.equal(deployed.status, 201, JSON.stringify(deployed.body));
      const answer = decodeDefinitionDeployResult(deployed.body);
      assert.ok(answer.status === "deployed");
      assert.deepEqual([answer.timerStart?.state, answer.timerStart?.setBy.by, answer.timerStart?.pending], ["held", "default", false]);
      assert.equal((await send("PUT", definitionTimerStartPath(processId, 1), JSON.stringify({ state: "active", revision: 1 }))).status, 200);
      silent = true;
      const held = decodeTimerStartChangeResponse((await send("PUT", definitionTimerStartPath(processId, 1), JSON.stringify({ state: "held", revision: 2 }))).body);
      assert.deepEqual([held.timerStart.state, held.timerStart.pending, held.timerStart.setBy.actorId], ["held", true, "olga"]);
      assert.deepEqual(failures, ["timerStart"]);
    });
    silent = false;
    await withServer(["operators"], "active", async (send) => {
      const deadline = Date.now() + 2_000;
      while ((await only(send)).pending && Date.now() < deadline) await new Promise((resolve) => { setTimeout(resolve, 20); });
      const { state, pending, revision } = await only(send);
      assert.deepEqual([state, pending, revision], ["held", false, 3]);
    });
    await withServer(["reviewers"], "active", async (send) => { assert.equal((await send("GET", timerStartsPath())).status, 403); });
  } finally {
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

async function allocatePort(): Promise<number> {
  const server = createServer();
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  const address = server.address();
  assert.ok(address !== null && typeof address !== "string");
  await new Promise<void>((resolve, reject) => { server.close((error) => { if (error === undefined) resolve(); else reject(error); }); });
  return address.port;
}
