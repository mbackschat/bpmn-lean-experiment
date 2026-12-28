/** What a local platform tells after its own database was put back from a backup that is older than some of its instances and versions. */
import assert from "node:assert/strict";
import { cp, mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import { decodePublicInstanceSearch, definitionVersionStartPath, instanceSearchPath, messageStartPublicationPath } from "@bpmn-lean/platform-contracts";
import type { PublicInstanceSearch } from "@bpmn-lean/platform-contracts";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPlatformServer } from "@bpmn-lean/platform-server";

const root = new URL("../../../../", import.meta.url);
const source = await readFile(new URL("scenarios/user-task-preserved-notation/process.bpmn", root), "utf8");
const messageSource = await readFile(new URL("scenarios/message-start-event/process.bpmn", root), "utf8");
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
      await start(1, "before", "one");
    });
    await cp(live, backup, { recursive: true });
    const changed = `${source}\n<!-- another version -->\n`;
    await withPlatform(memory, live, clock, async ({ deploy, start, searched }) => {
      await start(1, "since", "one");
      await deploy(changed);
      await start(2, "since", "one");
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

type Started = Readonly<{ status: number; body: { status?: string; contentCompared?: boolean; error?: { message: string } } }>;
type Deployed = Readonly<{ processId: string; version: number; startCapabilities: { messageStarts: readonly unknown[] } }>;

/** A platform whose database lost what `lost` did, after which `repeated` runs, and what its search tells a day later. */
async function afterTheLoss(before: (platform: Platform) => Promise<void>, lost: (platform: Platform) => Promise<void>,
  repeated: (platform: Platform) => Promise<void>): Promise<Readonly<{ told: number; chains: number }>> {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-repeated-start-"));
  const clock = { now: Date.now() };
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic", now: () => clock.now });
  const [live, backup] = [join(directory, "live"), join(directory, "backup")];
  try {
    await withPlatform(memory, live, clock, before);
    await cp(live, backup, { recursive: true });
    await withPlatform(memory, live, clock, lost);
    clock.now += 700_000;
    await withPlatform(memory, backup, clock, repeated);
    clock.now += 100_000_000;
    let told = 0;
    await withPlatform(memory, backup, clock, async ({ searched }) => {
      for (let asked = 0; told === 0 && asked < 20; asked += 1) {
        told = (await searched()).versions.reduce((sum, { instances }) => sum + instances, 0);
        if (told === 0) await new Promise((resolve) => { setTimeout(resolve, 10); });
      }
    });
    return { told, chains: (await memory.host.processes.instancesSince("bpmn-semantic", null, null)).chains.length };
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
}

const started = (status: number) => ({ status, body: "started" });
const refused = (body: string) => ({ status: 409, body });
const anotherStart = "The start identity already belongs to another start. Nothing was started now.";
const answer = ({ status, body }: Started) => ({ status, body: body.error?.message ?? body.status ?? "" });

test("a start repeated after the loss of its row is found again, and answers for the instance it began", async () => {
  assert.deepEqual(await afterTheLoss(async ({ deploy }) => { await deploy(source); }, async ({ start }) => { await start(1, "since", "one"); }, async ({ start }) => {
    assert.deepEqual([answer(await start(1, "since", "one")), answer(await start(1, "since", "one"))], [started(201), started(200)]);
  }), { told: 0, chains: 1 });
});

test("a start with other values meets the lost one as a conflict, which keeps the lost instance found and its right start open", async () => {
  const lost = async ({ start }: Platform) => { await start(1, "since", "one"); };
  assert.deepEqual(await afterTheLoss(async ({ deploy }) => { await deploy(source); }, lost, async ({ start }) => {
    assert.deepEqual([answer(await start(1, "since", "two")), answer(await start(1, "since", "two"))], [refused(anotherStart), refused(anotherStart)]);
  }), { told: 1, chains: 1 });
  assert.deepEqual(await afterTheLoss(async ({ deploy }) => { await deploy(source); }, lost, async ({ start }) => {
    assert.deepEqual(answer(await start(1, "since", "two")), refused(anotherStart));
    const right = await start(1, "since", "one");
    assert.deepEqual([answer(right), right.body.contentCompared], [started(200), true]);
    assert.deepEqual(answer(await start(1, "since", "two")), refused(anotherStart));
  }), { told: 0, chains: 1 });
});

test("a start whose version number holds another file since the loss is told so", async () => {
  assert.deepEqual(await afterTheLoss(async ({ deploy }) => { await deploy(source); }, async ({ deploy, start }) => {
    await deploy(`${source}\n<!-- second -->\n`);
    await start(2, "since", "one");
  }, async ({ deploy, start }) => {
    await deploy(`${source}\n<!-- another second -->\n`);
    const { status, body } = await start(2, "since", "one");
    assert.equal(status, 409);
    assert.match(body.error?.message ?? "", /made when version 2 of the definition had another file/u);
  }), { told: 1, chains: 1 });
});

test("a Message start repeated after the loss of its publication is found again, whatever was published under its identity meanwhile", async () => {
  let first: Deployed; let second: Deployed;
  const before = async ({ deploy }: Platform) => { first = await deploy(messageSource); second = await deploy(`${messageSource}\n<!-- second -->\n`); };
  const lost = async ({ publish }: Platform) => { await publish("since", first); };
  assert.deepEqual(await afterTheLoss(before, lost, async ({ publish }) => {
    assert.deepEqual([(await publish("since", first)).status, (await publish("since", first)).status], [201, 200]);
  }), { told: 0, chains: 1 });
  assert.deepEqual(await afterTheLoss(before, lost, async ({ publish }) => {
    assert.deepEqual([(await publish("since", second)).status, (await publish("since", second)).status], [409, 409]);
  }), { told: 1, chains: 1 });
  assert.deepEqual(await afterTheLoss(before, lost, async ({ publish }) => {
    assert.deepEqual([(await publish("since", second)).status, (await publish("since", first)).status, (await publish("since", second)).status], [409, 200, 409]);
  }), { told: 0, chains: 1 });
});

type Platform = Readonly<{
  deploy: (bpmn: string) => Promise<Deployed>;
  start: (version: number, startId: string, value: string) => Promise<Started>;
  publish: (publicationId: string, definition: Deployed) => Promise<Started>;
  /** The answer once the search at the start came through. */
  searched: () => Promise<PublicInstanceSearch>;
}>;

/** A local server over the engine `memory`, whose `clock` it shares, and the stores in `dataDirectory`, for as long as `use` runs. */
async function withPlatform(memory: ReturnType<typeof createMemoryEngineHostRuntime>, dataDirectory: string, clock: Readonly<{ now: number }>,
  use: (platform: Platform) => Promise<void>): Promise<void> {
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
    return { status: response.status, body: await response.json() as unknown };
  };
  const put = async (path: string, body: unknown) => await send("PUT", path, JSON.stringify(body)) as Started;
  try {
    await runtime.listen();
    await use({
      deploy: async (bpmn) => {
        const { status, body } = await send("POST", `/api/v1/definitions?sourceId=order.bpmn&semanticProfile=${profile}`, bpmn, "application/bpmn+xml");
        assert.ok(status < 300, JSON.stringify(body));
        return (body as { definition: Deployed }).definition;
      },
      start: async (version, startId, value) => await put(definitionVersionStartPath(processId, version, startId),
        { initialVariables: [{ name: "text", value: { kind: "string", value } }] }),
      publish: async (publicationId, { processId, version, startCapabilities }) => await put(messageStartPublicationPath(publicationId),
        { definition: { processId, version }, messageStart: startCapabilities.messageStarts[0] }),
      searched: async () => {
        for (let asked = 0; asked < 200; asked += 1) {
          const told = decodePublicInstanceSearch((await send("GET", instanceSearchPath())).body);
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
