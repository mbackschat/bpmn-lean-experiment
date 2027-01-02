/** What a local platform takes up and tells after its own database was put back from a backup that is older than some of its instances and versions. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { cp, mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  decodeProcessInstanceSearchPage, decodePublicInstanceSearch, decodeWorkTaskSnapshot, definitionScheduleOccurrencesPath, definitionSchedulePath, definitionVersionStartPath, instanceSearchPath, messageStartPublicationPath, executionPublicationExportPath,
  processInstancesPath,
} from "@bpmn-lean/platform-contracts";
import type { ProcessInstanceSearchPage, PublicInstanceSearch, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPlatformServer } from "@bpmn-lean/platform-server";

const root = new URL("../../../../", import.meta.url);
const source = await readFile(new URL("scenarios/user-task-preserved-notation/process.bpmn", root), "utf8");
const messageSource = await readFile(new URL("scenarios/message-start-event/process.bpmn", root), "utf8");
const timerSource = (await readFile(new URL("scenarios/open-rows/timer-start-population/bounded-cycle-start.bpmn", root), "utf8"))
  .replace('<userTask id="ReviewCycleBatch"', '<userTask xmlns:camunda="http://camunda.org/schema/1.0/bpmn" camunda:candidateGroups="operators" id="ReviewCycleBatch"');
const processId = "Process_SequentialUserTask";
const profile = "restored-database-profile";

test("instances that are newer than the backup are taken up, those of a newer version once its file is deployed again", async () => {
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
    const told = async ({ searched }: Platform) => {
      const { versions, deployments, takenUp, undecided, foreign } = await searched();
      assert.deepEqual([undecided, deployments, foreign], [0, [], 0]);
      return [versions.map(({ version, state, instances }) => [version, state, instances]), takenUp];
    };
    const marked = async ({ listed }: Platform) => {
      const { instances, takenUp } = await listed();
      return instances.map(({ processInstanceId, definition }) => [definition.version, takenUp.includes(processInstanceId)]).sort();
    };
    await withPlatform(memory, backup, clock, async (platform) => {
      assert.deepEqual(await told(platform), [[[2, "missing", 1]], 1]);
      assert.deepEqual(await marked(platform), [[1, false], [1, true]]);
      assert.equal((await platform.tasks()).unrecordedInstances, true, "the inbox lacks the tasks of the instance whose version is missing");
      await platform.deploy(changed);
      assert.deepEqual(await told(platform), [[[2, "present", 1]], 1]);
    });
    clock.now += 700_000;
    await withPlatform(memory, backup, clock, async (platform) => {
      assert.deepEqual(await told(platform), [[], 2]);
      assert.deepEqual(await marked(platform), [[1, false], [1, true], [2, true]]);
      assert.equal((await platform.tasks()).unrecordedInstances, undefined);
      const { instances } = await platform.listed();
      assert.deepEqual(await Promise.all(instances.map(async ({ processInstanceId }) => await platform.execution(processInstanceId))), [200, 200, 200]);
      assert.deepEqual(answer(await platform.start(2, "since", "one")), started(200));
    });
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

const signalStarted = `<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions_Sync" targetNamespace="urn:bpmn-lean:sync">
  <signal id="Signal_Sync" name="sync-requested" />
  <process id="${processId}" isExecutable="true">
    <startEvent id="ByHand" />
    <startEvent id="OnSignal"><signalEventDefinition id="OnSignal_Definition" signalRef="Signal_Sync" /></startEvent>
    <intermediateThrowEvent id="Request"><signalEventDefinition id="Request_Definition" signalRef="Signal_Sync" /></intermediateThrowEvent>
    <userTask id="Prepare" name="Prepare the sync" camunda:candidateGroups="operators" />
    <endEvent id="Requested" />
    <endEvent id="Prepared" />
    <sequenceFlow id="F1" sourceRef="ByHand" targetRef="Request" />
    <sequenceFlow id="F2" sourceRef="Request" targetRef="Requested" />
    <sequenceFlow id="F3" sourceRef="OnSignal" targetRef="Prepare" />
    <sequenceFlow id="F4" sourceRef="Prepare" targetRef="Prepared" />
  </process>
</definitions>`;

test("a new, empty data directory beside the engine of before gets its running instances back with their files, as the guide says", async () => {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-emptied-directory-"));
  const clock = { now: Date.now() };
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic", now: () => clock.now });
  try {
    await withPlatform(memory, join(directory, "lost"), clock, async ({ deploy, start }) => {
      await deploy(source);
      await start(1, "before", "one");
    });
    clock.now += 700_000;
    await withPlatform(memory, join(directory, "new"), clock, async (platform) => {
      assert.deepEqual((await platform.searched()).versions.map(({ version, state, instances }) => [version, state, instances]), [[1, "missing", 1]]);
      await platform.deploy(source);
    });
    clock.now += 700_000;
    await withPlatform(memory, join(directory, "new"), clock, async (platform) => {
      assert.equal((await platform.searched()).takenUp, 1);
      assert.deepEqual((await platform.listed()).instances.map(({ definition }) => definition.version), [1]);
    });
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test("an instance that the engine began by itself gets into the lists with its User Task, unmarked, and a lost version of it is told with its file", async () => {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-engine-started-"));
  const clock = { now: Date.now() };
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic", now: () => clock.now });
  const [live, backup] = [join(directory, "live"), join(directory, "backup")];
  try {
    await withPlatform(memory, live, clock, async ({ searched }) => { await searched(); });
    await cp(live, backup, { recursive: true });
    await withPlatform(memory, live, clock, async ({ deploy, start }) => {
      await deploy(signalStarted);
      assert.deepEqual(answer(await start(1, "by-hand", "one")), started(201));
    });
    clock.now += 40_000;
    await withPlatform(memory, live, clock, async ({ listed, tasks, searched }) => {
      for (let asked = 0; asked < 200 && (await listed()).instances.length < 2; asked += 1) await new Promise((resolve) => { setTimeout(resolve, 10); });
      const { instances, takenUp } = await listed();
      assert.deepEqual([instances.length, takenUp], [2, []]);
      const { tasks: open, unrecordedInstances } = await tasks();
      assert.deepEqual([open.map(({ task }) => task.name), unrecordedInstances], [["Prepare the sync"], undefined]);
      const { versions, deployments, takenUp: count } = await searched();
      assert.deepEqual([versions, deployments, count], [[], [], 0]);
    });
    clock.now += 700_000;
    await withPlatform(memory, backup, clock, async ({ searched }) => {
      const { versions, deployments } = await searched();
      const sourceSha256 = createHash("sha256").update(signalStarted).digest("hex");
      assert.deepEqual(versions.map(({ state, instances, sourceSha256: file }) => [state, instances, file]), [["missing", 1, sourceSha256]]);
      assert.deepEqual(deployments.map(({ processId: process, sourceSha256: file, instances }) => [process, file, instances]), [[processId, sourceSha256, 1]]);
    });
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test("the instance of a date gets into the lists with its User Task, whatever became of the starts that were planned for it", async () => {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-date-started-"));
  const clock = { now: Date.now() };
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic", now: () => clock.now });
  try {
    await withPlatform(memory, directory, clock, async (platform) => {
      await platform.searched();
      const version = await platform.deploy(timerSource);
      const { body } = await platform.send("GET", definitionScheduleOccurrencesPath(version.processId, version.version));
      const [cancelled, waiting] = (body as { occurrences: readonly { dueAt: string }[] }).occurrences.map(({ dueAt }) => dueAt);
      assert.ok(cancelled !== undefined && waiting !== undefined);
      const plan = (scheduleId: string) => definitionSchedulePath(version.processId, version.version, scheduleId);
      for (const [scheduleId, dueAt] of [["cancelled", cancelled], ["waiting", waiting]] as const) {
        assert.equal((await platform.send("PUT", plan(scheduleId), JSON.stringify({ dueAt }))).status, 201);
      }
      assert.equal(((await platform.send("DELETE", plan("cancelled"))).body as { status: string }).status, "cancelled");
      const { firing } = memory.host.schedules.created[0]!;
      // The process's own timer starts both dates; nobody else tells the platform of them.
      for (const [index, dueAt] of [cancelled, waiting].entries()) {
        const dueMs = Date.parse(dueAt);
        clock.now = dueMs + 1_000;
        const answer = await memory.host.population.command("timerStart", { commandId: `own timer ${index}`, deploymentId: firing.deploymentId, startEvent: firing.startEvent, dueMs });
        assert.ok(!("refused" in answer));
      }
    });
    clock.now += 40_000;
    await withPlatform(memory, directory, clock, async ({ listed, tasks, searched }) => {
      await searched();
      for (let asked = 0; asked < 200 && (await listed()).instances.length < 2; asked += 1) await new Promise((resolve) => { setTimeout(resolve, 10); });
      const { instances, takenUp } = await listed();
      assert.deepEqual([instances.length, takenUp], [2, []]);
      const { tasks: open, unrecordedInstances } = await tasks();
      assert.deepEqual([open.map(({ task }) => task.name), unrecordedInstances], [["Review the cycle batch", "Review the cycle batch"], undefined]);
    });
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

type Started = Readonly<{ status: number; body: { status?: string; contentCompared?: boolean; error?: { message: string } } }>;
type Deployed = Readonly<{ processId: string; version: number; startCapabilities: { messageStarts: readonly unknown[] } }>;

/**
 * What comes of `lost`, which the database of a platform does not have any more, when `repeated` runs before the search took it up
 * or after it, and `later` a day after that: how many instances the search tells without a record, how many it took up, and how many chains there are.
 */
async function afterTheLoss({ before, lost, search, repeated, later = async () => undefined, unreadable = false }: Readonly<{
  before: (platform: Platform) => Promise<void>;
  lost: (platform: Platform) => Promise<void>;
  search: "first" | "later";
  repeated: (platform: Platform) => Promise<void>;
  later?: (platform: Platform) => Promise<void>;
  /** Whether nobody can read any more which versions the engine has. */
  unreadable?: boolean;
}>): Promise<Readonly<{ told: number; takenUp: number; chains: number }>> {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-repeated-start-"));
  const clock = { now: Date.now() };
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic", now: () => clock.now });
  const [live, backup] = [join(directory, "live"), join(directory, "backup")];
  try {
    await withPlatform(memory, live, clock, before);
    await cp(live, backup, { recursive: true });
    await withPlatform(memory, live, clock, lost);
    if (unreadable) memory.host.population.labelled = async () => null;
    // One that began just now is left to the round after.
    if (search === "first") clock.now += 700_000;
    await withPlatform(memory, backup, clock, async (platform) => {
      await platform.searched();
      await repeated(platform);
    });
    clock.now += 100_000_000;
    let [told, takenUp] = [0, 0];
    await withPlatform(memory, backup, clock, async (platform) => {
      const answered = await platform.searched();
      [told, takenUp] = [answered.versions.reduce((sum, { instances }) => sum + instances, 0), answered.takenUp];
      await later(platform);
    });
    return { told, takenUp, chains: (await memory.host.processes.instancesSince("bpmn-semantic", null, null)).chains.length };
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
}

const started = (status: number) => ({ status, body: "started" });
const refused = (body: string) => ({ status: 409, body });
const anotherStart = "This start ID was already used with different details or by another person. You can't add or change a business key by retrying. This request started nothing. To retry your own start, send its original details. Use a new start ID only if you want to start another instance.";
const answer = ({ status, body }: Started) => ({ status, body: body.error?.message ?? body.status ?? "" });

test("a start repeated after the loss of its row is found again, and answers for the instance it began", async () => {
  for (const search of ["first", "later"] as const) {
    assert.deepEqual(await afterTheLoss({
      before: async ({ deploy }) => { await deploy(source); }, lost: async ({ start }) => { await start(1, "since", "one"); }, search,
      repeated: async ({ start }) => {
        const [one, two] = [await start(1, "since", "one"), await start(1, "since", "one")];
        assert.deepEqual([answer(one), answer(two), one.body.contentCompared, two.body.contentCompared], [started(search === "first" ? 200 : 201), started(200), true, true]);
      },
    }), { told: 0, takenUp: search === "first" ? 1 : 0, chains: 1 });
  }
});

test("a start with other values meets the lost one as a conflict, and neither keeps it from being taken up nor from its right start", async () => {
  const before = async ({ deploy }: Platform) => { await deploy(source); };
  const lost = async ({ start }: Platform) => { await start(1, "since", "one"); };
  const wrong = async ({ start }: Platform) => { assert.deepEqual(answer(await start(1, "since", "two")), refused(anotherStart)); };
  const both = async (platform: Platform) => {
    await wrong(platform);
    const right = await platform.start(1, "since", "one");
    assert.deepEqual([answer(right), right.body.contentCompared], [started(200), true]);
    await wrong(platform);
  };
  for (const search of ["first", "later"] as const) {
    assert.deepEqual(await afterTheLoss({ before, lost, search, repeated: wrong, later: both }), { told: 0, takenUp: 1, chains: 1 });
    assert.deepEqual(await afterTheLoss({ before, lost, search, repeated: both, later: both }), { told: 0, takenUp: search === "first" ? 1 : 0, chains: 1 });
  }
});

test("a new file deployed after the loss does not get the number of the lost version", async () => {
  assert.deepEqual(await afterTheLoss({ before: async ({ deploy }) => { await deploy(source); }, lost: async ({ deploy, start }) => {
    await deploy(`${source}\n<!-- second -->\n`);
    await start(2, "since", "one");
  }, search: "first", repeated: async ({ deploy }) => {
    assert.equal((await deploy(`${source}\n<!-- another second -->\n`)).version, 3);
  } }), { told: 1, takenUp: 0, chains: 1 });
});

test("a start whose version number holds another file since the loss is told so, where nobody could read that the number was used", async () => {
  assert.deepEqual(await afterTheLoss({ unreadable: true, before: async ({ deploy }) => { await deploy(source); }, lost: async ({ deploy, start }) => {
    await deploy(`${source}\n<!-- second -->\n`);
    await start(2, "since", "one");
  }, search: "first", repeated: async ({ deploy, start }) => {
    await deploy(`${source}\n<!-- another second -->\n`);
    const { status, body } = await start(2, "since", "one");
    assert.equal(status, 409);
    assert.match(body.error?.message ?? "", /made when this version number had another file/u);
  } }), { told: 1, takenUp: 0, chains: 1 });
});

test("a Message start repeated after the loss of its publication is found again, whatever was published under its identity meanwhile", async () => {
  let first: Deployed; let second: Deployed;
  const before = async ({ deploy }: Platform) => { first = await deploy(messageSource); second = await deploy(`${messageSource}\n<!-- second -->\n`); };
  const lost = async ({ publish }: Platform) => { await publish("since", first); };
  const publishes = (expected: readonly (readonly ["first" | "second", number])[]) => async ({ publish }: Platform) => {
    for (const [index, [which, status]] of expected.entries()) assert.equal((await publish("since", which === "first" ? first : second)).status, status, `${String(index)}: ${which}`);
  };
  for (const search of ["first", "later"] as const) {
    const takenUp = search === "first" ? 1 : 0;
    assert.deepEqual(await afterTheLoss({ before, lost, search, repeated: publishes([["first", 201], ["first", 200]]) }), { told: 0, takenUp, chains: 1 });
    assert.deepEqual(await afterTheLoss({ before, lost, search, repeated: publishes([["second", 409], ["second", 409]]), later: publishes([["second", 409], ["first", 200], ["second", 409]]) }),
      { told: 0, takenUp: 1, chains: 1 });
    assert.deepEqual(await afterTheLoss({ before, lost, search, repeated: publishes([["second", 409], ["first", 200], ["second", 409]]) }), { told: 0, takenUp, chains: 1 });
  }
});

type Platform = Readonly<{
  send: (method: string, path: string, body?: string) => Promise<Readonly<{ status: number; body: unknown }>>;
  deploy: (bpmn: string) => Promise<Deployed>;
  start: (version: number, startId: string, value: string) => Promise<Started>;
  publish: (publicationId: string, definition: Deployed) => Promise<Started>;
  /** The answer once the search at the start came through. */
  searched: () => Promise<PublicInstanceSearch>;
  listed: () => Promise<ProcessInstanceSearchPage>;
  tasks: () => Promise<WorkTaskSnapshot>;
  /** The status of the answer that the page of the instance reads. */
  execution: (processInstanceId: string) => Promise<number>;
}>;

/** A local server over the engine `memory`, whose `clock` it shares, and the stores in `dataDirectory`, for as long as `use` runs. */
async function withPlatform(memory: ReturnType<typeof createMemoryEngineHostRuntime>, dataDirectory: string, clock: Readonly<{ now: number }>,
  use: (platform: Platform) => Promise<void>): Promise<void> {
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const failures: unknown[] = [];
  const runtime = await createPlatformServer({
    host: "127.0.0.1", port, publicOrigin: origin, dataDirectory, maxSourceBytes: 1024 * 1024,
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
      send,
      deploy: async (bpmn) => {
        const { status, body } = await send("POST", `/api/v1/definitions?sourceId=order.bpmn&semanticProfile=${profile}`, bpmn, "application/bpmn+xml");
        assert.ok(status < 300, JSON.stringify(body));
        return (body as { definition: Deployed }).definition;
      },
      start: async (version, startId, value) => await put(definitionVersionStartPath(processId, version, startId),
        { initialVariables: [{ name: "text", value: { kind: "string", value } }] }),
      publish: async (publicationId, { processId, version, startCapabilities }) => await put(messageStartPublicationPath(publicationId),
        { definition: { processId, version }, messageStart: startCapabilities.messageStarts[0] }),
      listed: async () => decodeProcessInstanceSearchPage((await send("GET", processInstancesPath({}))).body),
      tasks: async () => decodeWorkTaskSnapshot((await send("GET", "/api/v1/work-tasks")).body),
      execution: async (processInstanceId) => (await send("GET", executionPublicationExportPath(processInstanceId))).status,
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
