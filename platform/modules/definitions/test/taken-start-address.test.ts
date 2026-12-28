/**
 * What becomes of two direct starts under one identity when only the engine still knows the first, as after the platform's database
 * was put back. The engine runs in process, and every start goes through the real gateway.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { ArtifactPutStatus } from "@bpmn-lean/platform-artifact-store";
import { BpmnEngineGateway, DefinitionCompilationStatus } from "@bpmn-lean/platform-engine-gateway";
import type { DefinitionVersionStarter, EngineHostRuntime } from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import {
  ConfirmedProcessInstancePublicationService,
  DefinitionStartService,
  InMemoryConfirmedProcessInstanceRepository,
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlDirectStartRecoveryStep,
} from "@bpmn-lean/platform-definitions";
import type { DefinitionMetadata } from "@bpmn-lean/platform-definitions";

import { recoveryRuntime, workerPass } from "./support/local-recovery-runtime.ts";

type Host = EngineHostRuntime["host"];
const processId = "Process_SequentialUserTask";
const instanceId = "the instance";
const profile = "taken-start-address";
const bytes = new Uint8Array(await readFile(new URL("../../../../scenarios/user-task-preserved-notation/process.bpmn", import.meta.url)));
const conflict = (held: string) => ({ status: "conflict", held });
const started = (created: boolean, contentCompared = true) => ({ status: "started", created, contentCompared });

/** One engine and any number of platforms over it, each with the rows its database holds. */
async function engine() {
  const host = createMemoryEngineHostRuntime({ taskQueue: "taken-start-address", now: () => 1_000 }).host;
  const gateway = new BpmnEngineGateway({ host, maxSourceBytes: 1_048_576, parserDeadlineMs: 5_000, profileRelations: () => [] });
  const compiled = await gateway.compileDefinition({ bytes, resources: [], sourceId: "source", expectedSha256: undefined, semanticProfile: profile });
  if (compiled.status !== DefinitionCompilationStatus.Accepted) throw new Error(JSON.stringify(compiled.diagnostics));
  const definition: DefinitionMetadata = { processId, version: 1, source: compiled.source, semanticProfile: profile, startCapabilities: compiled.startCapabilities, sourceOverlay: null };
  await gateway.registerDefinitionVersion({ bytes, resources: [], sourceId: "source", expectedSha256: compiled.source.sha256, semanticProfile: profile, expectedProcessId: processId, version: 1 });
  return { host, gateway, definition };
}

type Engine = Awaited<ReturnType<typeof engine>>;

function platform({ gateway, definition }: Engine, rows = new InMemoryConfirmedProcessInstanceRepository(), changed: Partial<DefinitionVersionStarter> = {}) {
  const starter: DefinitionVersionStarter = {
    prepareDefinitionVersion: async (request) => await gateway.prepareDefinitionVersion(request),
    readyDefinitionVersionStart: async (request) => await gateway.readyDefinitionVersionStart(request),
    describeDefinitionVersionStart: async (request) => await gateway.describeDefinitionVersionStart(request),
    startDefinitionVersion: async (request) => await gateway.startDefinitionVersion(request),
    ...changed,
  };
  const delivered: string[] = [];
  const publications = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined, repository: rows,
    operate: { recordConfirmedProcessInstance: async ({ instance }) => { delivered.push(instance.processInstanceId); } },
    work: { recordConfirmedProcessInstance: async () => undefined },
  });
  const service = new DefinitionStartService(starter, { put: async () => ({ status: ArtifactPutStatus.Stored }), get: async () => bytes }, {
    allocateNext: async () => { throw new Error("deployment is outside this fixture"); },
    listLatest: async () => [], decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => [], get: async () => definition,
  }, () => instanceId, publications);
  return {
    rows, delivered,
    takeUp: publications.takeUp.bind(publications),
    host: service.directStartRecoveryHost(),
    recover: async () => { await service.reconcileProcessInstance(instanceId); },
    state: async () => (await rows.get(instanceId))?.state,
    /** The answer without the identities, which are the same in every case. */
    start: async (value: string) => {
      const answer = await service.start({ processId, version: 1, startId: "start" }, { initialVariables: [{ name: "text", value: { kind: "string", value } }] });
      switch (answer.status) {
        case "started": return { status: answer.status, created: answer.created, contentCompared: answer.contentCompared };
        case "conflict": return { status: answer.status, held: answer.held };
        default: return { status: answer.status };
      }
    },
  };
}

const chains = async (host: Host) => (await host.processes.instancesSince("taken-start-address", null, null)).chains.length;
const statuses = (answers: readonly Readonly<{ status: string }>[]) => answers.map(({ status }) => status).sort();

test("of two starts with other values at once one begins the instance and the other conflicts", async () => {
  const one = await engine();
  const { start } = platform(one);
  assert.deepEqual(statuses(await Promise.all([start("a"), start("b")])), ["conflict", "started"]);
  assert.equal(await chains(one.host), 1);
});

for (const order of [["a", "b"], ["b", "a"]] as const) {
  test(`after a loss the start that began the instance finds it again, though ${order.join(" and then ")} ask at once`, async () => {
    const one = await engine();
    await platform(one).start("a");
    const restored = platform(one);
    const answers = Object.fromEntries(await Promise.all(order.map(async (value) => [value, (await restored.start(value)).status] as const)));
    assert.deepEqual(answers, { a: "started", b: "conflict" });
    assert.deepEqual([await restored.state(), await chains(one.host), restored.delivered.length], ["confirmed", 1, 1]);
  });
}

test("the right start does not wait for the wrong one that is under way, which then leaves the row alone", async () => {
  const one = await engine();
  await platform(one).start("a");
  const entered = Promise.withResolvers<void>();
  const gate = Promise.withResolvers<void>();
  const restored = platform(one, undefined, {
    readyDefinitionVersionStart: async (request) => {
      const readiness = await one.gateway.readyDefinitionVersionStart(request);
      if (readiness.status !== "ready") return readiness;
      return { status: readiness.status, send: async () => { entered.resolve(); await gate.promise; return await readiness.send(); } };
    },
  });
  const wrong = restored.start("b");
  await entered.promise;
  assert.deepEqual(await restored.start("a"), started(false));
  gate.resolve();
  assert.deepEqual(await wrong, conflict("otherStart"));
  assert.deepEqual([await restored.state(), await restored.start("a"), restored.delivered], ["confirmed", started(false), [instanceId]]);
});

for (const recovery of ["local", "shared"] as const) {
  test(`${recovery} recovery that sends a wrong start of a lost one ends it as that, and the right one takes its place`, async () => {
    const one = await engine();
    await platform(one).start("a");
    const rows = new InMemoryConfirmedProcessInstanceRepository();
    const dying = platform(one, rows, { readyDefinitionVersionStart: async (request) => {
      const readiness = await one.gateway.readyDefinitionVersionStart(request);
      return readiness.status === "ready" ? { status: readiness.status, send: async () => await new Promise(() => undefined) } : readiness;
    } });
    void dying.start("b");
    while (await dying.state() !== "starting") await new Promise((resolve) => { setImmediate(resolve); });
    const restored = platform(one, rows);
    if (recovery === "local") {
      await assert.rejects(restored.recover(), /another start at its address/u);
      await restored.recover();
    } else {
      const runtime = recoveryRuntime(rows);
      await workerPass(new PostgresqlDirectStartRecoveryStep({ runtime, host: restored.host }), runtime, instanceId, PostgresqlDefinitionsRecoveryStepKind.Complete);
    }
    assert.equal(await restored.state(), "addressTaken");
    assert.deepEqual([await restored.start("b"), await restored.start("a"), await restored.start("b")], [conflict("otherStart"), started(false), conflict("otherStart")]);
    assert.equal(await chains(one.host), 1);
  });
}

test("nothing is sent to an address that was seen with another start, also after the engine forgot that one", async () => {
  const one = await engine();
  await platform(one).start("a");
  const restored = platform(one);
  assert.deepEqual(await restored.start("b"), conflict("otherStart"));
  const forgetful = await engine();
  const later = platform(forgetful, restored.rows);
  for (const value of ["b", "a", "c"]) assert.deepEqual(await later.start(value), conflict("gone"));
  assert.deepEqual([await later.state(), await chains(forgetful.host)], ["addressTaken", 0]);
});

test("a look without an answer refuses no start, and one that is stored is sent without a look", async () => {
  const one = await engine();
  await platform(one).start("a");
  const rows = new InMemoryConfirmedProcessInstanceRepository();
  const silent = platform(one, rows, { describeDefinitionVersionStart: async () => ({ status: "unavailable" as Awaited<ReturnType<DefinitionVersionStarter["describeDefinitionVersionStart"]>>["status"] }) });
  assert.deepEqual(await silent.start("a"), started(true));

  const other = platform(one);
  assert.deepEqual(await other.start("b"), conflict("otherStart"));
  const deaf = platform(one, other.rows, { describeDefinitionVersionStart: async () => ({ status: "unavailable" as Awaited<ReturnType<DefinitionVersionStarter["describeDefinitionVersionStart"]>>["status"] }) });
  await assert.rejects(deaf.start("a"), { name: "DefinitionStartIntegrityError" });
  assert.deepEqual(await other.start("a"), started(false));
});

test("a row that failed before its cause was kept heals with the next request", async () => {
  const one = await engine();
  await platform(one).start("a");
  for (const first of ["a", "b"]) {
    const restored = platform(one);
    await restored.start("b");
    const row = await restored.rows.get(instanceId);
    assert.ok(row !== null && row.intent !== null && row.startCommandBytes !== null);
    const failed = new InMemoryConfirmedProcessInstanceRepository();
    const { record } = await failed.reserveDirect({ instance: row.instance, locator: row.locator, intent: row.intent, startCommandBytes: row.startCommandBytes });
    await failed.compareAndSetState(record, "integrityFailure");
    const later = platform(one, failed);
    assert.deepEqual(await later.start(first), first === "a" ? started(false) : conflict("otherStart"));
    assert.equal(await later.state(), first === "a" ? "confirmed" : "addressTaken");
  }
});

test("a start that was taken up answers its repeat, whose command is kept then, and refuses other values", async () => {
  const one = await engine();
  const first = platform(one);
  await first.start("a");
  const { instance, locator, intent, startCommandBytes } = (await first.rows.get(instanceId))!;
  for (const earlier of ["nothing", "a wrong repeat"]) {
    const restored = platform(one);
    if (earlier !== "nothing") assert.deepEqual(await restored.start("b"), conflict("otherStart"));
    await restored.takeUp({ instance, locator }, intent);
    await restored.takeUp({ instance, locator }, intent);
    assert.deepEqual([(await restored.rows.get(instanceId))?.startCommandBytes, restored.delivered], [null, [instanceId]]);
    assert.deepEqual(await restored.start("b"), conflict("otherStart"));
    assert.deepEqual(await restored.start("a"), started(false));
    assert.deepEqual((await restored.rows.get(instanceId))?.startCommandBytes, startCommandBytes);
    assert.deepEqual([await restored.start("a"), await restored.start("b")], [started(false), conflict("otherStart")]);
  }
  assert.equal(await chains(one.host), 1);
});

test("a repeat of a start that was taken up is answered as not compared where the engine compiles its version to another program or refuses it", async () => {
  const one = await engine();
  const first = platform(one);
  await first.start("a");
  const { instance, locator, intent } = (await first.rows.get(instanceId))!;
  const failure = { code: "host.deployment.programChanged", evidence: "another program" };
  const prepare: DefinitionVersionStarter["prepareDefinitionVersion"] = async (request) => await one.gateway.prepareDefinitionVersion(request);
  const changes: Partial<DefinitionVersionStarter>[] = [{
    prepareDefinitionVersion: async (request) => {
      const prepared = await prepare(request);
      return prepared.status === "admitted" ? { ...prepared, intent: { ...prepared.intent, intentSha256: "0".repeat(64) } } : prepared;
    },
    readyDefinitionVersionStart: async () => ({ status: "rejected", failure }) as Awaited<ReturnType<DefinitionVersionStarter["readyDefinitionVersionStart"]>>,
  }, ...["rejected", "integrityFailure"].map((status) => ({
    prepareDefinitionVersion: async (request: Parameters<DefinitionVersionStarter["prepareDefinitionVersion"]>[0]) => ({ ...await prepare(request), status, failure }) as Awaited<ReturnType<DefinitionVersionStarter["prepareDefinitionVersion"]>>,
  }))];
  for (const changed of changes) {
    const restored = platform(one, undefined, changed);
    await restored.takeUp({ instance, locator }, intent);
    assert.deepEqual(await restored.start("a"), started(false, false));
    assert.deepEqual((await restored.rows.get(instanceId))?.intent, intent);
  }
});

test("a found start whose intent was not learned is answered as not compared, whatever values its repeat has", async () => {
  const one = await engine();
  const first = platform(one);
  await first.start("a");
  const { instance, locator } = (await first.rows.get(instanceId))!;
  const restored = platform(one);
  await restored.takeUp({ instance, locator }, null);
  for (const value of ["a", "b"]) assert.deepEqual(await restored.start(value), started(false, false));
});

test("a request that stores its start while the same one is taken up goes on with it", async () => {
  const one = await engine();
  const first = platform(one);
  await first.start("a");
  const { instance, locator, intent } = (await first.rows.get(instanceId))!;
  const rows = new InMemoryConfirmedProcessInstanceRepository();
  const restored = platform(one, rows, { readyDefinitionVersionStart: async (request) => {
    const readiness = await one.gateway.readyDefinitionVersionStart(request);
    if (await rows.get(instanceId) === null) await restored.takeUp({ instance, locator }, intent);
    return readiness;
  } });
  assert.deepEqual(await restored.start("a"), started(false));
  assert.equal(await chains(one.host), 1);
});

test("an instance found under the start identity without its values is answered, and named as not compared", async () => {
  const one = await engine();
  const { rows, start } = platform(one);
  await rows.confirm({ instance: { processInstanceId: instanceId, definition: one.definition }, locator: "locator" });
  assert.deepEqual(await start("a"), started(false, false));
  assert.equal(await chains(one.host), 0);
});
