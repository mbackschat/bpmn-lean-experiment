/**
 * A stored start is sent once only, so everything that can fail without having sent it is answered before: `undecided`
 * for what the deployment, and not the version or the request, keeps back, and a refusal for good for the rest. Both kinds
 * of stored start answer alike.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineStartReadinessStatus,
  compileBpmnDefinition,
  engineDefinitionMessageStartWorkflowId,
  prepareBpmnDefinitionMessageStart,
  prepareBpmnDefinitionVersionStart,
  readyBpmnDefinitionMessageStart,
  readyBpmnDefinitionVersionStart,
  type EngineHost,
  type EngineLimits,
  type EngineProfile,
} from "@bpmn-lean/engine-api";
import { sendLimitEpochMs, sendingBefore } from "@bpmn-lean/temporal-host/host";
import { deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation } from "./support.ts";

const { Ready, Undecided, IntegrityFailure } = EngineStartReadinessStatus;

/** What a later asking may do differently from the preparation that was stored. */
type Changed = Partial<Readonly<{ host: EngineHost; limits: EngineLimits; profile: EngineProfile; bytes: Uint8Array; expectedSha256: string;
  processInstanceId: string }>>;

async function version(host: EngineHost, path: string) {
  const bytes = await scenarioBytes(path);
  const compiled = await compileBpmnDefinition({ bytes, sourceId: "stored", profile: standardProfile, limits });
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error(`${path} is not admitted`);
  return {
    host, bytes, sourceId: "stored", expectedSha256: await sha256(bytes), expectedByteLength: bytes.byteLength,
    profile: standardProfile, expectedProcessId: compiled.definition.ref.definitionKey, version: 1,
    expectedStarts: compiled.capabilities.starts, processInstanceId: "instance", limits,
  };
}

const families = {
  "a direct start": async (host: EngineHost) => {
    const request = await deployed({ ...await version(host, "user-task-preserved-notation/process.bpmn"), initialVariables: [] });
    const prepared = await prepareBpmnDefinitionVersionStart(request);
    if (prepared.status !== "admitted") throw new Error("not admitted");
    return async (changed: Changed = {}) =>
      await readyBpmnDefinitionVersionStart({ ...request, expectedIntent: prepared.intent, deployment: null, ...changed });
  },
  "a Message start": async (host: EngineHost) => {
    const { expectedStarts, ...request } = await deployed(await version(host, "message-start-event/process.bpmn"));
    const [start] = expectedStarts;
    if (start?.trigger.kind !== "message") throw new Error("no Message start");
    const stored = { ...request, messageStart: { startEventId: start.startEventId, channel: start.trigger.channel }, commandId: "command",
      workflowId: engineDefinitionMessageStartWorkflowId(testPopulation, "instance") };
    const prepared = await prepareBpmnDefinitionMessageStart({ ...stored, expectedStarts });
    if (prepared.status !== "admitted") throw new Error("not admitted");
    return async (changed: Changed = {}) => await readyBpmnDefinitionMessageStart({ ...stored, expectedIntent: prepared.intent, ...changed });
  },
} as const;

const nothing = { timers: false, messages: false, effects: false, userTasks: false, calls: false };
const unread = new TextEncoder().encode("<definitions");

for (const [family, stored] of Object.entries(families)) {
  test(`${family} is answered before anything is sent, undecided for what only the deployment keeps back`, async () => {
    const memory = testHost();
    let sent = 0;
    const host: EngineHost = { ...memory, processes: { ...memory.processes, start: () => { sent += 1; throw new Error("sent"); } } };
    const ready = await stored(host);
    const answered = async (changed?: Changed) => {
      const answer = await ready(changed);
      return [answer.status, "failure" in answer ? answer.failure.code : null];
    };
    assert.deepEqual(await answered(), [Ready, null]);
    const [status, code] = await answered({ host: { ...host, served: nothing } });
    assert.equal(status, Undecided);
    assert.match(String(code), /^host\.(messages|userTasks)$/u);
    assert.deepEqual(await answered({ limits: { ...limits, maxBytes: 10 } }), [Undecided, "source.tooLarge"]);
    assert.deepEqual(await answered({ bytes: unread, expectedSha256: await sha256(unread) }), [Undecided, "parser.failure"]);
    assert.deepEqual(await answered({ host: testHost() }), [Undecided, "definition-not-deployed"]);
    await assert.rejects(answered({ host: { ...host, population: { ...host.population,
      deployment: () => Promise.reject(new Error("the registry could not be read")) } } }), /could not be read/u);

    assert.deepEqual(await answered({ expectedSha256: "0".repeat(64) }), [IntegrityFailure, "definitionCompilationRejected"]);
    const drift = family === "a direct start" ? "directStartConstructorDrift" : "messageStartConstructorDrift";
    assert.deepEqual(await answered({ processInstanceId: "other" }), [IntegrityFailure, drift]);
    assert.deepEqual(await answered({ profile: { ...standardProfile, relations: ["CIB-OP-0016"] } }), [IntegrityFailure, drift]);
    assert.equal(sent, 0);
  });

  test(`${family} that is ready is sent without another reading of the version or the population`, async () => {
    const memory = testHost();
    let readable = true;
    const host: EngineHost = { ...memory, population: { ...memory.population, deployment: async (id) => {
      if (!readable) throw new Error("the registry could not be read");
      return await memory.population.deployment(id);
    } } };
    const answer = await (await stored(host))();
    if (answer.status !== Ready) throw new Error(answer.failure.evidence);
    readable = false;
    assert.equal((await answer.send()).status, "started");
  });

  test(`${family} is sent to its end though its caller's time is over, since nobody sends it again`, async () => {
    const memory = testHost();
    const limits: number[] = [];
    const host: EngineHost = { ...memory, processes: { ...memory.processes, start: (request) => {
      limits.push(sendLimitEpochMs());
      return memory.processes.start(request);
    } } };
    const ready = await stored(host);
    const answer = await ready();
    if (answer.status !== Ready) throw new Error(answer.failure.evidence);
    assert.equal((await sendingBefore(Date.now(), async () => await answer.send())).status, "started");
    assert.deepEqual(limits, [Infinity]);
  });
}
