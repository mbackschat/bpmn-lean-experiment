/** Every entry that has the engine do something, on the composed server, while an engine without a Worker answers nothing. */
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer, request as sendNodeRequest } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  decodeWorkTaskSnapshot,
  definitionCorrelatedMessagePublicationPath,
  definitionVersionStartPath,
  incidentActionPath,
  messageStartPublicationPath,
  workTaskClaimPath,
  workTaskCompletionPath,
  workTasksPath,
} from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPlatformServer, defaultAnswerLimitMs } from "@bpmn-lean/platform-server";

const file = (path: string) => new URL(`../../../../${path}`, import.meta.url);
const answerLimitMs = 400;

test("every entry is answered in time while the engine answers nothing, and the server closes", { timeout: 30_000 }, async () => {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-answer-limit-"));
  const port = await allocatePort();
  const origin = `http://127.0.0.1:${port}`;
  const engine = silenceable();
  const failures = recordingInternalFailures();
  const runtime = await createPlatformServer({
    host: "127.0.0.1", port, publicOrigin: origin, dataDirectory, maxSourceBytes: 1024 * 1024, parserDeadlineMs: 1_000,
    temporalAddress: "127.0.0.1:7233", temporalNamespace: "default", temporalTaskQueue: "bpmn-semantic", temporalConnectTimeoutMs: 5_000,
    engineDeployment: {
      profiles: { "cibseven-2.2.0": await relationships("cibseven-2.2.0"), "bpmn-2.0.2": await relationships("bpmn-2.0.2") },
      servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true }, effectStartToCloseMs: 30_000,
    },
    fakeActorId: "demo-user", fakeActorGroups: ["reviewers", "operators"], operationsGroupId: "operators", maxWorkProcesses: 100, maxWorkTasks: 1_000,
  }, { engineHostRuntime: engine.runtime, reportInternalFailure: failures.reporter, answerLimitMs });
  const send = (method: string, path: string, body?: string | Uint8Array, contentType = "application/json") =>
    request(port, method, path, body, contentType);
  const deploying = (sourceId: string, profile: string, source: string | Uint8Array) =>
    [`/api/v1/definitions?sourceId=${sourceId}&semanticProfile=${profile}`, source, "application/bpmn+xml"] as const;
  const deploy = async (...input: Parameters<typeof deploying>): Promise<DeployedDefinitionVersion> => {
    const { status, body } = await send("POST", ...deploying(...input));
    assert.equal(status, 201, JSON.stringify(body));
    return (body as Readonly<{ definition: DeployedDefinitionVersion }>).definition;
  };
  let closed = false;
  try {
    await runtime.listen();
    const reviewSource = await readFile(file("scenarios/user-task-assignment-form-metadata/process.bpmn"));
    const review = await deploy("review.bpmn", "cibseven-2.2.0", reviewSource);
    const messageStart = await deploy("message-start.bpmn", "cibseven-2.2.0", await readFile(file("scenarios/message-start-event/process.bpmn")));
    const settlement = await deploy("settlement.bpmn", "bpmn-2.0.2", await readFile(file("scenarios/message-key-correlation/process.bpmn")));
    const startPath = definitionVersionStartPath(review.processId, review.version);
    const started = await send("POST", startPath, JSON.stringify({ initialVariables: [] }));
    assert.equal(started.status, 201, JSON.stringify(started.body));
    const { processInstanceId } = (started.body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance;
    const [open] = decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks;
    assert.ok(open !== undefined);
    const claimed = await send("PUT", workTaskClaimPath(open.task.id), JSON.stringify({ actionId: "claim", expectedGeneration: 0 }));
    assert.equal(claimed.status, 201, JSON.stringify(claimed.body));

    const occurrence = open.task.id;
    const entries: Readonly<Record<string, readonly [method: string, path: string, body: string | Uint8Array, contentType?: string]>> = {
      start: ["POST", startPath, JSON.stringify({ initialVariables: [] })],
      deployment: ["POST", ...deploying("review.bpmn", "cibseven-2.2.0", reviewSource)],
      "Message start": ["PUT", messageStartPublicationPath("publication"), JSON.stringify({
        definition: { processId: messageStart.processId, version: messageStart.version }, messageStart: messageStart.startCapabilities.messageStarts[0],
      })],
      "correlated Message": ["PUT",
        definitionCorrelatedMessagePublicationPath(settlement.processId, settlement.version, "MessageCatch_CorrelatedSettlement", "command"),
        JSON.stringify({ payload: { kind: "string", value: "settlement" } })],
      "incident action": ["PUT", incidentActionPath("retry"), JSON.stringify({ kind: "retryIncident", incidentId: { effectId: occurrence, generation: 1 } })],
      "one more attempt": ["PUT", incidentActionPath("release"), JSON.stringify({ kind: "releaseHeldStep", heldStepId: { life: "life", number: 1, occurrence } })],
      cancellation: ["PUT", incidentActionPath("cancel"), JSON.stringify({ kind: "cancelInstance", processInstanceId })],
      "task completion": ["PUT", workTaskCompletionPath("complete"), JSON.stringify({ taskId: open.task.id, expectedClaimGeneration: 1, submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }] })],
    };
    engine.fallSilent();
    for (const [entry, sent] of Object.entries(entries)) {
      const asked = engine.unanswered();
      const { status, body } = await send(...sent);
      assert.deepEqual([entry, status, body], [entry, 500,
        { error: { code: "internalFailure", message: "The request got no answer in time. It may still take effect." } }]);
      assert.ok(engine.unanswered() > asked, `${entry} asked the engine nothing`);
    }
    assert.equal(failures.reports.length, Object.keys(entries).length);

    // One request still waits when the server is told to close, as at a signal.
    const waiting = send(...entries["cancellation"]!);
    await new Promise((resolve) => setTimeout(resolve, answerLimitMs / 4));
    const begun = performance.now();
    closed = true;
    await runtime.close();
    assert.ok(performance.now() - begun < answerLimitMs * 3, "closing waited for the engine");
    assert.equal((await waiting).status, 500);
  } finally {
    if (!closed) await runtime.close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
});

test("the evaluation set-up leaves the server the time to answer what still waits", async () => {
  const [, service] = /^ {2}platform-api:\n((?: {4}.*\n)+)/mu.exec(await readFile(file("compose.yaml"), "utf8"))!;
  const [, seconds] = /^ {4}stop_grace_period: (\d+)s$/mu.exec(service!)!;
  // Node keeps the connection of such an answer for five more seconds (`Server.keepAliveTimeout`).
  assert.ok(Number(seconds) * 1_000 > defaultAnswerLimitMs + createServer().keepAliveTimeout);
});

/** One request on a connection of its own, which ends with it: a closing server waits out an idle one that `fetch` keeps. */
function request(port: number, method: string, path: string, body: string | Uint8Array | undefined, contentType: string): Promise<{ status: number | undefined; body: unknown }> {
  return new Promise((resolve, reject) => {
    const sent = sendNodeRequest({ host: "127.0.0.1", port, method, path, agent: false, timeout: 5_000, headers: body === undefined ? {} : { "content-type": contentType } }, (incoming) => {
      let text = "";
      incoming.setEncoding("utf8").on("data", (part: string) => { text += part; }).on("error", reject);
      incoming.on("end", () => { resolve({ status: incoming.statusCode, body: JSON.parse(text) as unknown }); });
    });
    sent.on("timeout", () => { sent.destroy(new Error(`${path} got no answer`)); }).on("error", reject).end(body);
  });
}

/** An engine in this process that can stop answering, as one whose Worker is gone: what it is asked from then on stays open. */
function silenceable() {
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" });
  let silent = false;
  let unanswered = 0;
  const wrap = <Host extends object>(host: Host): Host => new Proxy(host, {
    get: (target, name) => {
      const value: unknown = Reflect.get(target, name);
      if (typeof value !== "function") return value;
      return (...given: unknown[]): unknown => {
        if (!silent) return Reflect.apply(value, target, given);
        unanswered += 1;
        return new Promise<never>(() => undefined);
      };
    },
  });
  const { processes, schedules, population } = memory.host;
  return {
    runtime: { ...memory, host: { ...memory.host, processes: wrap(processes), schedules: wrap(schedules), population: wrap(population) } },
    fallSilent: () => { silent = true; },
    unanswered: () => unanswered,
  };
}

async function relationships(profile: string): Promise<readonly string[]> {
  return (JSON.parse(await readFile(file(`profiles/${profile}/profile.json`), "utf8")) as Readonly<{ bpmn: Readonly<{ relationships: string[] }> }>).bpmn.relationships;
}

async function allocatePort(): Promise<number> {
  const server = createServer();
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  const address = server.address();
  assert.ok(address !== null && typeof address === "object");
  await new Promise<void>((resolve) => { server.close(() => { resolve(); }); });
  return address.port;
}
