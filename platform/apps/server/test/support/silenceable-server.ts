/** The composed local server over an engine in this process that can stop answering, as one whose Worker is gone, or read a history slowly. */
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer, request as sendNodeRequest } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { setTimeout as pause } from "node:timers/promises";

import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";
import { createPlatformServer } from "@bpmn-lean/platform-server";
import type { PlatformServerRuntime } from "@bpmn-lean/platform-server";

export const repositoryFile = (path: string) => new URL(`../../../../../${path}`, import.meta.url);

export type Answer = Readonly<{ status: number | undefined; body: unknown }>;
export type Sent = readonly [method: string, path: string, body?: string | Uint8Array, contentType?: string];
export type SilenceableServer = Readonly<{
  dataDirectory: string;
  engine: ReturnType<typeof silenceable>;
  failures: ReturnType<typeof recordingInternalFailures>;
  send: (...sent: Sent) => Promise<Answer>;
  deploy: (sourceId: string, profile: string, source: string | Uint8Array) => Promise<DeployedDefinitionVersion>;
  close: () => Promise<void>;
  /** Restarts the server with the signed-in person as a member of these groups alone. */
  actAs: (...groups: readonly string[]) => Promise<void>;
  /** Closes the server and opens another one over the same data and the same engine, which gives a request `answerLimitMs`, asks for business keys every `businessKeyRoundEveryMs`, for what the engine has not taken every `engineRoundEveryMs` and for open Messages every `messageRoundEveryMs`, by default as a server that nobody told. */
  restart: (answerLimitMs?: number, businessKeyRoundEveryMs?: number, engineRoundEveryMs?: number, messageRoundEveryMs?: number) => Promise<void>;
  /** Whoever asks the server opened next is this person, in these groups. */
  signIn: (actorId: string, groups: readonly string[]) => void;
}>;

export const deploying = (sourceId: string, profile: string, source: string | Uint8Array): Sent =>
  ["POST", `/api/v1/definitions?sourceId=${sourceId}&semanticProfile=${profile}`, source, "application/bpmn+xml"];

/** Runs `use` over a server with the answer limit of one that nobody told; a test about a short limit restarts it with one once its set-up is done. */
export async function withSilenceableServer(use: (server: SilenceableServer) => Promise<void>): Promise<void> {
  const dataDirectory = await mkdtemp(join(tmpdir(), "bpmn-lean-silent-engine-"));
  const engine = silenceable();
  const failures = recordingInternalFailures();
  const profiles = { "cibseven-2.2.0": await relationships("cibseven-2.2.0"), "bpmn-2.0.2": await relationships("bpmn-2.0.2") };
  let port = 0;
  let runtime: PlatformServerRuntime | null = null;
  const close = async (): Promise<void> => {
    const open = runtime;
    runtime = null;
    await open?.close();
  };
  let person = { fakeActorId: "demo-user", fakeActorGroups: ["reviewers", "operators"] as readonly string[] };
  const restart = async (answerLimitMs?: number, businessKeyRoundEveryMs?: number, engineRoundEveryMs?: number, messageRoundEveryMs?: number): Promise<void> => {
    await close();
    port = await allocatePort();
    runtime = await createPlatformServer({
      host: "127.0.0.1", port, publicOrigin: `http://127.0.0.1:${port}`, dataDirectory, maxSourceBytes: 1024 * 1024,
      temporalAddress: "127.0.0.1:7233", temporalTls: null, temporalNamespace: "default", temporalTaskQueue: "bpmn-semantic", temporalConnectTimeoutMs: 5_000,
      engineDeployment: {
        profiles, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true },
      },
      ...person, operationsGroupId: "operators", maxWorkProcesses: 100, maxWorkTasks: 1_000,
    }, { engineHostRuntime: (options) => engine.opened(options.earlierPublicationWaitMs), now: engine.now, reportInternalFailure: failures.reporter, ...(answerLimitMs === undefined ? {} : { answerLimitMs }), ...(businessKeyRoundEveryMs === undefined ? {} : { businessKeyRoundEveryMs }), ...(engineRoundEveryMs === undefined ? {} : { engineRoundEveryMs }), ...(messageRoundEveryMs === undefined ? {} : { messageRoundEveryMs }) });
    await runtime.listen();
  };
  const send = (...sent: Sent) => request(port, ...sent);
  try {
    await restart();
    await use({
      dataDirectory, engine, failures, send, close, restart,
      signIn: (fakeActorId, fakeActorGroups) => { person = { fakeActorId, fakeActorGroups }; },
      actAs: async (...groups) => {
        person = { ...person, fakeActorGroups: groups };
        await restart();
      },
      deploy: async (...input) => {
        const { status, body } = await send(...deploying(...input));
        assert.equal(status, 201, JSON.stringify(body));
        return (body as Readonly<{ definition: DeployedDefinitionVersion }>).definition;
      },
    });
  } finally {
    engine.answerAgain();
    await close();
    await rm(dataDirectory, { recursive: true, force: true });
  }
}

/** One request on a connection of its own, which ends with it: a closing server waits out an idle one that `fetch` keeps. */
function request(port: number, method: string, path: string, body?: string | Uint8Array, contentType = "application/json"): Promise<Answer> {
  return new Promise((resolve, reject) => {
    const sent = sendNodeRequest({ host: "127.0.0.1", port, method, path, agent: false, timeout: 5_000, headers: body === undefined ? {} : { "content-type": contentType } }, (incoming) => {
      let text = "";
      incoming.setEncoding("utf8").on("data", (part: string) => { text += part; }).on("error", reject);
      incoming.on("end", () => { resolve({ status: incoming.statusCode, body: JSON.parse(text) as unknown }); });
    });
    sent.on("timeout", () => { sent.destroy(new Error(`${path} got no answer`)); }).on("error", reject).end(body);
  });
}

/** What of a population its ingress answers or is asked for first, so that it fails without one. */
const ingressCalls: ReadonlySet<string | symbol> = new Set(["registerDeployment", "deployment", "deployments", "deploymentIds", "newestVersions", "messageStarters", "command", "result"]);

/** What the engine is asked while it is silent waits until it answers again. */
function silenceable() {
  const memory = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic" });
  let silent: Readonly<{ asked: (name: string) => boolean; isTaken: boolean; answered: Promise<void>; answer: () => void }> | null = null;
  let lateMs = 0;
  let unanswered = 0;
  let pageMs: number | null = null;
  let waitMs: number | undefined;
  let nowMs = 0;
  let pages = 0;
  let forgotten = false;
  let lost = false;
  const absent = createMemoryEngineHostRuntime({ taskQueue: "bpmn-semantic", created: false }).host.population;
  const wrap = <Host extends object>(host: Host): Host => new Proxy(host, {
    get: (target, name) => {
      const value: unknown = Reflect.get(target, name);
      if (typeof value !== "function") return value;
      return (...given: unknown[]): unknown => {
        if (pageMs !== null && name === "publication") {
          nowMs += pageMs;
          pages += 1;
          return Reflect.apply(value, target, [given[0], given[1], 1]);
        }
        if (forgotten && name === "describe") return Promise.resolve(null);
        if (lost && ingressCalls.has(name)) return Reflect.apply(Reflect.get(absent, name) as typeof value, absent, given) as unknown;
        const apply = () => Reflect.apply(value, target, given) as unknown;
        if (silent === null || !silent.asked(String(name))) return lateMs === 0 ? apply() : pause(lateMs).then(apply);
        unanswered += 1;
        if (!silent.isTaken) return silent.answered.then(apply);
        const { answered } = silent;
        return Promise.resolve(apply()).finally(async () => { await answered; });
      };
    },
  });
  const { processes, schedules, population, timers } = memory.host;
  const runtime = { ...memory, host: { ...memory.host, processes: wrap(processes), schedules: wrap(schedules), population: wrap(population), timers: wrap(timers) } };
  return {
    opened: (earlierPublicationWaitMs: number | undefined) => {
      waitMs = earlierPublicationWaitMs;
      return runtime;
    },
    /** Whether the engine has a Workflow of this ID. */
    hasWorkflow: async (workflowId: string) => await processes.describe(workflowId) !== null,
    /** Brings what the engine's own work would, such as the attempt of an asynchronous step, which nothing starts by itself here. */
    arrive: async (workflowId: string, stimulus: Parameters<typeof processes.arrive>[1]) => await processes.arrive(workflowId, stimulus),
    /** How long the server lets the engine read an earlier part of a publication back within one call. */
    earlierPublicationWaitMs: () => waitMs,
    /** From now on a page of a publication holds one batch and takes `ms` on the clock `now`, which only `pass` moves besides. */
    readSlowly: (ms: number) => { pageMs = ms; },
    pass: (ms: number) => { nowMs += ms; },
    now: () => nowMs,
    pagesRead: () => pages,
    /** From now on nothing that `asked` names is answered, by default nothing at all. With `isTaken` the engine does what it is asked all the same, and only its answer waits. */
    fallSilent: (asked: (name: string) => boolean = () => true, isTaken = false) => {
      const { promise, resolve } = Promise.withResolvers<void>();
      silent = { asked, isTaken, answered: promise, answer: resolve };
    },
    answerAgain: () => {
      silent?.answer();
      silent = null;
    },
    /** From now on every answer takes `ms` longer. */
    answerLate: (ms: number) => { lateMs = ms; },
    unanswered: () => unanswered,
    /** From now on the engine has no Workflow of any instance, as after the retention period of ended ones. */
    forget: () => { forgotten = true; },
    /** From now on the engine has no population, as when somebody ended its ingress and Temporal removed that; what else it held stays. */
    losePopulation: () => { lost = true; },
    /** From now on the engine has its population again, as when the server had asked in the wrong place. */
    findPopulation: () => { lost = false; },
  };
}

async function relationships(profile: string): Promise<readonly string[]> {
  return (JSON.parse(await readFile(repositoryFile(`profiles/${profile}/profile.json`), "utf8")) as Readonly<{ bpmn: Readonly<{ relationships: string[] }> }>).bpmn.relationships;
}

async function allocatePort(): Promise<number> {
  const server = createServer();
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  const address = server.address();
  assert.ok(address !== null && typeof address === "object");
  await new Promise<void>((resolve) => { server.close(() => { resolve(); }); });
  return address.port;
}
