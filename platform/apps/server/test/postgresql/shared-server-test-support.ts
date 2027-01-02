import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { createServer } from "node:http";

import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";
import {
  DefinitionCompilationStatus,
  DefinitionRegistrationStatus,
  DefinitionScheduleHostPhase,
  DefinitionStartDescriptionStatus,
  DefinitionStartReadinessStatus,
  DefinitionStartStatus,
} from "@bpmn-lean/platform-engine-gateway";
import type {
  BpmnEngineGatewayRuntime,
  DefinitionTimerHost,
} from "@bpmn-lean/platform-engine-gateway";
import {
  createPlatformServer,
  createSharedPlatformServer,
  PlatformStorageMode,
} from "@bpmn-lean/platform-server";

import type { GatewaySettings } from "../../src/gateway-settings.ts";

export const sharedDefinitionProcessId = "Process_ExpenseExceptionReview";
export const sharedDefinitionProfile =
  "bpmn-2.0.2";
export const sharedTimerStartCapability = Object.freeze({
  startEventId: "Timer_Start",
  durationMs: 60_000,
});
/** The one occurrence the fake engine lists for the Timer start, an hour after the module loads. */
export const sharedTimerOccurrence = new Date(Math.ceil((Date.now() + 3_600_000) / 1_000) * 1_000 + 250).toISOString();
const sharedPopulationStartedMs = Date.now();
/** The engine's identity of the instance that occurrence would start; the platform only stores it. */
export const sharedTimerInstanceId = "timer:shared-timer-occurrence";
export const sharedMessageStartCapability = Object.freeze({
  startEventId: "Message_Start",
  channel: Object.freeze({
    kind: "operationMessage" as const,
    interfaceId: "Shared_Interface",
    interfaceOperationId: "Shared_Start",
    messageId: "Shared_Message",
  }),
});

export type CrossReplicaEngineEvidence = Readonly<{
  exactSource: Uint8Array;
  sourceSha256: string;
  sourceDigests: string[];
  operations: string[];
  tasks: Map<string, PublicWorkTask["task"]>;
  taskFor(processInstanceId: string): PublicWorkTask["task"];
}>;

export function createCrossReplicaEngineEvidence(
  sourceBytes: Uint8Array,
): CrossReplicaEngineEvidence {
  const exactSource = sourceBytes.slice();
  const tasks = new Map<string, PublicWorkTask["task"]>();
  return {
    exactSource,
    sourceSha256: sha256(exactSource),
    sourceDigests: [],
    operations: [],
    tasks,
    taskFor: (processInstanceId) => {
      const task = tasks.get(processInstanceId);
      if (task === undefined) {
        throw new Error(`no retained test task for ${processInstanceId}`);
      }
      return structuredClone(task);
    },
  };
}

/** A part of the engine that answers the calls of `known` alone. */
export function engineAnswering(known: object = {}): object {
  return new Proxy(known, {
    get: (target, property) => Reflect.get(target, property) ?? (async () => {
      throw new Error(`unexpected Product 1 call ${String(property)}`);
    }),
  });
}

export function createCrossReplicaEngineRuntime(
  evidence: CrossReplicaEngineEvidence,
  replica: "first" | "second",
): BpmnEngineGatewayRuntime {
  const source = (
    operation: string,
    request: Readonly<{
      bytes: Uint8Array;
      sourceId?: string;
      definition?: Readonly<{ source: Readonly<{ id: string }> }>;
    }>,
  ) => captureSource(evidence, replica, operation, request);
  return {
    // Both replicas serve the one population the shared configuration's Task Queue names, so a publication accepted by
    // either derives the same process-instance Workflow ID.
    population: "bpmn-semantic",
    gateway: {
      compileDefinition: async (request: Readonly<{
        bytes: Uint8Array;
        sourceId: string;
        semanticProfile: string;
      }>) => ({
        status: DefinitionCompilationStatus.Accepted,
        source: source("compile", request),
        diagnostics: [],
        notices: [],
        historyDays: { kind: "none" },
        timerStartSchedule: null,
        userTasks: [],
        resources: [],
        definition: {
          processId: sharedDefinitionProcessId,
          semanticProfile: request.semanticProfile,
          sourceOverlay: null,
        },
        startCapabilities: capabilities(),
      }),
      registeredVersions: async () => ({ versions: [], unreadable: [] }),
      recordedVersion: async () => null,
      // A deploy registers the version with the engine's population before it answers (DefinitionDeploymentService).
      registerDefinitionVersion: async (request: Readonly<{
        bytes: Uint8Array;
        sourceId: string;
        expectedSha256: string;
        semanticProfile: string;
        expectedProcessId: string;
        version: number;
        sourceOverlay: null;
      }>) => {
        source("register", request);
        assert.equal(request.expectedSha256, evidence.sourceSha256);
        assert.equal(request.expectedProcessId, sharedDefinitionProcessId);
        assert.equal(request.semanticProfile, sharedDefinitionProfile);
        assert.equal(request.version, 1);
        assert.equal(request.sourceOverlay, null);
        return { status: DefinitionRegistrationStatus.Registered, registered: { numbers: [], calls: [] } };
      },
      prepareDefinitionVersion: async (request: Readonly<{
        bytes: Uint8Array;
        sourceId: string;
        semanticProfile: string;
        processInstanceId: string;
      }>) => ({
        status: DefinitionStartStatus.Admitted,
        source: source("direct-prepare", request),
        definition: {
          processId: sharedDefinitionProcessId,
          semanticProfile: request.semanticProfile,
          sourceOverlay: null,
        },
        processInstanceId: request.processInstanceId,
        locator: `shared:${request.processInstanceId}`,
        intent: directIntent,
        deployment: { population: "test-population", deploymentId: 1, deploymentRequestId: "test-registration", programSha256: "0".repeat(64) },
      }),
      readyDefinitionVersionStart: async (request: Readonly<{
        bytes: Uint8Array;
        sourceId: string;
        semanticProfile: string;
        processInstanceId: string;
        expectedIntent: typeof directIntent;
      }>) => ({
        status: DefinitionStartReadinessStatus.Ready,
        send: async () => {
          source("direct-start", request);
          assert.deepEqual(request.expectedIntent, directIntent);
          evidence.tasks.set(
            request.processInstanceId,
            sharedWorkTask(request.processInstanceId),
          );
          return {
            status: DefinitionStartStatus.Started,
            source: sourceIdentity(evidence, request.sourceId),
            definition: {
              processId: sharedDefinitionProcessId,
              semanticProfile: request.semanticProfile,
              sourceOverlay: null,
            },
            processInstanceId: request.processInstanceId,
          };
        },
      }),
      describeDefinitionVersionStart: async () => ({
        status: DefinitionStartDescriptionStatus.Matching,
      }),
      startDefinitionVersion: async () => {
        throw new Error("shared definition start must use the prepared boundary");
      },
    },
    scheduleHost: {
      validateDefinition: async (request: Readonly<{
        bytes: Uint8Array;
        sourceId: string;
        semanticProfile: string;
      }>) => ({
        status: "accepted",
        source: source("schedule-validate", request),
        processId: sharedDefinitionProcessId,
        semanticProfile: request.semanticProfile,
        sourceOverlay: null,
        startCapabilities: capabilities(),
      }),
      occurrences: async (request: SourceBoundRequest & Readonly<{ from: string; limit: number }>) => {
        source("schedule-occurrences", request);
        return {
          kind: "listed" as const,
          occurrences: Date.parse(sharedTimerOccurrence) < Date.parse(request.from) || request.limit < 1
            ? []
            : [{ dueAt: sharedTimerOccurrence, processInstanceId: sharedTimerInstanceId }],
        };
      },
      createOrCompare: async (request: SourceBoundRequest) => {
        source("schedule-create", request);
        return { phase: DefinitionScheduleHostPhase.Pending, paused: false };
      },
      inspect: async (request: SourceBoundRequest) => {
        source("schedule-inspect", request);
        return { phase: DefinitionScheduleHostPhase.Pending, paused: false };
      },
      pause: async () => {
        throw new Error("shared Schedule witness does not cancel");
      },
      hold: async () => {
        throw new Error("shared Schedule witness does not cancel");
      },
      delete: async () => {
        throw new Error("shared Schedule witness does not reach cleanup");
      },
    },
    // The population has no timer of the version yet, so the first order begins it.
    timerStarts: {
      read: async () => ({ kind: "missing" }),
      order: async (_definition, startEventId, order) => {
        evidence.operations.push(`${replica}:timer-order`);
        assert.deepEqual([startEventId, order], [sharedTimerStartCapability.startEventId, { state: "active", revision: 0 }]);
        return {
          kind: "known",
          timer: {
            state: order.state, revision: 1, nextDueAt: sharedTimerOccurrence, startingDueAt: null, lastStart: null, notMade: [], stoppedBy: null,
          },
        };
      },
    } satisfies DefinitionTimerHost,
    messageStartHost: {
      prepare: async (request: SourceBoundRequest) => {
        source("message-prepare", request);
        return { status: "admitted", intent: messageIntent };
      },
      ready: async (request: SourceBoundRequest & Readonly<{
        expectedIntent: typeof messageIntent;
      }>) => ({
        status: "ready",
        send: async () => {
          source("message-start", request);
          assert.deepEqual(request.expectedIntent, messageIntent);
          return { status: "started" };
        },
      }),
      describe: async () => ({ status: "matching" }),
    },
    processWork: {
      canonicalLocator: (processInstanceId: string) => `shared:${processInstanceId}`,
      readWorkDetail: async (request: Readonly<{
        hostingProcessInstanceId: string;
        taskId: PublicWorkTask["task"]["id"];
      }>) => {
        evidence.operations.push(`${replica}:work-detail`);
        const task = evidence.taskFor(request.hostingProcessInstanceId);
        assert.deepEqual(request.taskId, task.id);
        return {
          status: "found",
          detail: { task, inputVariables: [] },
        };
      },
      observeOpenWork: async () => {
        throw new Error("API requests must not perform Work fleet observation");
      },
      completeWork: async () => {
        throw new Error("shared definition witness does not complete Work");
      },
    },
    processOperations: engineAnswering({
      sighting: async () => ({ kind: "running", firstRunId: "shared-population", runStartedMs: sharedPopulationStartedMs, historyLength: 1 }),
    }),
    processExecution: engineAnswering(),
    processFlowNodeOccurrences: engineAnswering(),
    ensureConnected: async () => undefined,
    close: async () => undefined,
  } as unknown as BpmnEngineGatewayRuntime;
}

function captureSource(
  evidence: CrossReplicaEngineEvidence,
  replica: string,
  operation: string,
  request: Readonly<{
    bytes: Uint8Array;
    sourceId?: string;
    definition?: Readonly<{ source: Readonly<{ id: string }> }>;
  }>,
) {
  assert.deepEqual(request.bytes, evidence.exactSource);
  const digest = sha256(request.bytes);
  assert.equal(digest, evidence.sourceSha256);
  evidence.operations.push(`${replica}:${operation}`);
  evidence.sourceDigests.push(digest);
  return sourceIdentity(
    evidence,
    request.sourceId ?? request.definition?.source.id ?? "shared-definition.bpmn",
  );
}

function sourceIdentity(evidence: CrossReplicaEngineEvidence, sourceId: string) {
  return {
    kind: "bpmnSource" as const,
    id: sourceId,
    sha256: evidence.sourceSha256,
    byteLength: evidence.exactSource.byteLength,
    declaredEncoding: null,
    decodedAs: "UTF-8" as const,
  };
}

function capabilities() {
  return {
    messageStarts: [{
      ...sharedMessageStartCapability,
      channel: { ...sharedMessageStartCapability.channel },
    }],
    timerStarts: [{ ...sharedTimerStartCapability }],
  };
}

function sharedWorkTask(processInstanceId: string): PublicWorkTask["task"] {
  return {
    id: {
      processInstanceId,
      elementId: "ReviewException",
      activation: 1,
    },
    name: "Review exception",
    state: "active",
    metadata: {
      assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
    },
  };
}

function sha256(bytes: Uint8Array): string {
  return createHash("sha256").update(bytes).digest("hex");
}

const directIntent = Object.freeze({
  protocol: "bpmn-direct-start-v1",
  intentSha256: "d".repeat(64),
});

const messageIntent = Object.freeze({
  protocol: "bpmn-message-start-v1",
  intentSha256: "e".repeat(64),
});

type SourceBoundRequest = Readonly<{
  bytes: Uint8Array;
  definition: Readonly<{ source: Readonly<{ id: string }> }>;
}>;

/** One shared API server over the real database; `reports` takes whatever it answered for or behind although something failed. */
export async function createSharedReplica({ connectionString, engine, reports, actorId = "demo-user", gateway = null }: Readonly<{
  connectionString: string;
  engine: BpmnEngineGatewayRuntime;
  reports: unknown[];
  actorId?: string;
  /** What tells who sends a request, in the place of `actorId`. */
  gateway?: GatewaySettings | null;
}>) {
  const port = await allocatePort();
  const config = {
    storageMode: PlatformStorageMode.Shared,
    postgresqlRuntimeUrl: connectionString,
    projectionMaxAgeMs: 30_000,
    host: "127.0.0.1",
    port,
    publicOrigin: `http://127.0.0.1:${port}`,
    dataDirectory: ".data/ignored-shared-test",
    maxSourceBytes: 1024 * 1024,
    temporalAddress: "127.0.0.1:7233",
    temporalTls: null,
    temporalNamespace: "default",
    temporalTaskQueue: "bpmn-semantic",
    temporalConnectTimeoutMs: 5_000,
    engineDeployment: { profiles: {}, servedRequirements: { timers: true, messages: true, effects: true, userTasks: true, calls: true } },
    fakeActorId: actorId,
    fakeActorGroups: ["reviewers", "operators"],
    operationsGroupId: "operators",
    maxWorkProcesses: 100,
    maxWorkTasks: 500,
    gateway,
  } as const;
  return await createPlatformServer(config, {
    createSharedServer: async (validated) => await createSharedPlatformServer(
      validated,
      {
        createEngineRuntime: () => engine,
        reportInternalFailure: (report) => { reports.push(report); },
        reportServiceFailure: (family, error) => { reports.push([family, error]); },
      },
    ),
  });
}

export async function requestJson(
  origin: string,
  path: string,
  expectedStatus: number,
  init: RequestInit = {},
): Promise<unknown> {
  const response = await fetch(`${origin}${path}`, {
    ...init,
    signal: AbortSignal.timeout(2_000),
  });
  const text = await response.text();
  assert.equal(response.status, expectedStatus, `${init.method ?? "GET"} ${path} answered ${response.status}: ${text}`);
  return JSON.parse(text);
}

async function allocatePort(): Promise<number> {
  const server = createServer();
  await new Promise<void>((resolve, reject) => {
    server.once("error", reject);
    server.listen(0, "127.0.0.1", resolve);
  });
  const address = server.address();
  if (address === null || typeof address === "string") {
    throw new Error("temporary server did not receive a TCP port");
  }
  await new Promise<void>((resolve, reject) => {
    server.close((error) => error === undefined ? resolve() : reject(error));
  });
  return address.port;
}
