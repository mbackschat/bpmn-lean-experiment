import assert from "node:assert/strict";
import { createServer } from "node:http";
import { setTimeout as delay } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { observationOf } from "@bpmn-lean/temporal-host/client";

import {
  DefinitionScheduleStatus,
  MessageStartPublicationStatus,
} from "@bpmn-lean/platform-contracts";
import type {
  DefinitionSchedule,
  DeployedDefinitionVersion,
  MessageStartPublication,
} from "@bpmn-lean/platform-contracts";
import {
  createPlatformServer,
  readPlatformServerConfig,
} from "@bpmn-lean/platform-server";
import type { PlatformServerRuntime } from "@bpmn-lean/platform-server";
import { replayHistory as replayHostHistory } from "@bpmn-lean/temporal-host/worker";

import { showcaseEngineDeploymentEnvironment } from "../../engine-deployment.ts";
import {
  ShowcaseWorker,
  noEffects,
  withDeadline,
} from "../src/host-worker.ts";
import type { TemporalEnvironment } from "../src/host-worker.ts";

/**
 * One open User Task wait of the canonical state observation. `metadata` is present exactly when the task's detail
 * carries an assignment or a form, which is what separates a policy-visible task from a metadata-free one.
 */
type OpenUserTask = Readonly<{
  id: Readonly<{
    processInstanceId: string;
    elementId: string;
    activation: number;
  }>;
  name: string | null;
  metadata?: Readonly<{
    candidateGroups: readonly string[];
    formFields: readonly Readonly<{ key: string; type: string }>[];
  }>;
}>;

/** The canonical state query of the host's process Workflow (`packages/temporal-host/src/protocol.ts`). */

import {
  getDefinitionSchedule,
  getMessageStartPublication,
} from "./http-support.ts";

export const taskQueue = "bpmn-m3-human-work";
export const operationDeadlineMs = 10_000;
/** Ends a wait for what never comes. How fast Temporal, its Worker and the platform are is not under test, so no wait ends after a number of looks. */
const giveUpAfterMs = 30_000;
export const temporalCacheDirectory = fileURLToPath(
  new URL("../../../.cache/temporal-cli/", import.meta.url),
);

export type { TemporalEnvironment };
type TemporalClient = TemporalEnvironment["client"];

export type TemporalWorkflowExecution = Readonly<{
  workflowId: string;
  runId: string;
}>;

export function startWorker(
  environment: TemporalEnvironment,
  identity: string,
): Promise<ShowcaseWorker> {
  return withDeadline(
    ShowcaseWorker.start(environment, { taskQueue, identity, effects: noEffects }),
    20_000,
    "M3 Human Work Worker startup",
  );
}

export async function startPlatform(
  origin: string,
  port: number,
  dataDirectory: string,
  temporalAddress: string,
  temporalNamespace: string,
  fakeActorGroups: readonly string[] = ["reviewers", "operators"],
): Promise<PlatformServerRuntime> {
  const runtime = await createPlatformServer({
    ...readPlatformServerConfig(showcaseEngineDeploymentEnvironment()),
    host: "127.0.0.1",
    port,
    publicOrigin: origin,
    dataDirectory,
    maxSourceBytes: 1024 * 1024,
    temporalAddress,
    temporalTls: null,
    temporalNamespace,
    temporalTaskQueue: taskQueue,
    temporalConnectTimeoutMs: 5_000,
    fakeActorId: "demo-user",
    fakeActorGroups,
    maxWorkProcesses: 10,
    maxWorkTasks: 20,
    // The schedule alone starts the occurrence.
    timerStartDefault: "held",
  });
  try {
    assert.equal(await runtime.listen(), origin);
    return runtime;
  } catch (error: unknown) {
    await runtime.close();
    throw error;
  }
}

export async function waitForStartedSchedule(
  origin: string,
  definition: DeployedDefinitionVersion,
  scheduleId: string,
): Promise<Extract<DefinitionSchedule, { status: "started" }>> {
  let latest: DefinitionSchedule | undefined;
  for (const endsAt = Date.now() + giveUpAfterMs; Date.now() < endsAt;) {
    latest = (await getDefinitionSchedule(origin, definition, scheduleId)).value;
    if (latest.status === DefinitionScheduleStatus.Started) return latest;
    await delay(25);
  }
  throw new Error(`definition Schedule did not start: ${JSON.stringify(latest)}`);
}

export async function waitForAcceptedPublication(
  origin: string,
  publicationId: string,
): Promise<Extract<MessageStartPublication, { status: "accepted" }>> {
  let latest: MessageStartPublication | undefined;
  for (const endsAt = Date.now() + giveUpAfterMs; Date.now() < endsAt;) {
    latest = (await getMessageStartPublication(origin, publicationId)).value;
    if (latest.status === MessageStartPublicationStatus.Accepted) return latest;
    await delay(25);
  }
  throw new Error(`Message Start publication was not accepted: ${JSON.stringify(latest)}`);
}

export async function listWorkflowExecutions(
  client: TemporalClient,
): Promise<readonly TemporalWorkflowExecution[]> {
  return await withDeadline(
    collectWorkflowExecutions(client),
    operationDeadlineMs,
    "M3 Human Work Workflow listing",
  );
}

/** The Workflow `workflowId` addresses, once it exists; a Timer Start's Process is addressed by its engine identity. */
export async function waitForWorkflow(
  client: TemporalClient,
  workflowId: string,
  label: string,
): Promise<TemporalWorkflowExecution> {
  for (const endsAt = Date.now() + giveUpAfterMs; Date.now() < endsAt;) {
    const found = (await listWorkflowExecutions(client)).find((execution) => execution.workflowId === workflowId);
    if (found !== undefined) return found;
    await delay(25);
  }
  throw new Error(`${label} did not create Workflow ${workflowId}`);
}

export async function waitForOnlyNewWorkflow(
  client: TemporalClient,
  before: readonly TemporalWorkflowExecution[],
  label: string,
): Promise<TemporalWorkflowExecution> {
  const previous = new Set(before.map(({ workflowId }) => workflowId));
  let latest: readonly TemporalWorkflowExecution[] = [];
  for (const endsAt = Date.now() + giveUpAfterMs; Date.now() < endsAt;) {
    latest = await listWorkflowExecutions(client);
    const added = latest.filter(({ workflowId }) => !previous.has(workflowId));
    if (added.length === 1) return added[0]!;
    assert.ok(added.length < 2, `${label} must create exactly one Workflow`);
    await delay(25);
  }
  throw new Error(`${label} did not create exactly one Workflow: ${JSON.stringify(latest)}`);
}

export async function waitForOneOpenTask(
  client: TemporalClient,
  execution: TemporalWorkflowExecution,
  expectedName: string,
): Promise<OpenUserTask> {
  const handle = client.workflow.getHandle(
    execution.workflowId,
    execution.runId,
  );
  let latest: readonly OpenUserTask[] = [];
  for (const endsAt = Date.now() + giveUpAfterMs; Date.now() < endsAt;) {
    try {
      latest = openUserTasks(await withDeadline(
        observationOf(handle),
        operationDeadlineMs,
        `${expectedName} state observation Query`,
      ));
      if (latest.length === 1 && latest[0]?.name === expectedName) return latest[0];
    } catch {
      // Visibility can expose a start before its first Workflow task is queryable.
    }
    await delay(25);
  }
  throw new Error(`${expectedName} did not become open: ${JSON.stringify(latest)}`);
}

export async function allocatePort(): Promise<number> {
  const server = createServer();
  await new Promise<void>((resolve, reject) => {
    server.once("error", reject);
    server.listen(0, "127.0.0.1", () => {
      server.off("error", reject);
      resolve();
    });
  });
  const address = server.address();
  if (address === null || typeof address === "string") {
    throw new Error("ephemeral listener did not expose a TCP address");
  }
  await new Promise<void>((resolve, reject) => {
    server.close((error) => error === undefined ? resolve() : reject(error));
  });
  return address.port;
}

export async function replayHistory(history: unknown, workflowId: string): Promise<void> {
  await withDeadline(
    replayHostHistory(history, workflowId),
    30_000,
    "M3 Human Work history replay",
  );
}

/** The open User Task waits of a canonical state observation (`canonical-result.schema.json#/$defs/state`). */
function openUserTasks(observation: unknown): readonly OpenUserTask[] {
  const state = observation as Readonly<{ openWaits?: readonly Readonly<{ id: OpenUserTask["id"]; detail: Record<string, unknown> }>[] }>;
  return (state.openWaits ?? []).filter(({ detail }) => detail.kind === "userTask").map(({ id, detail }) => {
    const candidateGroups = detail.candidateGroups as readonly string[];
    const formFields = detail.formFields as readonly Readonly<{ key: string; type: string }>[];
    const name = detail.name as string | null;
    const assigned = detail.assignee !== null || (detail.candidateUsers as readonly string[]).length > 0 ||
      candidateGroups.length > 0;
    return assigned || detail.formKey !== null || formFields.length > 0
      ? { id, name, metadata: { candidateGroups, formFields } }
      : { id, name };
  });
}

async function collectWorkflowExecutions(
  client: TemporalClient,
): Promise<TemporalWorkflowExecution[]> {
  const executions: TemporalWorkflowExecution[] = [];
  for await (const execution of client.workflow.list()) {
    executions.push({ workflowId: execution.workflowId, runId: execution.runId });
  }
  return executions.sort((left, right) =>
    left.workflowId < right.workflowId ? -1 : left.workflowId > right.workflowId ? 1 : 0);
}
