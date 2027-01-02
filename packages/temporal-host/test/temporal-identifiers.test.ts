/**
 * The Temporal identifiers the population Activities derive stay within the server's identifier limit whatever the
 * identifiers they derive from, and a permanent service refusal fails the Activity for good instead of riding its
 * transport retry. Temporal refuses an Update ID, Workflow ID or Activity ID longer than `limit.maxIDLength` with
 * INVALID_ARGUMENT (default 1,000, [dynamic configuration](https://docs.temporal.io/references/dynamic-configuration);
 * the pinned CLI v1.8.1 embeds Server 1.31.2, whose frontend answers "UpdateId length exceeds limit."), which no retry
 * cures (Verify 43494317413: a delivery's Update ID made from a 20,000-character command identifier retried for good).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure } from "@temporalio/activity";
import { ServiceError, type Client } from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { PopulationActivities } from "../src/population-contract.ts";
import { openShards } from "./fixtures/population-requests.ts";
import { overQueryService } from "./fixtures/query-service.ts";

const { createPopulationActivities } = await import(new URL("../dist/population-activities.js", import.meta.url).href) as
  typeof import("../src/population-activities.ts");
const { canonicalJson } = await import(new URL("../dist/canonical-json.js", import.meta.url).href) as
  typeof import("../src/canonical-json.ts");
const { chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");

/** The test's oracle: the server's default identifier limit, in bytes. */
const temporalIdLimit = 1_000;
/** The gRPC status INVALID_ARGUMENT ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)). */
const invalidArgument = 3;
const unavailable = 14;

/** An identifier at the stimulus bound, the longest a caller's command identifier can be. */
const longest = "x".repeat(chainCapacity.stimulusBytes);

/** The service refusal the Worker's native connection raises, wrapped as the client wraps it. */
function refusal(code: number): ServiceError {
  const cause = Object.assign(new Error("UpdateId length exceeds limit."), { code, details: "UpdateId length exceeds limit.", metadata: { get: () => [] } });
  return new ServiceError("Workflow Update failed", { cause });
}

/**
 * A Temporal client that records every identifier a call names (a handle's Workflow ID, an Update ID, a started
 * Workflow's ID) and answers every service call with `failure`, the service itself with the failure the client wraps.
 */
function recordingClient(failure: ServiceError): { readonly client: Client; readonly identifiers: string[] } {
  const identifiers: string[] = [];
  const named = (value: unknown): void => {
    if (typeof value === "string") identifiers.push(value);
  };
  const handle = (workflowId: unknown) => {
    named(workflowId);
    return {
      executeUpdate: async (_update: unknown, options?: { readonly updateId?: string }) => { named(options?.updateId); throw failure; },
      signal: async () => { throw failure; },
      query: async () => { throw failure; },
      describe: async () => { throw failure; },
    };
  };
  const workflow = overQueryService({
    getHandle: handle,
    start: async (_type: unknown, options: { readonly workflowId: string }) => { named(options.workflowId); throw failure; },
    executeUpdateWithStart: async (_update: unknown, options: { readonly updateId?: string; readonly startWorkflowOperation: { readonly options: { readonly workflowId: string } } }) => {
      named(options.updateId);
      named(options.startWorkflowOperation.options.workflowId);
      throw failure;
    },
  }, async ({ workflowId }) => { named(workflowId); throw failure; });
  const workflowService = {
    getWorkflowExecutionHistory: async ({ execution }: { readonly execution: { readonly workflowId: string } }) => { named(execution.workflowId); throw failure.cause; },
  };
  return { client: { withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
    withDeadline: <R>(_until: number, fn: () => Promise<R>): Promise<R> => fn(), workflow, workflowService, options: { namespace: "default" } } as unknown as Client, identifiers };
}

const requests: { readonly [Name in keyof PopulationActivities]: Parameters<PopulationActivities[Name]>[0] } = {
  judgeProgram: { program: {} },
  askReceivers: { population: longest, action: { kind: "scanMessage", lookup: { kind: "signal", address: {} }, publication: {} }, from: null, openShards, silent: [] } as never,
  readSnapshot: { population: longest, action: { kind: "scanSnapshot", lookup: { kind: "signal", address: {} }, deployments: [1], address: {},
    variables: [], emitter: null, reach: 0 }, from: null, want: 1, openShards } as never,
  findFirstReceiver: { population: longest, deployments: [1], signals: [{ lookup: { kind: "signal", address: {} }, address: {}, variables: [], emitter: null }], openShards } as never,
  deliverInOrder: { workflowId: "chain", deliveryId: canonicalJson(["populationDelivery", "command", longest, 1]), delivery: {} } as never,
  startPopulation: { population: longest, config: {}, deploymentId: 1, instanceId: longest, request: {} } as never,
  readPopulationIntents: { workflowId: "chain", revision: 1 },
  settlePopulationEmit: { workflowId: "chain", revision: 1 },
  registerPopulation: { population: longest, registration: { workflowId: "chain", processInstanceId: longest, deploymentId: 1, revision: 1,
    addresses: { strings: [], body: [] } }, reach: longest, populationStart: null },
  refuseRegistration: { workflowId: "chain", refusal: { revision: 1, code: "host.population.registryShardFull" } },
  offerEmit: { population: longest, reference: { workflowId: "chain", revision: 1, commandId: longest, count: 1, digest: "" }, behind: null, handedBack: null, told: null } as never,
  wakePopulationEmit: { workflowId: "chain", wake: { run: "run", revisions: [1] } },
  startDeployment: { population: longest, deploymentId: 1, label: null, program: {}, summary: null },
  fireTimerStart: { population: longest, config: {}, deploymentId: 1, startEvent: longest, dueMs: 0, commandId: longest } as never,
  readCommandRecord: { population: longest, commandId: longest },
  writeCommandRecord: { population: longest, record: { digest: "d", answer: { commandId: longest, ordinal: 1, atMs: 0, resolution: null, chain: null } } },
  readTimerStart: { population: longest, config: {}, deploymentId: 1, startEvent: longest, dueMs: 0, commandId: longest, reads: 1 } as never,
  lookForTimerDate: { population: longest, deploymentId: 1, startEvent: longest, look: { afterMs: null, leftOut: [] } },
  askForTimerDate: { population: longest, config: {}, deploymentId: 1, startEvent: longest, dueMs: 0, commandId: longest } as never,
  readTimerDate: { population: longest, config: {}, deploymentId: 1, startEvent: longest, dueMs: 0, commandId: longest, reads: 1 } as never,
  startShard: { population: longest, kind: "keys", shard: 1_023 },
  openShard: { population: longest, kind: "keys", shard: 1_023, firstRunId: "first" },
  findShard: { population: longest, kind: "keys", shard: 1_023 },
  registerAtShard: { population: longest, shard: 255, registration: { workflowId: longest }, admitsNew: true, keyRoom: 65_536 } as never,
  findDeploymentRequest: { population: longest, deploymentRequestId: longest },
  readDeployment: { population: longest, deploymentId: 1 },
  readShardRecords: { population: longest, shard: 1_023, ask: { keys: [longest], names: [] } },
  readNewestVersions: { population: longest, keys: [longest] },
  measureKeyShard: { population: longest, shard: 1_023, writes: { ordinal: 4_096, records: { keys: [], names: [] }, requests: [] } },
  writeShardRecords: { population: longest, shard: 1_023, writes: { ordinal: 4_096, records: { keys: [], names: [] },
    requests: [{ deploymentRequestId: longest, digest: longest, answer: { refused: "x" } }] } },
};

/** The Activities whose first call is a Query of the SDK's own client, for a shard that runs. */
const asksOpenShard: ReadonlySet<string> = new Set(["askReceivers", "readSnapshot", "findFirstReceiver", "findShard", "findDeploymentRequest", "readShardRecords", "readNewestVersions", "measureKeyShard"]);

/** The name of the client's own failure, which an Activity that names the silent Workflow repeats as the cause of its own; Temporal repeats either. */
function asTheClientSays(failure: unknown): string {
  const own = failure instanceof ApplicationFailure && failure.type === "NoAnswer" && !failure.nonRetryable ? failure.cause : failure;
  return own instanceof Error ? own.name : String(own);
}

async function outcome(name: keyof PopulationActivities, client: Client): Promise<unknown> {
  const environment = new MockActivityEnvironment(undefined, { client });
  const activity = createPopulationActivities()[name] as (request: unknown) => Promise<unknown>;
  return environment.run(activity, requests[name]).then(() => "completed", (error: unknown) => error);
}

for (const name of Object.keys(requests) as (keyof PopulationActivities)[]) {
  test(`${name} names only Temporal identifiers within the server's limit, from identifiers at the stimulus bound`, async () => {
    const { client, identifiers } = recordingClient(refusal(unavailable));
    await outcome(name, client);
    for (const identifier of identifiers) {
      assert.ok(Buffer.byteLength(identifier) <= temporalIdLimit, `${name} named a ${String(Buffer.byteLength(identifier))}-byte identifier`);
    }
  });

  // It asks no service.
  if (name === "judgeProgram") continue;
  test(`${name} tells an INVALID_ARGUMENT apart for the options of its Workflow, and leaves any other service failure to its transport retry`, async () => {
    const permanent = await outcome(name, recordingClient(refusal(invalidArgument)).client);
    // The SDK's client calls it a failed Query, which says nothing of the request, so Temporal repeats it.
    if (asksOpenShard.has(name)) return assert.equal(asTheClientSays(permanent), "QueryNotRegisteredError", `${name} answered ${String(permanent)}`);
    assert.ok(permanent instanceof ApplicationFailure, `${name} answered ${String(permanent)}`);
    assert.deepEqual([permanent.type, permanent.nonRetryable], ["TemporalInvalidArgument", false]);
    const transient = await outcome(name, recordingClient(refusal(unavailable)).client);
    assert.equal(asTheClientSays(transient), "ServiceError", `${name} answered ${String(transient)}`);
  });
}
