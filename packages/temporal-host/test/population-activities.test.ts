/**
 * The population Activities' cancellation contract: their Temporal calls wait for Workflow tasks a draining Worker no
 * longer polls, so each settles when the Worker cancels it instead of holding the Worker's drain open.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { CancelledFailure } from "@temporalio/activity";
import type { Client } from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { PopulationActivities } from "../src/population-contract.ts";

const { createPopulationActivities } = await import(new URL("../dist/population-activities.js", import.meta.url).href) as
  typeof import("../src/population-activities.ts");

/**
 * A Temporal client whose every service call stays unanswered, as one does while no Worker takes a Workflow task. Like
 * the Worker's native connection (`@temporalio/worker` 1.21.0 `NativeConnection.sendRequest`), it ignores the abort
 * signal the Worker scopes each Activity's calls under.
 */
function unansweredClient(): Client {
  const unanswered: object = new Proxy(function unansweredCall() {}, {
    get: (_target, property) => property === "then" ? (): void => undefined : unanswered,
    apply: () => unanswered,
  });
  return {
    withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
    workflow: unanswered,
  } as unknown as Client;
}

const requests: { readonly [Name in keyof PopulationActivities]: Parameters<PopulationActivities[Name]>[0] } = {
  scanPopulation: { population: "p", action: { kind: "scanConditionalStarts", deployments: [1], capped: true }, from: null } as never,
  scanLeastSignal: { population: "p", action: { kind: "scanSignal", lookup: { kind: "signal", address: {} }, deployments: [1], address: {},
    variables: [], emitter: null, capped: false }, from: null } as never,
  deliverPopulation: { workflowId: "chain", deliveryId: "delivery", delivery: {} } as never,
  startPopulation: { population: "p", config: {}, deploymentId: 1, instanceId: "instance", request: {} } as never,
  readPopulationIntents: { workflowId: "chain", commandId: "command" },
  settlePopulationEmit: { workflowId: "chain", commandId: "command" },
  registerPopulation: { population: "p", registration: { workflowId: "chain", processInstanceId: "i", deploymentId: 1, revision: 1,
    addresses: { strings: [], body: [] } } },
  emitPopulation: { population: "p", reference: {}, handedBack: null } as never,
  wakePopulationEmit: { workflowId: "chain", wake: { run: "run", commandIds: ["command"] } },
  startDeployment: { population: "p", deploymentId: 1, program: {}, summary: null },
  fireTimerStart: { population: "p", config: {}, deploymentId: 1, startEvent: "Start", dueMs: 0, commandId: "firing" } as never,
  registerInShard: { population: "p", registration: { workflowId: "chain" }, admitsNew: true, keyRoom: 0 } as never,
  readDeploymentRequest: { population: "p", deploymentRequestId: "request" },
  readDeployment: { population: "p", deploymentId: 1 },
  readKeyShard: { population: "p", shard: 0, ask: { keys: ["k"], names: [] } },
  keyShardRoom: { population: "p", shard: 0, writes: { ordinal: 4_096, records: { keys: [], names: [] }, requests: [] } },
  writeKeyShard: { population: "p", shard: 0, writes: { ordinal: 4_096, records: { keys: [], names: [] },
    requests: [{ deploymentRequestId: "request", digest: "d", answer: { refused: "x" } }] } },
};

/** The test's oracle bound on "settles": an Activity that ignores cancellation never does. */
const settleWithinMs = 1_000;

for (const name of Object.keys(requests) as (keyof PopulationActivities)[]) {
  test(`${name} settles as cancelled when its Worker cancels it while its Temporal call is unanswered`, async () => {
    const environment = new MockActivityEnvironment(undefined, { client: unansweredClient() });
    const activity = createPopulationActivities()[name] as (request: unknown) => Promise<unknown>;
    const running = environment.run(activity, requests[name]);
    await new Promise((resolve) => setImmediate(resolve));
    environment.cancel();
    let timer: NodeJS.Timeout | undefined;
    const outcome = await Promise.race([
      running.then(() => "completed", (error: unknown) => error),
      new Promise((resolve) => { timer = setTimeout(() => resolve("unsettled"), settleWithinMs); }),
    ]);
    clearTimeout(timer);
    assert.ok(outcome instanceof CancelledFailure, `${name} answered ${String(outcome)}`);
  });
}

/** A client that records each Update ID a call names and answers `answer`. */
function updateIdClient(answer: unknown): { readonly client: Client; readonly updateIds: (string | undefined)[] } {
  const updateIds: (string | undefined)[] = [];
  const workflow = {
    getHandle: () => ({
      executeUpdate: async (_update: unknown, options?: { readonly updateId?: string }) => { updateIds.push(options?.updateId); return answer; },
    }),
    executeUpdateWithStart: async (_update: unknown, options: { readonly updateId?: string }) => { updateIds.push(options.updateId); return answer; },
  };
  return { client: { withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(), workflow } as unknown as Client, updateIds };
}

// A registration whose first attempt's Update the server took late would otherwise apply after its chain's next
// registration: after a removal it put a ghost entry back. One Update ID per registration makes a retry wait on the first
// attempt's Update, so a chain registers again only once its registration applied, at the ingress and at the shard.
test("a registration names the same Update ID at the ingress and at its shard on every attempt, and a later revision another", async () => {
  const registration = (revision: number) => ({ workflowId: "chain", processInstanceId: "I", deploymentId: 1, revision, addresses: [] });
  const ids = async (revision: number) => {
    const ingress = updateIdClient(null);
    const shard = updateIdClient({ count: 0, keys: 0, version: 1, refused: null });
    const activities = createPopulationActivities();
    for (let attempt = 0; attempt < 2; attempt += 1) {
      await new MockActivityEnvironment(undefined, { client: ingress.client })
        .run(activities.registerPopulation, { population: "p", registration: { ...registration(revision), addresses: { strings: [], body: [] } } });
      await new MockActivityEnvironment(undefined, { client: shard.client })
        .run(activities.registerInShard, { population: "p", registration: registration(revision), admitsNew: true, keyRoom: 0 });
    }
    return [...ingress.updateIds, ...shard.updateIds];
  };
  const first = await ids(1);
  assert.ok(first.every((id) => typeof id === "string" && id === first[0]), JSON.stringify(first));
  const later = await ids(2);
  assert.notEqual(later[0], first[0]);
});
