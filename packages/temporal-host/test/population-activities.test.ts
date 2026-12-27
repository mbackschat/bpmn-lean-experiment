/**
 * The population Activities' cancellation contract: their Temporal calls wait for Workflow tasks a draining Worker no
 * longer polls, so each settles when the Worker cancels it instead of holding the Worker's drain open.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { CancelledFailure } from "@temporalio/activity";
import {
  ApplicationFailure, QueryNotRegisteredError, QueryRejectedError, ServiceError, WorkflowExecutionAlreadyStartedError, WorkflowNotFoundError, WorkflowUpdateFailedError,
  defaultPayloadConverter, type Client,
} from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { PopulationActivities } from "../src/population-contract.ts";
import { overQueryService, type QueryAnswer, type ServedQuery } from "./fixtures/query-service.ts";

const { createPopulationActivities } = await import(new URL("../dist/population-activities.js", import.meta.url).href) as
  typeof import("../src/population-activities.ts");
const { textPage } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");
const { deliveryUpdateId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");

/**
 * A Temporal client whose every service call stays unanswered, as one does while no Worker takes a Workflow task. Like
 * the Worker's native connection (`@temporalio/worker` 1.27.0 `NativeConnection.sendRequest`), it ignores the abort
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
    workflowService: unanswered,
    options: { namespace: "default" },
  } as unknown as Client;
}

const requests: { readonly [Name in keyof PopulationActivities]: Parameters<PopulationActivities[Name]>[0] } = {
  scanPopulation: { population: "p", action: { kind: "scanConditionalStarts", deployments: [1] }, from: null } as never,
  scanSnapshot: { population: "p", action: { kind: "scanSnapshot", lookup: { kind: "signal", address: {} }, deployments: [1], address: {},
    variables: [], emitter: null, reach: 0 }, from: null, want: 1 } as never,
  firstReceiver: { population: "p", deployments: [1], signals: [{ lookup: { kind: "signal", address: {} }, address: {}, variables: [], emitter: null }] } as never,
  deliverPopulation: { reach: "present", workflowId: "chain", deliveryId: "delivery", delivery: {} } as never,
  startPopulation: { reach: "present", population: "p", config: {}, deploymentId: 1, instanceId: "instance", request: {} } as never,
  readPopulationIntents: { workflowId: "chain", revision: 1 },
  settlePopulationEmit: { workflowId: "chain", revision: 1 },
  registerPopulation: { population: "p", registration: { workflowId: "chain", processInstanceId: "i", deploymentId: 1, revision: 1,
    addresses: { strings: [], body: [] } }, reach: "present", populationStart: null },
  refuseRegistration: { workflowId: "chain", refusal: { revision: 1, code: "host.population.registryShardFull" } },
  emitPopulation: { population: "p", reference: {}, handedBack: null, told: null } as never,
  wakePopulationEmit: { workflowId: "chain", wake: { run: "run", revisions: [1] } },
  startDeployment: { population: "p", deploymentId: 1, program: {}, summary: null },
  fireTimerStart: { population: "p", config: {}, deploymentId: 1, startEvent: "Start", dueMs: 0, commandId: "firing" } as never,
  readCommandRecord: { population: "p", commandId: "command" },
  writeCommandRecord: { population: "p", record: { digest: "d", answer: { commandId: "command", ordinal: 1, atMs: 0, resolution: null, chain: null } } },
  readTimerStart: { population: "p", config: {}, deploymentId: 1, startEvent: "Start", dueMs: 0, commandId: "firing", reads: 1 } as never,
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
      query: async () => ({}),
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
    const shard = updateIdClient({ count: 0, keys: 0, version: 1, verdict: { kind: "current" } });
    const activities = createPopulationActivities();
    for (let attempt = 0; attempt < 2; attempt += 1) {
      await new MockActivityEnvironment(undefined, { client: ingress.client })
        .run(activities.registerPopulation, { population: "p", registration: { ...registration(revision), addresses: { strings: [], body: [] } }, reach: null, populationStart: null });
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

test("a registration handed over is asked for by its name, and sent whole in the same attempt where the ingress knows none", async () => {
  const request = { population: "p", reach: "present", registration: { workflowId: "chain", processInstanceId: "I", deploymentId: 1, revision: 1,
    addresses: { strings: [], body: [] } }, populationStart: null };
  const asked = async (verdict: () => unknown) => {
    const names: string[] = [];
    const client = { withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(), workflow: { getHandle: () => ({
      executeUpdate: async ({ name }: { readonly name: string }) => { names.push(name); return name === "register" ? { kind: "current" } : verdict(); },
    }) } } as unknown as Client;
    const answered = await new MockActivityEnvironment(undefined, { client }).run(createPopulationActivities().registerPopulation, request);
    return [answered, names];
  };
  assert.deepEqual(await asked(() => ({ kind: "refused", code: "full" })), [{ kind: "refused", code: "full" }, ["registrationVerdict"]]);
  const refusing = (message: string) => (): never => {
    throw new WorkflowUpdateFailedError("Workflow Update failed", ApplicationFailure.create({ message, type: "rejected", nonRetryable: true }));
  };
  assert.deepEqual(await asked(refusing("registration-unknown")), [{ kind: "current" }, ["registrationVerdict", "register"]]);
  await assert.rejects(asked(refusing("another refusal")));
});

// Temporal gives a repeated Update the answer of its first sending, whose addresses the chain may have withdrawn since.
test("a registration is taken from an answer to the present reach alone", async () => {
  const registration = { workflowId: "chain", processInstanceId: "I", deploymentId: 1, revision: 1, addresses: { strings: [], body: [] } };
  for (const [reach, taken] of [["present", true], ["before", false]] as const) {
    const { client } = updateIdClient({ outcome: { kind: "skipped" }, handOver: { reach, registration } });
    const { deliverPopulation, startPopulation } = createPopulationActivities();
    for (const answered of [await new MockActivityEnvironment(undefined, { client }).run(deliverPopulation, requests.deliverPopulation),
      await new MockActivityEnvironment(undefined, { client }).run(startPopulation, requests.startPopulation)]) {
      assert.deepEqual([answered.outcome.kind, answered.registration?.registration.workflowId], ["skipped", taken ? "chain" : undefined]);
    }
  }
});

// A reader compares the memo with what it expects the chain to run; without one the platform's History of such an instance
// stayed a gap for good.
test("a population start retains the deployment and the instance it runs", async () => {
  const started: { readonly startWorkflowOperation: { readonly options: { readonly memo?: Record<string, unknown> } } }[] = [];
  const client = {
    withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
    workflow: {
      getHandle: () => ({ query: async () => ({}) }),
      executeUpdateWithStart: async (_update: unknown, options: (typeof started)[number]) => {
        started.push(options);
        return { outcome: { kind: "gone" }, handOver: null };
      },
    },
  } as unknown as Client;
  await new MockActivityEnvironment(undefined, { client }).run(createPopulationActivities().startPopulation, requests.startPopulation);
  assert.deepEqual(started[0]?.startWorkflowOperation.options.memo,
    { populationStart: { population: "p", deploymentId: 1, processInstanceId: "instance" } });
});

/** `temporal.api.enums.v1.WorkflowExecutionStatus`, by the SDK's names; the last is one it does not know. */
const statusCodes = {
  UNSPECIFIED: 0, RUNNING: 1, COMPLETED: 2, FAILED: 3, CANCELLED: 4, TERMINATED: 5, CONTINUED_AS_NEW: 6, TIMED_OUT: 7, PAUSED: 8, UNKNOWN: 9,
} as const;
type Status = keyof typeof statusCodes;

/**
 * A closed chain as Temporal answers for it: an Update by its ID only when the last Run took it (Server 1.31.2,
 * `service/history/api/updateworkflow/api.go` 118-125), with the failure the Run left it when that is an error, any other
 * as not found, and Queries from the last Run's state, whose delivery ledger crossed every Continue-As-New. `null` is a
 * chain whose history Temporal no longer retains. Its last Run is its first, and completed a Workflow Task.
 */
function closedChain(chain: { readonly lastRun: ReadonlyMap<string, unknown>; readonly ledger: ReadonlyMap<string, unknown> } | null,
  status: Status = "TERMINATED"): Client {
  const notFound = () => Promise.reject(new WorkflowNotFoundError("workflow execution already completed", "chain", undefined));
  const taken = (updateId: string) => {
    const answered = chain?.lastRun.get(updateId);
    if (answered instanceof Error) return Promise.reject(answered);
    return answered === undefined ? notFound() : Promise.resolve(answered);
  };
  const handle = {
    executeUpdate: (_update: unknown, options: { readonly updateId: string }) => taken(options.updateId),
    getUpdateHandle: (updateId: string) => ({ result: () => taken(updateId) }),
    describe: () => chain === null ? notFound() : Promise.resolve({ runId: "last", status: { name: status, code: statusCodes[status] } }),
    query: (_query: unknown, deliveryId: string, from: number) =>
      chain === null ? notFound() : Promise.resolve(textPage(chain.ledger.get(deliveryId) ?? null, from)),
  };
  return { withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
    options: { namespace: "default", loadedDataConverter: { payloadConverter: defaultPayloadConverter, payloadCodecs: [] } },
    workflowService: { getWorkflowExecutionHistory: async () => ({ history: { events: [startedWith({ kind: "start" }), completed] }, nextPageToken: null }) },
    workflow: { getHandle: () => handle } } as unknown as Client;
}

const startedWith = (args: unknown) => ({ workflowExecutionStartedEventAttributes: { input: { payloads: [defaultPayloadConverter.toPayload(args)] } } });
const completed = { workflowTaskCompletedEventAttributes: {} };

/** What a chain answers the population, and what an Activity hands on, with no registration beside it. */
const alone = (outcome: unknown) => ({ outcome, registration: null });
const toldAlone = (outcome: unknown) => ({ outcome, handOver: null });

// An Activity whose answer was lost runs again with the same request; a chain that closed meanwhile must not turn its
// committed delivery into `gone`, which drops the Signals the delivery threw.
test("a repeated delivery to a closed chain answers what the delivery did, whichever Run took it", async () => {
  const committed = { kind: "committed", instanceId: "Relay_1", intents: [{ address: "signal-two" }] };
  const updates = new Map([[deliveryUpdateId("delivery"), toldAlone(committed)]]);
  const ledger = new Map([["delivery", committed]]);
  const repeated = (chain: Parameters<typeof closedChain>[0]) => new MockActivityEnvironment(undefined, { client: closedChain(chain) })
    .run(createPopulationActivities().deliverPopulation, requests.deliverPopulation);
  assert.deepEqual(await repeated({ lastRun: updates, ledger }), alone(committed), "the last Run took it");
  assert.deepEqual(await repeated({ lastRun: new Map(), ledger }), alone(committed), "an earlier Run took it");
  assert.deepEqual(await repeated({ lastRun: new Map(), ledger: new Map() }), alone({ kind: "gone" }), "no Run took it");
  assert.deepEqual(await repeated(null), alone({ kind: "gone" }), "its history is no longer retained");
});

const failedUpdate = (cause: Error) => new WorkflowUpdateFailedError("Workflow Update failed", cause);
const unfinished = failedUpdate(ApplicationFailure.create({ message: "closed", type: "AcceptedUpdateCompletedWorkflow", nonRetryable: true }));
const cancelled = failedUpdate(new CancelledFailure("Workflow cancelled"));
/** What the delivery answers whose Update ended with `failure`, by a chain of `status` that remembers `ledger`. */
const deliveredAfter = (failure: Error, ledger: ReadonlyMap<string, unknown>, status: Status) => new MockActivityEnvironment(undefined,
  { client: closedChain({ lastRun: new Map([[deliveryUpdateId("delivery"), failure]]), ledger }, status) })
  .run(createPopulationActivities().deliverPopulation, requests.deliverPopulation);

// A repeat is told the same failure for good, so an Activity that repeated it would hold the population's ingress for ever.
for (const [how, failure, status] of [["terminated", unfinished, "TERMINATED"], ["cancelled", cancelled, "CANCELLED"]] as const) {
  test(`a delivery whose receiver was ${how} before it answered is what the receiver holds, or gone`, async () => {
    const committed = { kind: "committed", instanceId: "Relay_1", intents: [{ address: "signal-two" }] };
    assert.deepEqual(await deliveredAfter(failure, new Map([["delivery", committed]]), status), alone(committed));
    assert.deepEqual(await deliveredAfter(failure, new Map(), status), alone({ kind: "gone" }));
  });
}

// `gone` settles the command, so only evidence that the receiver closed may say it.
test("a delivery whose handler fails in a receiver that runs on is no verdict", async () => {
  const other = failedUpdate(ApplicationFailure.create({ message: "boom", type: "Other", nonRetryable: true }));
  await assert.rejects(deliveredAfter(other, new Map(), "TERMINATED"), other);
  // A successor, a pause or a status this SDK does not know shows no chain that closed.
  for (const status of ["RUNNING", "PAUSED", "CONTINUED_AS_NEW", "UNSPECIFIED", "UNKNOWN"] as const) {
    await assert.rejects(deliveredAfter(cancelled, new Map(), status), cancelled, status);
  }
});

test("a delivery whose closed receiver cannot be read is no verdict", async () => {
  const unread = new Error("no Worker answers the Query");
  await assert.rejects(deliveredAfter(unfinished, { get: () => { throw unread; } } as unknown as ReadonlyMap<string, unknown>, "TERMINATED"), unread);
});

const never = new WorkflowNotFoundError("update not found", "chain", "last");
const [committed, answered] = [{ kind: "committed", instanceId: "Relay_1", intents: [] }, { kind: "committed", instanceId: "Relay_2", intents: [] }];
const held = { instanceId: "Relay_1", intents: [{ address: "signal-two" }] };
const handed = { kind: "continue", cursor: { revision: 1 },
  carry: { deliveries: [["delivery", committed]], startOutcome: committed, inputs: [], emits: [{ revision: 1, held }] } };
const bare = { ...handed, carry: { deliveries: [], startOutcome: null, inputs: [], emits: [] } };
const [byCaller, byPopulation] = [{ kind: "start" }, { kind: "populationStart" }];
/** The answer of a read whose Query fails and whose chain's records do not tell it: the Query's failure. */
const unknown = Symbol("unknown");

const scheduled = (name: string, request: unknown) =>
  ({ activityTaskScheduledEventAttributes: { activityType: { name }, input: { payloads: [defaultPayloadConverter.toPayload(request)] } } });
const registers = (populationStart: unknown) => scheduled("registerPopulation", { populationStart });
const ended = (result: object) => ({ workflowExecutionCompletedEventAttributes: { result: { payloads: [defaultPayloadConverter.toPayload(result)] } } });
const failed = { kind: "failed", failure: { tag: "unsupported", code: "no program" } };
const nextTask = { workflowTaskStartedEventAttributes: {} };

/**
 * What each read of a chain that closed finds without a Query, by the argument of its last Run and what that Run did with the
 * Update the read asks for: nothing before it completed a Workflow Task (`null`), else its answer or the error of the read;
 * and by the Events after that Task's completion, of which a start reads the Task's own commands.
 */
const recorded: readonly (readonly ["deliverPopulation" | "startPopulation" | "readPopulationIntents", object, unknown, unknown, (readonly object[])?])[] = [
  ["deliverPopulation", handed, null, committed], ["deliverPopulation", handed, never, committed],
  ["deliverPopulation", handed, unfinished, committed], ["deliverPopulation", bare, answered, answered],
  ["deliverPopulation", bare, unfinished, unknown], ["deliverPopulation", bare, cancelled, unknown],
  ["deliverPopulation", bare, never, { kind: "gone" }], ["deliverPopulation", byCaller, null, { kind: "gone" }],
  ["deliverPopulation", byCaller, never, { kind: "gone" }], ["deliverPopulation", byPopulation, never, { kind: "gone" }],
  ["startPopulation", handed, null, committed], ["startPopulation", handed, never, committed], ["startPopulation", handed, unfinished, committed],
  ["startPopulation", bare, never, { kind: "identityInUse" }], ["startPopulation", byCaller, never, { kind: "identityInUse" }],
  ["startPopulation", byPopulation, null, { kind: "skipped" }], ["startPopulation", byPopulation, answered, answered],
  ["startPopulation", byPopulation, unfinished, unknown], ["startPopulation", byPopulation, never, unknown],
  ["startPopulation", byPopulation, never, committed, [scheduled("executeEffect", { populationStart: failed }), registers(committed)]],
  ["startPopulation", byPopulation, never, failed, [ended({ kind: "notStarted", outcome: "failed", code: "no program", populationStart: failed })]],
  ["startPopulation", byPopulation, never, failed, [ended({ kind: "refused", code: "no program", populationStart: failed })]],
  ["startPopulation", byPopulation, never, unknown, [registers(null), ended({ kind: "ended", status: "completed", revision: 1 })]],
  ["startPopulation", byPopulation, never, unknown, [registers(null), nextTask, completed, registers(committed)]],
  ["readPopulationIntents", handed, null, held], ["readPopulationIntents", handed, never, held], ["readPopulationIntents", handed, "settled", null],
  ["readPopulationIntents", bare, never, null], ["readPopulationIntents", { ...bare, cursor: { revision: 0 } }, never, unknown],
  ["readPopulationIntents", { ...bare, cursor: { revision: 0 } }, null, null], ["readPopulationIntents", byCaller, null, null],
  ["readPopulationIntents", byCaller, never, unknown], ["readPopulationIntents", byPopulation, never, unknown],
];

/** The failures of a Query: refused by the server, failed by the replay (`_queryWorkflowHandler`), and that of the reader itself. */
const failures = [
  new ServiceError("Failed to query Workflow", { cause: Object.assign(new Error("not ready"), { code: 9, details: "not ready", metadata: {} }) }),
  new QueryNotRegisteredError("the replay failed", 3),
  new Error("no Worker answers the Query"),
];

test("a chain that answers no Query is read from what the server recorded of its last Run, once that Run closed, or not at all", async () => {
  const read: (string | undefined)[] = [];
  for (const failure of failures) {
    const chain = (status: Status, events: readonly object[], last: () => Promise<unknown>) => ({
      withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
      options: { namespace: "default", loadedDataConverter: { payloadConverter: defaultPayloadConverter, payloadCodecs: [] } },
      workflow: {
        getHandle: (_workflowId: string, runId?: string) => ({
          query: async ({ name }: { readonly name: string }) => name === "program" ? {} : Promise.reject(failure),
          executeUpdate: () => Promise.reject(new WorkflowNotFoundError("closed", "chain", undefined)),
          getUpdateHandle: () => ({ result: () => { read.push(runId); return last(); } }),
          describe: async () => ({ runId: "last", status: { name: status, code: statusCodes[status] } }),
        }),
        executeUpdateWithStart: () => Promise.reject(new WorkflowExecutionAlreadyStartedError("started", "chain", "")),
      },
      workflowService: {
        getWorkflowExecutionHistory: async ({ execution, nextPageToken }: { readonly execution: { readonly runId: string }; readonly nextPageToken: Uint8Array | null }) => {
          read.push(execution.runId);
          const page = nextPageToken?.[0] ?? 0;
          return { history: { events: [events[page]] }, nextPageToken: page + 1 < events.length ? Uint8Array.of(page + 1) : null };
        },
        getWorkflowExecutionHistoryReverse: async ({ execution }: { readonly execution: { readonly runId: string } }) => {
          read.push(execution.runId);
          return { history: { events: events.toReversed() }, nextPageToken: null };
        },
      },
    }) as unknown as Client;
    for (const [name, args, last, answer, commands = []] of recorded) {
      const run = (client: Client) => new MockActivityEnvironment(undefined, { client })
        .run(createPopulationActivities()[name] as (request: unknown) => Promise<unknown>, requests[name]);
      const events = [startedWith(args), ...last === null ? [{}] : [nextTask, completed, ...commands]];
      const shaped = name === "readPopulationIntents" ? (value: unknown) => value : alone;
      const took = () => last === null ? assert.fail("a Run that completed no Workflow Task took nothing") : last instanceof Error ? Promise.reject(last) : Promise.resolve(shaped(last));
      const label = JSON.stringify([name, args, String(last), commands]);
      for (const status of ["COMPLETED", "FAILED", "CANCELLED", "TERMINATED", "TIMED_OUT"] as const) {
        if (answer === unknown) await assert.rejects(run(chain(status, events, took)), failure, label);
        else assert.deepEqual(await run(chain(status, events, took)), shaped(answer), label);
      }
      for (const status of ["RUNNING", "CONTINUED_AS_NEW", "PAUSED", "UNKNOWN"] as const) await assert.rejects(run(chain(status, events, took)), failure, status);
      const carried = name === "startPopulation" ? args !== byPopulation : name === "deliverPopulation" && args === handed;
      if (last !== null && !carried) {
        const lost = new ServiceError("the outcome could not be read");
        await assert.rejects(run(chain("TERMINATED", events, () => Promise.reject(lost))), lost, "the reader's own failure");
      }
      await assert.rejects(run(chain("TERMINATED", [{ workflowExecutionStartedEventAttributes: {} }], took)), TypeError, "a Run without an argument");
    }
  }
  assert.deepEqual(new Set(read), new Set(["last"]), "the Run that was described");
});

test("the Signals of a last Run's commit are read from their first offer backwards, and a repeated attempt goes on where the last one stood", async () => {
  const offer = (revision: number, told: unknown) => scheduled("emitPopulation", { population: "p", reference: { revision }, handedBack: null, told });
  const events = [startedWith(byCaller), completed, offer(1, held), offer(2, { ...held, intents: [] }), scheduled("registerPopulation", { reference: { revision: 1 }, told: held }), offer(1, null), {}, {}];
  const pages: number[] = [];
  const page = (all: readonly object[], token: Uint8Array | null, note: (from: number) => void) => {
    const from = token?.[0] ?? 0;
    note(from);
    return { history: { events: all.slice(from, from + 1) }, nextPageToken: from + 1 < all.length ? Uint8Array.of(from + 1) : new Uint8Array() };
  };
  type Asked = { readonly nextPageToken: Uint8Array | null };
  const attempt = async (heartbeatDetails: unknown, until = Infinity) => {
    pages.length = 0;
    const client = closedChain({ lastRun: new Map(), ledger: { get: () => { throw failures[0]!; } } as unknown as ReadonlyMap<string, unknown> });
    Object.assign(client.workflowService, {
      getWorkflowExecutionHistory: async ({ nextPageToken }: Asked) => page(events, nextPageToken, () => undefined),
      getWorkflowExecutionHistoryReverse: async ({ nextPageToken }: Asked) => page(events.toReversed(), nextPageToken, (from) => { pages.push(from); }),
    });
    const environment = new MockActivityEnvironment({ heartbeatDetails }, { client });
    const places: unknown[] = [];
    environment.on("heartbeat", (place: unknown) => {
      places.push(place);
      if (places.length === until) environment.cancel();
    });
    const answer = environment.run(createPopulationActivities().readPopulationIntents, requests.readPopulationIntents);
    return { answer: await answer.catch((error: unknown) => error), places, pages: [...pages] };
  };
  const whole = await attempt(undefined);
  assert.deepEqual([whole.answer, whole.pages], [held, [0, 1, 2, 3, 4, 5]]);
  const cut = await attempt(undefined, 3);
  assert.ok(cut.answer instanceof CancelledFailure);
  const left = defaultPayloadConverter.fromPayload(defaultPayloadConverter.toPayload(cut.places.at(-1))) as { readonly runId: string };
  assert.deepEqual(cut.pages, [0, 1, 2], "a cancelled attempt asks no more");
  const next = await attempt(left);
  assert.deepEqual([next.answer, next.pages], [held, [3, 4, 5]]);
  assert.deepEqual((await attempt({ ...left, runId: "another" })).pages, whole.pages, "a place in another Run says nothing");
});

test("a last Run that Temporal removes while it is read is no evidence that it took nothing", async () => {
  const removedAfterwards = (args: unknown) => {
    let described = 0;
    const gone = () => Promise.reject(new WorkflowNotFoundError("workflow execution not found", "chain", "last"));
    return { withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
      options: { namespace: "default", loadedDataConverter: { payloadConverter: defaultPayloadConverter, payloadCodecs: [] } },
      workflow: { getHandle: () => ({ query: () => Promise.reject(failures[0]), executeUpdate: gone, getUpdateHandle: () => ({ result: gone }),
        describe: () => (described += 1) === 1 ? Promise.resolve({ runId: "last", status: { name: "TERMINATED", code: statusCodes.TERMINATED } }) : gone() }) },
      workflowService: { getWorkflowExecutionHistory: async () => ({ history: { events: [startedWith(args), completed] }, nextPageToken: null }) },
    } as unknown as Client;
  };
  const read = (name: "deliverPopulation" | "readPopulationIntents", args: unknown) => new MockActivityEnvironment(undefined, { client: removedAfterwards(args) })
    .run(createPopulationActivities()[name] as (request: unknown) => Promise<unknown>, requests[name]);
  await assert.rejects(read("deliverPopulation", bare), /removed the Run last of chain/u);
  await assert.rejects(read("readPopulationIntents", handed), /removed the Run last of chain/u);
  assert.deepEqual(await read("deliverPopulation", handed), alone(committed), "what an earlier Run did stands in the argument already read");
});

test("a Query's failure is logged when the server's records answer in its place", async () => {
  const told: unknown[] = [];
  const warn = (message: string, attributes: { readonly workflowId: string; readonly error: unknown }) => { told.push([message, attributes.workflowId, attributes.error]); };
  const silent = () => undefined;
  const failure = failures[2]!;
  const client = closedChain({ lastRun: new Map([[deliveryUpdateId("delivery"), unfinished]]), ledger: { get: () => { throw failure; } } as unknown as ReadonlyMap<string, unknown> });
  Object.assign(client.workflowService, { getWorkflowExecutionHistory: async () => ({ history: { events: [startedWith(handed), completed] }, nextPageToken: null }) });
  const environment = new MockActivityEnvironment(undefined, { client,
    logger: { log: silent, trace: silent, debug: silent, info: silent, warn, error: silent } as never });
  assert.deepEqual(await environment.run(createPopulationActivities().deliverPopulation, requests.deliverPopulation), alone(committed));
  assert.deepEqual(told, [["a closed chain answered no Query; the server's records of its last Run answer in its place", requests.deliverPopulation.workflowId, failure]]);
});

const lookup = { kind: "signal", address: {} };
const signalScan = { population: "p", action: { kind: "scanSignal", lookup, deployments: [], address: {}, variables: [], emitter: null }, from: null } as never;
const messageScan = { population: "p", action: { kind: "scanMessage", lookup, publication: {} }, from: null } as never;
const snapshotScan = { population: "p", action: { kind: "scanSnapshot", lookup, deployments: [], address: {}, variables: [], emitter: null, reach: 0 },
  from: null, want: 1 } as never;
/** Every Activity that asks a registered chain whether it waits. */
const scans = [["scanPopulation", signalScan], ["scanPopulation", messageScan], ["scanSnapshot", snapshotScan]] as const;

/** A population of one registered chain, whose Queries `serve` answers when sent with a condition and `read` otherwise. */
function oneChain(serve: (query: ServedQuery) => Promise<QueryAnswer>, read: (query: string) => unknown = (query) => assert.fail(`${query} without a condition`)) {
  let made = 0;
  let found = false;
  /** What a Workflow that is no chain answers: the first shard asked holds the chain, a deployment its program. */
  const answered = (query: string): unknown => {
    if (query === "program") return {};
    const [first, entry] = [!found, query === "registryLookup" ? "chain" : ["chain", "I"]];
    found = true;
    return { chains: first ? [entry] : [], more: false };
  };
  const others = new Set(["program", "registryLookup", "registryIdentityLookup"]);
  const workflow = overQueryService({
    getHandle: () => ({
      query: async ({ name }: { readonly name: string }) => others.has(name) ? answered(name) : read(name),
      executeUpdate: () => Promise.reject(new WorkflowNotFoundError("closed", "chain", undefined)),
    }),
    executeUpdateWithStart: () => Promise.reject(new WorkflowExecutionAlreadyStartedError("started", "chain", "")),
  }, serve);
  const { options } = workflow as unknown as { readonly options: object };
  Object.defineProperty(workflow, "options", { get: () => { made += 1; return options; } });
  const client = { withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(), workflow } as unknown as Client;
  const run = (name: keyof PopulationActivities, request: unknown) => {
    found = false;
    return new MockActivityEnvironment(undefined, { client }).run(createPopulationActivities(() => 0)[name] as (request: unknown) => Promise<unknown>, request);
  };
  return { run, made: () => made };
}

// A chain that closed from outside stays registered with its waits as they stood; one of another status is asked again,
// since a successor or a resumed Run still takes a delivery.
test("a scan leaves out a chain that is closed for good and answers nothing for any other its Query is rejected for", async () => {
  for (const [name, request] of scans) {
    for (const status of Object.keys(statusCodes) as Status[]) {
      const asked: ServedQuery[] = [];
      const { run } = oneChain(async (query) => { asked.push(query); return { rejected: statusCodes[status] }; });
      if (["COMPLETED", "FAILED", "CANCELLED", "TERMINATED", "TIMED_OUT"].includes(status)) {
        const { answer } = await run(name, request) as { readonly answer: { readonly chains: unknown } };
        assert.deepEqual(answer.chains, [], status);
      } else {
        await assert.rejects(run(name, request), (error: unknown) => error instanceof QueryRejectedError && error.status === statusCodes[status], status);
      }
      assert.deepEqual(asked.map(({ workflowId, rejectsClosed }) => [workflowId, rejectsClosed]), [["chain", true]]);
    }
  }
});

test("the client that asks open chains only is made once beside the Worker's", async () => {
  const world = oneChain(async () => ({ rejected: statusCodes.TERMINATED }));
  for (const [name, request] of scans) await world.run(name, request);
  assert.equal(world.made(), 1);
});

test("what a closed chain did is read whether it closed or not: its delivery, its start and the Signals it holds", async () => {
  const read: string[] = [];
  const { run } = oneChain(({ name }) => assert.fail(`${name} rejects a closed chain`), (query) => {
    read.push(query);
    return textPage(query === "pendingIntents" ? { intents: [] } : { kind: "committed" }, 0);
  });
  assert.deepEqual(await run("deliverPopulation", requests.deliverPopulation), alone({ kind: "committed" }));
  assert.deepEqual(await run("startPopulation", requests.startPopulation), alone({ kind: "committed" }));
  assert.deepEqual(await run("readPopulationIntents", requests.readPopulationIntents), { intents: [] });
  assert.deepEqual(read, ["recordedAnswer", "populationStartOutcome", "pendingIntents"]);
});
