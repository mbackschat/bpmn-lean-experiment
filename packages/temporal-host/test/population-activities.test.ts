/**
 * The population Activities' cancellation contract: their Temporal calls wait for Workflow tasks a draining Worker no
 * longer polls, so each settles when the Worker cancels it instead of holding the Worker's drain open.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { CancelledFailure } from "@temporalio/activity";
import {
  ApplicationFailure, QueryNotRegisteredError, ServiceError, WorkflowExecutionAlreadyStartedError, WorkflowNotFoundError, WorkflowUpdateFailedError,
  Client, Connection, defaultPayloadConverter,
} from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { PopulationActivities } from "../src/population-contract.ts";
import { bareNotFound, describes, notHeld } from "./fixtures/described-chain.ts";
import { openShards, requests } from "./fixtures/population-requests.ts";
import { overQueryService, type QueryAnswer, type ServedQuery } from "./fixtures/query-service.ts";

const { createPopulationActivities, pageContinues } = await import(new URL("../dist/population-activities.js", import.meta.url).href) as
  typeof import("../src/population-activities.ts");
const { silentIn } = await import(new URL("../dist/silent-places.js", import.meta.url).href) as typeof import("../src/silent-places.ts");
const { textPage } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");
const { deliveryUpdateId, deploymentWorkflowId, keyShardWorkflowId, registryShardWorkflowId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as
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
    withDeadline: <R>(_until: number, fn: () => Promise<R>): Promise<R> => fn(),
    workflow: unanswered,
    workflowService: unanswered,
    options: { namespace: "default" },
  } as unknown as Client;
}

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

// Without a time of its own a wake that no chain takes holds its place until the Worker gives it up, five seconds after
// Temporal did (`local_timeout_buffer_for_activities` of the Core in SDK 1.27.0), and one that waited for a place behind a
// hundred others holds it for as long again. The next Run of the ingress needs these places.
test("a wake gives its place back before Temporal gives it up, one that waited for a place soon, and none for a clock that is wrong", async () => {
  const now = Date.now();
  for (const [scheduledMs, least, most] of [[now, 8_000, 9_000], [now - 9_500, 900, 1_100], [now - 3_600_000, 900, 1_100], [now + 3_600_000, 8_900, 9_100]] as const) {
    const until: number[] = [];
    const sent = Promise.withResolvers<void>();
    const client = { ...unansweredClient(), withDeadline: async (deadline: number) => {
      until.push(deadline - Date.now());
      sent.resolve();
    } } as unknown as Client;
    const wake = new MockActivityEnvironment({ currentAttemptScheduledTimestampMs: scheduledMs }, { client }).run(createPopulationActivities().wakePopulationEmit, requests.wakePopulationEmit);
    await Promise.race([wake, sent.promise]);
    assert.ok(until.length === 1 && until[0]! >= least && until[0]! <= most, `${String(scheduledMs - now)}: ${String(until)}`);
  }
});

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
        .run(activities.registerAtShard, { population: "p", shard: 0, registration: registration(revision), admitsNew: true, keyRoom: 0 });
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

/** A client each of whose Updates its Workflow refuses with `message` and `details`. */
const refusingClient = (message: string, ...details: unknown[]) => ({ withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
  workflow: { getHandle: () => ({
    executeUpdate: async (): Promise<never> => {
      throw new WorkflowUpdateFailedError("Workflow Update failed", ApplicationFailure.create({ message, type: "rejected", nonRetryable: true, details }));
    },
    describe: async () => ({ status: { name: "RUNNING", code: 1 } }),
  }) } }) as unknown as Client;

test("an offer refused since others of its chain wait at another Run is answered so, and any other refusal stays a failure", async () => {
  const refused = (message: string) => new MockActivityEnvironment(undefined, { client: refusingClient(message) })
    .run(createPopulationActivities().offerEmit, requests.offerEmit);
  assert.deepEqual(await refused("earlier-emits-wait"), { kind: "earlierFirst" });
  await assert.rejects(refused("another refusal"));
});

test("a delivery refused since its chain owes an earlier hand-off names that one, and a failure of another kind stays a failure", async () => {
  const emit = { revision: 3, commandId: "threw", count: 1 };
  const delivered = (client: Client) => new MockActivityEnvironment(undefined, { client }).run(createPopulationActivities().deliverInOrder, requests.deliverInOrder);
  assert.deepEqual(await delivered(refusingClient("earlier-emit-owed", emit)), alone({ kind: "owes", emit }));
  await assert.rejects(deliveredAfter(failedUpdate(ApplicationFailure.create({ message: "earlier-emit-owed", type: "Error" })), new Map(), "RUNNING"));
});

test("a delivery refused with a code this version does not know is what its chain recorded of it, or failed for that, whether or not the chain closes then", async () => {
  const refusal = (...details: unknown[]) => failedUpdate(ApplicationFailure.create({ message: "a later code", type: "rejected", nonRetryable: true, details }));
  const failed = alone({ kind: "failed", failure: { tag: "unsupported", code: "a later code" } });
  for (const status of ["RUNNING", "TERMINATED"] as const) {
    for (const details of [[], [null], ["text"], [{ kind: "committed", instanceId: "I", intents: [] }]]) {
      assert.deepEqual(await deliveredAfter(refusal(...details), new Map(), status), failed, JSON.stringify(details));
    }
    assert.deepEqual(await deliveredAfter(refusal({ kind: "skipped" }), new Map(), status), alone({ kind: "skipped" }));
    assert.deepEqual(await deliveredAfter(refusal({ kind: "skipped" }), new Map([["delivery", committed]]), status), alone(committed), "an earlier Run took it");
  }
});

// Temporal gives a repeated Update the answer of its first sending, whose addresses the chain may have withdrawn since.
test("a registration is taken from an answer to the present reach alone", async () => {
  const registration = { workflowId: "chain", processInstanceId: "I", deploymentId: 1, revision: 1, addresses: { strings: [], body: [] } };
  for (const [reach, taken] of [["present", true], ["before", false]] as const) {
    const { client } = updateIdClient({ outcome: { kind: "skipped" }, handOver: { reach, registration } });
    const { deliverInOrder, startPopulation } = createPopulationActivities();
    for (const answered of [await new MockActivityEnvironment(undefined, { client }).run(deliverInOrder, requests.deliverInOrder),
      await new MockActivityEnvironment(undefined, { client }).run(startPopulation, requests.startPopulation)]) {
      assert.deepEqual([answered.outcome.kind, answered.registration?.registration.workflowId], ["skipped", taken ? "chain" : undefined]);
    }
  }
});

// A reader compares the memo with what it expects the chain to run; without one the platform's History of such an instance
// stayed a gap for good.
test("a population start retains the deployment and the instance it runs, and gives its Workflow Tasks 30 seconds", async () => {
  const started: { readonly startWorkflowOperation: { readonly options: { readonly memo?: Record<string, unknown>; readonly workflowTaskTimeout?: string } } }[] = [];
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
  assert.equal(started[0]?.startWorkflowOperation.options.workflowTaskTimeout, "30s");
});

/** `temporal.api.enums.v1.WorkflowExecutionStatus`, by the SDK's names; the last is one it does not know. */
const statusCodes = {
  UNSPECIFIED: 0, RUNNING: 1, COMPLETED: 2, FAILED: 3, CANCELLED: 4, TERMINATED: 5, CONTINUED_AS_NEW: 6, TIMED_OUT: 7, PAUSED: 8, UNKNOWN: 9,
} as const;
type Status = keyof typeof statusCodes;

/** What Temporal tells of the chain's last Run; the record of a settled hand-off (`settled-record.test.ts`) does not exist. */
const describing = (workflowId: string, status: Status) => workflowId.startsWith("bpmn-settled-")
  ? Promise.reject(new WorkflowNotFoundError("workflow not found", workflowId, undefined))
  : Promise.resolve({ runId: "last", status: { name: status, code: statusCodes[status] }, raw: { workflowExecutionInfo: { firstRunId: "first" } } });

/** The same by the service's own call, for a chain Temporal holds. */
const statusOf = (status: Status) => (workflowId: string): number | null => workflowId.startsWith("bpmn-settled-") ? null : statusCodes[status];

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
  const handle = (workflowId: string) => ({
    executeUpdate: (_update: unknown, options: { readonly updateId: string }) => taken(options.updateId),
    getUpdateHandle: (updateId: string) => ({ result: () => taken(updateId) }),
    describe: () => chain === null ? notFound() : describing(workflowId, status),
    query: (_query: unknown, deliveryId: string, from: number) =>
      chain === null ? notFound() : Promise.resolve(textPage(chain.ledger.get(deliveryId) ?? null, from)),
  });
  return { withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
    options: { namespace: "default", loadedDataConverter: { payloadConverter: defaultPayloadConverter, payloadCodecs: [] } },
    workflowService: { ...describes(chain === null ? () => null : statusOf(status)).workflowService,
      getWorkflowExecutionHistory: async () => ({ history: { events: [startedWith({ kind: "start" }), completed] }, nextPageToken: null }) },
    workflow: { getHandle: handle } } as unknown as Client;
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
    .run(createPopulationActivities().deliverInOrder, requests.deliverInOrder);
  assert.deepEqual(await repeated({ lastRun: updates, ledger }), alone(committed), "the last Run took it");
  assert.deepEqual(await repeated({ lastRun: new Map(), ledger }), alone(committed), "an earlier Run took it");
  assert.deepEqual(await repeated({ lastRun: new Map(), ledger: new Map() }), alone({ kind: "gone" }), "no Run took it");
  assert.deepEqual(await repeated(null), alone({ kind: "gone" }), "its history is no longer retained");
});

test("a delivery that paused for a Run about to go on tells how long, though the chain closed meanwhile and its record answers", async () => {
  const goesOn = failedUpdate(ApplicationFailure.create({ message: "run-goes-on", type: "rejected", nonRetryable: true, details: [{ kind: "failed" }] }));
  const answers: unknown[] = [goesOn];
  const lastRun = { get: () => answers.shift() } as unknown as ReadonlyMap<string, unknown>;
  const committed = { kind: "committed", instanceId: "I", intents: [] };
  assert.deepEqual(await new MockActivityEnvironment(undefined, { client: closedChain({ lastRun, ledger: new Map([["delivery", committed]]) }) })
    .run(createPopulationActivities().deliverInOrder, requests.deliverInOrder), { ...alone(committed), paused: 250 });
});

const failedUpdate = (cause: Error) => new WorkflowUpdateFailedError("Workflow Update failed", cause);
const unfinished = failedUpdate(ApplicationFailure.create({ message: "closed", type: "AcceptedUpdateCompletedWorkflow", nonRetryable: true }));
const cancelled = failedUpdate(new CancelledFailure("Workflow cancelled"));
/** What the delivery answers whose Update ended with `failure`, by a chain of `status` that remembers `ledger`. */
const deliveredAfter = (failure: Error, ledger: ReadonlyMap<string, unknown>, status: Status) => new MockActivityEnvironment(undefined,
  { client: closedChain({ lastRun: new Map([[deliveryUpdateId("delivery"), failure]]), ledger }, status) })
  .run(createPopulationActivities().deliverInOrder, requests.deliverInOrder);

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

// The server refuses the Update before the Run hears of it, and tells an Activity's connection so in the message alone.
test("a delivery to a Run that takes no Update any more is refused for that, unless an earlier Run took it", async () => {
  const message = "The limit on the total number of distinct updates in this workflow has been reached (2000).";
  for (const details of [message, ""]) {
    const spent = new ServiceError("Workflow Update failed", { cause: Object.assign(new Error(message), { code: 9, details, metadata: { get: () => [] } }) });
    const delivered = (ledger: ReadonlyMap<string, unknown>) => deliveredAfter(spent as never, ledger, "RUNNING");
    assert.deepEqual(await delivered(new Map()), alone({ kind: "failed", failure: { tag: "unsupported", code: "host.capacity.updates" } }));
    assert.deepEqual(await delivered(new Map([["delivery", committed]])), alone(committed));
  }
});

// Each of them would otherwise be repeated for as long as the Run lasts, and the whole population would wait with it.
test("whatever else the population sends such a Run is not repeated: a start is read from the chain, a wake is left out", async () => {
  const text = "The limit on the total number of distinct updates in this workflow has been reached (2000).";
  // An Update-with-Start names the refusal in the message alone; over a client's connection the details are of the call that holds both.
  const spentAs = (details: string) => new ServiceError("Workflow Update failed", { cause: Object.assign(new Error(text), { code: 9, details, metadata: { get: () => [] } }) });
  // A chain that a Worker of another version runs may refuse any of them, which it would do at every repeat.
  const notKnown = failedUpdate(ApplicationFailure.create({ message: "a code of a later release", type: "rejected", nonRetryable: true }));
  for (const spent of [spentAs("Update-with-Start could not be executed."), spentAs(""), notKnown]) {
    let sent = 0;
    const refused = () => { sent += 1; return Promise.reject(spent); };
    const chain = (startOutcome: unknown, deployment = true) => new MockActivityEnvironment({ currentAttemptScheduledTimestampMs: Date.now() }, { client: {
      withAbortSignal: <R>(_signal: AbortSignal, call: () => Promise<R>): Promise<R> => call(), withDeadline: <R>(_until: number, call: () => Promise<R>): Promise<R> => call(),
      ...describes((workflowId) => workflowId.includes("deployment") && !deployment ? null : statusCodes.RUNNING),
      workflow: { executeUpdateWithStart: refused, getHandle: (workflowId: string) => ({ executeUpdate: refused, query: async ({ name }: { readonly name: string }) => {
        if (name !== "program") return textPage(startOutcome, 0);
        return deployment ? {} : Promise.reject(new WorkflowNotFoundError("workflow not found", workflowId, undefined));
      } }) },
    } as unknown as Client });
    const { startPopulation, wakePopulationEmit } = createPopulationActivities();
    assert.deepEqual(await chain(committed).run(startPopulation, requests.startPopulation), alone(committed), "it started before");
    assert.deepEqual(await chain(null).run(startPopulation, requests.startPopulation), alone({ kind: "identityInUse" }), "a caller started it");
    assert.deepEqual(await chain(committed, false).run(startPopulation, requests.startPopulation), alone(committed), "it started before its deployment was lost");
    assert.equal(await chain(null).run(wakePopulationEmit, requests.wakePopulationEmit), undefined);
    assert.equal(sent, 4);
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
const settles = (revision: number) => ({ workflowExecutionSignaledEventAttributes: { signalName: "emitSettled", input: { payloads: [defaultPayloadConverter.toPayload(revision)] } } });

/**
 * What each read of a chain that closed finds without a Query, by the argument of its last Run and what that Run did with the
 * Update the read asks for: nothing before it completed a Workflow Task (`null`), else its answer or the error of the read;
 * and by the Events after that Task's completion, of which a start reads the Task's own commands.
 */
const recorded: readonly (readonly ["deliverInOrder" | "startPopulation" | "readPopulationIntents", object, unknown, unknown, (readonly object[])?])[] = [
  ["deliverInOrder", handed, null, committed], ["deliverInOrder", handed, never, committed],
  ["deliverInOrder", handed, unfinished, committed], ["deliverInOrder", bare, answered, answered],
  ["deliverInOrder", bare, unfinished, unknown], ["deliverInOrder", bare, cancelled, unknown],
  ["deliverInOrder", bare, never, { kind: "gone" }], ["deliverInOrder", byCaller, null, { kind: "gone" }],
  ["deliverInOrder", byCaller, never, { kind: "gone" }], ["deliverInOrder", byPopulation, never, { kind: "gone" }],
  ["startPopulation", handed, null, committed], ["startPopulation", handed, never, committed], ["startPopulation", handed, unfinished, committed],
  ["startPopulation", bare, never, { kind: "identityInUse" }], ["startPopulation", byCaller, never, { kind: "identityInUse" }],
  ["startPopulation", byPopulation, null, { kind: "skipped" }], ["startPopulation", byPopulation, answered, answered],
  ["startPopulation", byPopulation, unfinished, unknown], ["startPopulation", byPopulation, never, unknown],
  ["startPopulation", byPopulation, never, committed, [scheduled("executeEffect", { populationStart: failed }), registers(committed)]],
  ["startPopulation", byPopulation, never, failed, [ended({ kind: "notStarted", outcome: "failed", code: "no program", populationStart: failed })]],
  ["startPopulation", byPopulation, never, failed, [ended({ kind: "refused", code: "no program", populationStart: failed })]],
  ["startPopulation", byPopulation, never, unknown, [registers(null), ended({ kind: "ended", status: "completed", revision: 1 })]],
  ["startPopulation", byPopulation, never, unknown, [registers(null), nextTask, completed, registers(committed)]],
  ["readPopulationIntents", handed, null, held], ["readPopulationIntents", handed, never, held], ["readPopulationIntents", handed, never, null, [settles(1)]], ["readPopulationIntents", handed, never, held, [settles(2)]],
  ["readPopulationIntents", bare, never, null], ["readPopulationIntents", { ...bare, cursor: { revision: 0 } }, never, unknown],
  ["readPopulationIntents", { ...bare, cursor: { revision: 0 } }, null, null], ["readPopulationIntents", byCaller, null, null],
  ["readPopulationIntents", byCaller, never, unknown], ["readPopulationIntents", byPopulation, never, unknown],
  ["readPopulationIntents", byCaller, never, null, [scheduled("offerEmit", { reference: { revision: 1 }, told: held }), settles(1)]],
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
        getHandle: (workflowId: string, runId?: string) => ({
          query: async ({ name }: { readonly name: string }) => name === "program" ? {} : Promise.reject(failure),
          executeUpdate: () => Promise.reject(new WorkflowNotFoundError("closed", "chain", undefined)),
          getUpdateHandle: () => ({ result: () => { read.push(runId); return last(); } }),
          describe: () => describing(workflowId, status),
        }),
        executeUpdateWithStart: () => Promise.reject(new WorkflowExecutionAlreadyStartedError("started", "chain", "")),
      },
      workflowService: {
        ...describes(statusOf(status)).workflowService,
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
      // An Update that did not find such a chain is made again before anything is read.
      const repeated = name === "deliverInOrder" ? WorkflowNotFoundError : failure;
      for (const status of ["CONTINUED_AS_NEW", "UNSPECIFIED", "UNKNOWN"] as const) await assert.rejects(run(chain(status, events, took)), repeated, status);
      // What a chain that may still run threw stands in its history too; one that ran no Workflow Task yet may owe what it was not asked for.
      const threw = name !== "readPopulationIntents" || last === null && answer === null ? unknown : answer;
      for (const status of ["RUNNING", "PAUSED"] as const) {
        if (threw === unknown) await assert.rejects(run(chain(status, events, took)), repeated, `${label} ${status}`);
        else assert.deepEqual(await run(chain(status, events, took)), threw, `${label} ${status}`);
      }
      const carried = name === "startPopulation" ? args !== byPopulation : name === "deliverInOrder" ? args === handed : args === bare;
      if (last !== null && !carried) {
        const lost = new ServiceError("the outcome could not be read");
        const losing = chain("TERMINATED", events, () => Promise.reject(lost));
        if (name === "readPopulationIntents") Object.assign(losing.workflowService, { getWorkflowExecutionHistoryReverse: () => Promise.reject(lost) });
        await assert.rejects(run(losing), lost, "the reader's own failure");
        if (last === never && name !== "readPopulationIntents") {
          const client = chain("TERMINATED", events, took);
          Object.assign(client.workflowService, { pollWorkflowExecutionUpdate: () => Promise.reject(bareNotFound()) });
          await assert.rejects(run(client), Error, `${label}: only a proxy says that the Run does not know the Update`);
        }
      }
      await assert.rejects(run(chain("TERMINATED", [{ workflowExecutionStartedEventAttributes: {} }], took)), TypeError, "a Run without an argument");
    }
  }
  assert.deepEqual(new Set(read), new Set(["last"]), "the Run that was described");
});

test("the Signals of a last Run's commit are read from their first offer backwards, and a repeated attempt goes on where the last one stood", async () => {
  const offer = (revision: number, told: unknown) => scheduled("offerEmit", { population: "p", reference: { revision }, behind: null, handedBack: null, told });
  const events = [startedWith(byCaller), completed, offer(1, held), offer(2, { ...held, intents: [] }), scheduled("registerPopulation", { reference: { revision: 1 }, told: held }), offer(1, null), {}, {}];
  const pages: number[] = [];
  let [asked, now] = [0, 0];
  const page = (all: readonly object[], token: Uint8Array | null, note: (from: number) => void) => {
    const from = token?.[0] ?? 0;
    note(from);
    return { history: { events: all.slice(from, from + 1) }, nextPageToken: from + 1 < all.length ? Uint8Array.of(from + 1) : new Uint8Array() };
  };
  type Asked = { readonly nextPageToken: Uint8Array | null };
  const attempt = async (heartbeatDetails: unknown, { until = Infinity, queryMs = 0, pageMs = 0, read = events }: { readonly until?: number; readonly queryMs?: number; readonly pageMs?: number; readonly read?: readonly object[] } = {}) => {
    pages.length = 0;
    [asked, now] = [0, 0];
    const client = closedChain({ lastRun: new Map(), ledger: { get: () => { asked += 1; now += queryMs; throw failures[0]!; } } as unknown as ReadonlyMap<string, unknown> });
    Object.assign(client.workflowService, {
      getWorkflowExecutionHistory: async ({ nextPageToken }: Asked) => page(read, nextPageToken, () => undefined),
      getWorkflowExecutionHistoryReverse: async ({ nextPageToken }: Asked) => page(read.toReversed(), nextPageToken, (from) => { pages.push(from); now += pageMs; }),
    });
    const environment = new MockActivityEnvironment({ heartbeatDetails }, { client });
    const places: unknown[] = [];
    environment.on("heartbeat", (place: unknown) => {
      places.push(place);
      if (places.length === until) environment.cancel();
    });
    const answer = environment.run(createPopulationActivities(() => now).readPopulationIntents, requests.readPopulationIntents);
    return { answer: await answer.catch((error: unknown) => error), places, pages: [...pages], asked };
  };
  const whole = await attempt(undefined);
  // What follows the last completed Workflow Task is read once more, since the chain may have closed after it was asked.
  const last = [0, 1, 2, 3, 4, 5, 6];
  assert.deepEqual([whole.answer, whole.pages, whole.asked], [held, [0, 1, 2, 3, 4, 5, ...last], 1]);
  const cut = await attempt(undefined, { until: 3 });
  assert.ok(cut.answer instanceof CancelledFailure);
  const left = defaultPayloadConverter.fromPayload(defaultPayloadConverter.toPayload(cut.places.at(-1))) as { readonly runId: string };
  assert.deepEqual(cut.pages, [0, 1, 2], "a cancelled attempt asks no more");
  const next = await attempt(left);
  assert.deepEqual([next.answer, next.pages, next.asked], [held, [3, 4, 5, ...last], 0], "a Query that nobody answers would take half its time again");
  assert.deepEqual((await attempt({ ...left, runId: "another" })).pages, whole.pages, "a place in another Run says nothing");
  // The attempt has a second here, and ends itself once half of it is gone.
  for (const [slow, read] of [[{ pageMs: 200 }, [0, 1, 2]], [{ queryMs: 500 }, [0]]] as const) {
    const ended = await attempt(undefined, slow);
    assert.ok(ended.answer instanceof ApplicationFailure && ended.answer.type === pageContinues, String(ended.answer));
    assert.deepEqual([ended.pages, (await attempt(ended.places.at(-1))).pages], [read, [0, 1, 2, 3, 4, 5].slice(read.length).concat(last)]);
  }
  // Where nothing is found the chain is asked again, as somebody may have mended its Worker, and the pages already read are not.
  const silent = [startedWith(byCaller), completed, {}, {}];
  const nothing = await attempt(undefined, { read: silent });
  assert.deepEqual([nothing.answer, nothing.pages, nothing.asked], [failures[0], [0, 1, 2, 3], 1]);
  const again = await attempt(nothing.places.at(-1), { read: silent });
  assert.deepEqual([again.answer, again.pages, again.asked], [failures[0], [3], 1]);
  // Nothing but the instance can tell then, so an operator hears which one it is, also while the next attempt still reads.
  const { workflowId } = requests.readPopulationIntents;
  const namedBy = (places: readonly unknown[], nowMs = 1) => places.map((place) => silentIn("readPopulationIntents", place, nowMs)?.workflowId ?? null);
  assert.deepEqual([namedBy(nothing.places), namedBy(again.places)], [[null, null, null, workflowId], [workflowId]]);
  assert.deepEqual(namedBy(nothing.places, 3_600_000), [null, null, null, null], "nobody asked it for an hour");
  assert.deepEqual([...namedBy(whole.places), ...namedBy(cut.places)].filter((name) => name !== null), [], "one whose history tells what it threw is not named");
  const reading = await attempt(nothing.places.at(-1), { read: [startedWith(byCaller), completed, ...Array.from({ length: 6 }, () => ({}))], until: 1 });
  assert.deepEqual(namedBy(reading.places), [workflowId]);
  const { answer, asked: queries } = await attempt({ workflowId, seenMs: 1 });
  assert.deepEqual([answer, queries], [held, 1], "a name is no place in the history, so the instance is asked first");
});

// The server keeps a Signal that comes during a Workflow Task out of the history until that Task ends (Server 1.31.2, `closeTransactionPrepareEvents`).
test("the history of a chain whose Workflow Task began before the ingress asked is read once that Task ended, since the settlement may have come meanwhile", async () => {
  const taskStates = { scheduled: 1, started: 2 };
  const left: unknown[] = [];
  const read = (state: number, startedMs: number) => {
    const client = closedChain({ lastRun: new Map(), ledger: { get: () => { throw failures[0]!; } } as unknown as ReadonlyMap<string, unknown> }, "RUNNING");
    const { getHandle } = client.workflow;
    const startedTime = { seconds: { toNumber: () => Math.floor(startedMs / 1_000) }, nanos: startedMs % 1_000 * 1_000_000 };
    Object.assign(client.workflow, { getHandle: (workflowId: string) => ({ ...getHandle(workflowId),
      describe: async () => ({ ...await getHandle(workflowId).describe(), raw: { pendingWorkflowTask: { state, startedTime: state === taskStates.started ? startedTime : null } } }) }) });
    Object.assign(client.workflowService, { getWorkflowExecutionHistory: async () => ({ history: { events: [startedWith(handed), completed] }, nextPageToken: null }),
      getWorkflowExecutionHistoryReverse: async () => ({ history: { events: [completed] }, nextPageToken: null }) });
    const environment = new MockActivityEnvironment({ scheduledTimestampMs: 10_500 }, { client });
    environment.on("heartbeat", (place: unknown) => { left.push(place); });
    return environment.run(createPopulationActivities().readPopulationIntents, requests.readPopulationIntents);
  };
  await assert.rejects(read(taskStates.started, 10_500), failures[0]);
  assert.deepEqual(left, [{ workflowId: requests.readPopulationIntents.workflowId, seenMs: 1 }]);
  assert.deepEqual([await read(taskStates.started, 10_501), await read(taskStates.scheduled, 0)], [held, held]);
});

test("a last Run that Temporal removes while it is read is no evidence that it took nothing", async () => {
  const removedAfterwards = (args: unknown) => {
    let described = 0;
    const gone = () => Promise.reject(new WorkflowNotFoundError("workflow execution not found", "chain", "last"));
    return { withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
      options: { namespace: "default", loadedDataConverter: { payloadConverter: defaultPayloadConverter, payloadCodecs: [] } },
      workflow: { getHandle: () => ({ query: () => Promise.reject(failures[0]), executeUpdate: gone, getUpdateHandle: () => ({ result: gone }),
        describe: () => (described += 1) === 1 ? Promise.resolve({ runId: "last", status: { name: "TERMINATED", code: statusCodes.TERMINATED } }) : gone() }) },
      workflowService: { ...describes(statusOf("TERMINATED")).workflowService,
        getWorkflowExecutionHistory: async () => ({ history: { events: [startedWith(args), completed] }, nextPageToken: null }),
        getWorkflowExecutionHistoryReverse: () => Promise.reject(notHeld()) },
    } as unknown as Client;
  };
  const read = (name: "deliverInOrder" | "readPopulationIntents", args: unknown) => new MockActivityEnvironment(undefined, { client: removedAfterwards(args) })
    .run(createPopulationActivities()[name] as (request: unknown) => Promise<unknown>, requests[name]);
  await assert.rejects(read("deliverInOrder", bare), /removed the Run last of chain/u);
  await assert.rejects(read("readPopulationIntents", handed), /workflow not found/u, "the next attempt is told that the chain is gone");
  assert.deepEqual(await read("deliverInOrder", handed), alone(committed), "what an earlier Run did stands in the argument already read");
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
  assert.deepEqual(await environment.run(createPopulationActivities().deliverInOrder, requests.deliverInOrder), alone(committed));
  assert.deepEqual(told, [["a closed chain answered no Query; the server's records of its last Run answer in its place", requests.deliverInOrder.workflowId, failure]]);
});

test("the log names an instance that Temporal removed before the ingress asked for its Signals, since they reach nobody", async () => {
  const told: unknown[] = [];
  const silent = () => undefined;
  const absent = () => Promise.reject(new WorkflowNotFoundError("workflow not found", "chain", undefined));
  const client = { withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(), options: { namespace: "default" },
    workflow: { getHandle: () => ({ query: absent, describe: absent }) }, workflowService: { describeWorkflowExecution: () => Promise.reject(notHeld()) } } as unknown as Client;
  const environment = new MockActivityEnvironment(undefined, { client,
    logger: { log: silent, trace: silent, debug: silent, info: silent, warn: (message: string, about: Readonly<Record<string, unknown>>) => { told.push([message, about["workflowId"], about["revision"]]); }, error: silent } as never });
  assert.equal(await environment.run(createPopulationActivities().readPopulationIntents, requests.readPopulationIntents), null);
  const { workflowId, revision } = requests.readPopulationIntents;
  assert.deepEqual(told, [["Temporal holds an instance no more whose Signals were to be delivered; any not delivered before are lost", workflowId, revision]]);
});

test("the log says which mark an instance had passed that refused a delivery, and nothing where the delivery came to nothing or failed by itself", async () => {
  const told: unknown[] = [];
  const silent = () => undefined;
  const refusedWith = (code: string, detail: unknown) => new MockActivityEnvironment(undefined, {
    client: { withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(), workflow: { getHandle: () => ({ executeUpdate: () => Promise.reject(failedUpdate(ApplicationFailure.create({ message: code, type: "rejected", nonRetryable: true, details: [detail] }))) }) } } as unknown as Client,
    logger: { log: silent, trace: silent, debug: silent, info: silent, warn: (message: string, { workflowId, code: mark }: Readonly<Record<string, unknown>>) => { told.push([message, workflowId, mark]); }, error: silent } as never,
  }).run(createPopulationActivities().deliverInOrder, requests.deliverInOrder);
  const failed = (code: string) => ({ kind: "failed", failure: { tag: "unsupported", code } });
  const marks = ["host.capacity.updates", "host.capacity.history"];
  for (const code of marks) assert.deepEqual(await refusedWith(code, failed(code)), alone(failed(code)));
  for (const outcome of [{ kind: "skipped" }, failed("host.capacity.state")]) assert.deepEqual(await refusedWith(marks[1]!, outcome), alone(outcome));
  assert.deepEqual(told, marks.map((code) => ["a full instance refused a Message or a Signal", requests.deliverInOrder.workflowId, code]));
});

const lookup = { kind: "signal", address: {} };
const signalScan = { population: "p", action: { kind: "scanSignal", lookup, deployments: [], address: {}, variables: [], emitter: null }, from: null, openShards, silent: [] } as never;
const messageScan = { population: "p", action: { kind: "scanMessage", lookup, publication: {} }, from: null, openShards, silent: [] } as never;
const snapshotScan = { population: "p", action: { kind: "scanSnapshot", lookup, deployments: [], address: {}, variables: [], emitter: null, reach: 0 },
  from: null, want: 1, openShards } as never;
/** Every Activity that asks a registered chain whether it waits. */
const scans = [["askReceivers", signalScan], ["askReceivers", messageScan], ["readSnapshot", snapshotScan]] as const;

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
    getHandle: (workflowId: string) => ({
      describe: () => describing(workflowId, "COMPLETED"),
      query: async ({ name }: { readonly name: string }) => others.has(name) ? answered(name) : read(name),
      executeUpdate: () => Promise.reject(new WorkflowNotFoundError("closed", "chain", undefined)),
    }),
    executeUpdateWithStart: () => Promise.reject(new WorkflowExecutionAlreadyStartedError("started", "chain", "")),
  }, async (query) => others.has(query.name) ? { answered: answered(query.name) } : serve(query));
  const { options } = workflow as unknown as { readonly options: object };
  Object.defineProperty(workflow, "options", { get: () => { made += 1; return options; } });
  const service = describes(statusOf("COMPLETED"));
  const getWorkflowExecutionHistoryReverse = async () => ({ history: { events: [completed] }, nextPageToken: null });
  const client = { ...service, workflowService: { ...service.workflowService, getWorkflowExecutionHistoryReverse },
    withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(), workflow } as unknown as Client;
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
        await assert.rejects(run(name, request), ({ cause, message }: Error) =>
          cause instanceof Error && cause.name === "QueryRejectedError" && message === `chain did not answer: ${cause.message}`, status);
      }
      assert.deepEqual(asked.map(({ workflowId, rejectsClosed }) => [workflowId, rejectsClosed]), [["chain", true]]);
    }
  }
});

/** What the Activity `name` answers whose every call ends with `error`, and the lines it logs. */
function failing(name: keyof PopulationActivities, error: Error): { readonly answer: Promise<unknown>; readonly lines: readonly (readonly [string, unknown])[] } {
  const lines: (readonly [string, unknown])[] = [];
  const keep = (message: string, about?: unknown): void => { lines.push([message, about]); };
  const client = { ...describes(() => null), withAbortSignal: <R>(_signal: AbortSignal, fn: () => Promise<R>): Promise<R> => fn(),
    workflow: { getHandle: () => ({ executeUpdate: () => Promise.reject(error), query: () => Promise.reject(error) }) } } as unknown as Client;
  const environment = new MockActivityEnvironment(undefined, { client, logger: { log: keep, trace: keep, debug: keep, info: keep, warn: keep, error: keep } });
  return { answer: environment.run(createPopulationActivities()[name] as (request: unknown) => Promise<unknown>, requests[name]), lines };
}

/** The SDK's own, which it hands out by a client alone. This one never connects. */
const { failureConverter } = new Client({ connection: Connection.lazy() }).options.loadedDataConverter;

/** What the SDK sends Temporal of `error` and its causes, by their messages and in bytes. */
function sent(error: unknown): { readonly messages: readonly string[]; readonly bytes: number } {
  const failure = failureConverter.errorToFailure(error, defaultPayloadConverter);
  const messages: string[] = [];
  for (let cause: typeof failure | null | undefined = failure; cause; cause = cause.cause) messages.push(cause.message ?? "");
  return { messages, bytes: Buffer.byteLength(JSON.stringify(failure)) };
}

test("a write that a shard's Workflow does not take, and a deployment that does not answer, fail with the Workflow's name", async () => {
  const run = (name: keyof PopulationActivities, error: Error) => failing(name, error).answer;
  for (const [name, workflowId, gone] of [["registerAtShard", registryShardWorkflowId("p", 0), { lostShard: { kind: "registry", shard: 0 } }],
    ["writeShardRecords", keyShardWorkflowId("p", 0), { lostShard: { kind: "keys", shard: 0 } }],
    ["readDeployment", deploymentWorkflowId("p", requests.readDeployment.deploymentId), null]] as const) {
    const cause = new ServiceError("Failed to reach the Workflow");
    await assert.rejects(run(name, cause), (error: unknown) => error instanceof ApplicationFailure && !error.nonRetryable && error.cause?.name === cause.name && error.cause.message === cause.message &&
      error.message === `${workflowId} did not answer: Failed to reach the Workflow`, name);
    assert.deepEqual(await run(name, new WorkflowNotFoundError("closed", workflowId, undefined)), gone, `${name}: a Workflow that is gone is no silent one`);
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
  assert.deepEqual(await run("deliverInOrder", requests.deliverInOrder), alone({ kind: "committed" }));
  assert.deepEqual(await run("startPopulation", requests.startPopulation), alone({ kind: "committed" }));
  assert.deepEqual(await run("readPopulationIntents", requests.readPopulationIntents), { intents: [] });
  assert.deepEqual(read, ["recordedAnswer", "populationStartOutcome", "pendingIntents"]);
});

test("the failure that names the Workflow which gave no answer fits what the server keeps of a failure", async () => {
  // As deep as the host's calls were in a hosted run whose failures the server cut (53047596100, 2026-12-31).
  const from = (depth: number, make: () => Error): Error => depth === 0 ? make() : from(depth - 1, make);
  const timedOut = from(30, () => Object.assign(new Error("Timeout expired"), { code: 1, details: "Timeout expired", metadata: { get: () => [] } }));
  const { run } = oneChain(async () => { throw from(30, () => new ServiceError("Failed to query Workflow", { cause: timedOut })); });
  assert.ok(String(timedOut.stack).length > 1_000, "the inner failure has a trace as long as in the run");
  for (const [name, request] of scans) {
    const error = await run(name, request).then(() => assert.fail("it answered"), (failure: unknown) => failure);
    assert.deepEqual(sent(error).messages, ["chain did not answer: Failed to query Workflow", "Failed to query Workflow", "Timeout expired"]);
    assert.ok(sent(error).bytes < 3_000, `${name}: ${String(sent(error).bytes)} bytes`);
  }
});

test("a failure whose cause came from Temporal with a long trace fits as well", async () => {
  // The SDK keeps what it decoded and sends that again, whatever became of the error's own trace.
  const refused = failureConverter.failureToError({ message: "the shard cannot take it", stackTrace: "    at somewhere (workflow.js:1:1)\n".repeat(200),
    applicationFailureInfo: { type: "Broken" } }, defaultPayloadConverter);
  const error = await failing("registerAtShard", new WorkflowUpdateFailedError("Workflow Update failed", refused)).answer.then(() => assert.fail("it answered"), (failure: unknown) => failure);
  assert.deepEqual(sent(error).messages.slice(1), ["Workflow Update failed", "the shard cannot take it"]);
  assert.ok(sent(error).bytes < 3_000, `${String(sent(error).bytes)} bytes`);
});

test("the log says once where the cause arose, with no word of its message, and the caught error stays as it was", async () => {
  // The message of such an error quotes what could not be read.
  let caught: Error | undefined;
  try { JSON.parse('{"iban": DE00-secret'); } catch (error) { caught = error as Error; }
  caught!.message += "\n    at secret (never.js:1:1)";
  const { stack } = caught!;
  const { answer, lines } = failing("readDeployment", caught!);
  await assert.rejects(answer, /did not answer/u);
  assert.equal(caught!.stack, stack);
  // Beside the SDK's own line, which tells the failure as Temporal gets it.
  const own = lines.filter(([message]) => message.startsWith("where the causes"));
  assert.equal(own.length, 1);
  const line = JSON.stringify(own[0]);
  assert.match(line, /SyntaxError/u);
  assert.match(line, /population-activities\.test\.ts/u);
  assert.doesNotMatch(line, /secret|iban/u);
});
