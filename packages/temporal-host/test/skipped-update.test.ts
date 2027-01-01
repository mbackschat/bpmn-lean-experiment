/**
 * What becomes of an Update that the SDK's core skipped (TD-012): the server ends it with a failure that says so, nothing was
 * carried out, and the same Update is sent again. The clients do so within one call, an Activity by its repeats. The Temporal
 * client here is a stub, but for the one that shows in which form the SDK hands on the server's failure.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure, Client, WorkflowUpdateFailedError } from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { JsonValue } from "../src/port.ts";
import { describes } from "./fixtures/described-chain.ts";
import { requests } from "./fixtures/population-requests.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { sendingBefore } = await load("send-limit") as typeof import("../src/send-limit.ts");
const { textPage } = await load("capacity") as typeof import("../src/capacity.ts");
const { NotTakenError } = await load("not-taken") as typeof import("../src/not-taken.ts");
const { createPopulationActivities } = await load("population-activities") as typeof import("../src/population-activities.ts");
const { inputUpdateId } = await load("population-address") as typeof import("../src/population-address.ts");
const { PopulationClient } = await load("population-client") as typeof import("../src/population-client.ts");
const { TimerClient } = await load("timer-client") as typeof import("../src/timer-client.ts");
const { TimerDriverState } = await load("timer-driver") as typeof import("../src/timer-driver.ts");
const { currentTransmissions } = await load("transmissions") as typeof import("../src/transmissions.ts");
const { updateSkipped } = await load("skipped-update") as typeof import("../src/skipped-update.ts");

const failure = (type: string) => new WorkflowUpdateFailedError("Workflow Update failed", ApplicationFailure.create({
  message: "Workflow Update is rejected because it wasn't processed by worker.", type, nonRetryable: true }));
const skipped = failure("UnprocessedUpdate");
const code = "host.worker.inputSkipped";
const notTaken = (error: unknown): boolean => error instanceof NotTakenError && error.code === code;
const config = { scheduling: "durable", historyEventBudget: null } as never;

type Sent = Readonly<{ update: string; updateId: string | undefined; runId: string | undefined }>;
/**
 * A client whose first `skips` Updates are skipped and whose later ones answer `answer`; `lost` has the connection record that
 * an earlier transmission of the call was not answered, and `remembered` is what the chain's ledger holds of the input.
 */
function skipping(skips: number, answer: unknown, { lost = false, remembered = null as unknown } = {}) {
  const sent: Sent[] = [];
  const told = (update: { readonly name: string }, updateId: string | undefined, runId?: string): Promise<unknown> => {
    currentTransmissions()?.seen();
    if (lost) currentTransmissions()?.unanswered();
    sent.push({ update: update.name, updateId, runId });
    return sent.length <= skips ? Promise.reject(skipped) : Promise.resolve(answer);
  };
  type Options = Readonly<{ updateId?: string }>;
  const accepted = (update: { readonly name: string }, { updateId }: Options, runId?: string) => {
    const outcome = told(update, updateId, runId);
    outcome.catch(() => undefined);
    return Promise.resolve({ updateId: updateId ?? "of the SDK", workflowRunId: "R", result: () => outcome });
  };
  const calling = <T>(_given: unknown, call: () => Promise<T>): Promise<T> => call();
  const client = { ...describes(() => 1), withDeadline: calling, withAbortSignal: calling, workflow: {
    getHandle: (_workflowId: string, runId?: string) => ({
      describe: async () => ({ runId: "R", status: { name: "RUNNING", code: 1 }, raw: { workflowExecutionInfo: { firstRunId: "R" } } }),
      startUpdate: (update: { readonly name: string }, options: Options) => accepted(update, options, runId),
      executeUpdate: (update: { readonly name: string }, options: Options) => told(update, options.updateId, runId),
      query: async ({ name }: { readonly name: string }) => name === "recordedAnswer" ? textPage(remembered as JsonValue, 0)
        : name === "hostView" ? textPage({ revision: 4, view: { status: "running" }, halt: null, owed: null, firstRunId: "R", startAnswered: false }, 0)
        : name === "keyShardRequest" ? { record: null } : name === "program" ? {} : { kind: "unknown" },
    }),
    startUpdateWithStart: (update: { readonly name: string }, options: Options) => accepted(update, options),
    executeUpdateWithStart: (update: { readonly name: string }, options: Options) => told(update, options.updateId),
  } } as unknown as Client;
  return { client, sent };
}

/** The Updates whose sender gives them no ID, so that the SDK draws another one each time. */
const unnamed: ReadonlySet<string> = new Set(["registerDeployment", "timerOrder", "emitWake", "keyShardWrite"]);
/** That `sent` is one Update, sent `times` times, under one ID where it has one. */
const oneUpdate = (sent: readonly Sent[], times: number, label: string): void => {
  assert.equal(sent.length, times, label);
  assert.ok(sent.every(({ update, updateId, runId }) => update === sent[0]!.update && typeof updateId === (unnamed.has(update) ? "undefined" : "string") && updateId === sent[0]!.updateId && runId === sent[0]!.runId),
    `${label}: ${JSON.stringify(sent)}`);
};

test("the SDK's own client hands on the server's word that an Update was skipped in the form that is looked for", async () => {
  const client = new Client({ connection: { workflowService: { updateWorkflowExecution: async () => ({
    stage: 3, updateRef: { workflowExecution: { workflowId: "W", runId: "R" }, updateId: "u" },
    outcome: { failure: { message: "not processed", source: "Server", applicationFailureInfo: { type: "UnprocessedUpdate", nonRetryable: true } } },
  }) } } as never });
  const error = await client.workflow.getHandle("W").executeUpdate("u").then(() => null, (failed: unknown) => failed);
  assert.ok(updateSkipped(error), String(error));
  for (const other of [failure("rejected"), failure("AcceptedUpdateCompletedWorkflow"), new WorkflowUpdateFailedError("failed", undefined), new Error("UnprocessedUpdate")]) assert.ok(!updateSkipped(other));
});

const stimulus = { kind: "command", commandId: "c" };
const committed = { outcome: "committed", code: null, revision: 7 };
const held = { life: "R", number: 1, occurrence: { processInstanceId: "I", elementId: "S", activation: 1 }, commandId: "r" };
const inputs: Readonly<Record<string, readonly [(client: Client) => Promise<unknown>, unknown]>> = {
  command: [(client) => new ProcessClient(client, "q").command("W", stimulus, "a name"), committed],
  "command without a name": [(client) => new ProcessClient(client, "q").command("W", stimulus), committed],
  deliver: [(client) => new ProcessClient(client, "q").deliver("W", stimulus), committed],
  timerFire: [(client) => new ProcessClient(client, "q").timerFire("W", stimulus), committed],
  effectResult: [(client) => new ProcessClient(client, "q").effectResult("W", stimulus), committed],
  releaseHold: [(client) => new ProcessClient(client, "q").release("W", held, Infinity), { kind: "released" }],
  populationCommand: [async (client) => new PopulationClient(client, "P", config, 0).submit("broadcast", { commandId: "b" }), { kind: "pending" }],
  registerDeployment: [(client) => new PopulationClient(client, "P", config, 0).registerDeployment({ deploymentRequestId: "d", label: null, digest: "d", program: {} }), { deploymentId: 1 }],
  timerOrder: [(client) => new TimerClient(client, "q", config).order({ population: "P", deploymentId: 1, startEvent: "S" }, { state: TimerDriverState.Held, revision: 2 }), { taken: true, view: null }],
};

test("a client sends an Update that was skipped again, under its ID where it has one, and its caller hears the answer alone", async () => {
  for (const [name, [send, answer]] of Object.entries(inputs)) {
    const { client, sent } = skipping(1, answer);
    assert.deepEqual(await send(client), answer, name);
    oneUpdate(sent, 2, name);
  }
});

test("an Update that is skipped each time is told as not taken after few times", async () => {
  await Promise.all(Object.entries(inputs).map(async ([name, [send, answer]]) => {
    const { client, sent } = skipping(Infinity, answer);
    await assert.rejects(send(client), notTaken, name);
    oneUpdate(sent, 4, name);
  }));
});

test("a skipped input is told as not taken only where no earlier transmission can be taken and the chain remembers none", async () => {
  const lost = skipping(Infinity, committed, { lost: true });
  await assert.rejects(new ProcessClient(lost.client, "q").command("W", stimulus, "a name"), (error: Error) => !(error instanceof NotTakenError) && /may still be taken/u.test(error.message));
  const known = skipping(Infinity, committed, { remembered: committed });
  await assert.rejects(new ProcessClient(known.client, "q").command("W", stimulus, inputUpdateId("command", stimulus)),
    (error: Error) => !(error instanceof NotTakenError) && /still owed/u.test(error.message));
});

test("nothing is sent again once the time of the caller, or of the work it belongs to, is over", async () => {
  const { client, sent } = skipping(Infinity, committed);
  await assert.rejects(new ProcessClient(client, "q").command("W", stimulus, "a name", Date.now() + 90), notTaken);
  oneUpdate(sent, 1, "command");
  const within = skipping(Infinity, committed);
  await assert.rejects(sendingBefore(Date.now() + 90, () => new ProcessClient(within.client, "q").command("W", stimulus, "a name")), notTaken);
  oneUpdate(within.sent, 1, "the time of the work it belongs to");
});

test("a start whose question was skipped asks the Run it began again, and starts nothing a second time", async () => {
  const request = { workflowId: "W", program: {}, config, start: { kind: "start" } };
  const once = skipping(1, 5);
  assert.deepEqual(await new ProcessClient(once.client, "q").start(request), { outcome: "committed", code: null, revision: 5 });
  assert.deepEqual(once.sent.map(({ update, runId }) => [update, runId]), [["settle", undefined], ["settle", "R"]]);
  assert.equal(once.sent[1]!.updateId, "of the SDK", "the ID that the start's own question had");
  await assert.rejects(new ProcessClient(skipping(Infinity, 5).client, "q").start(request), /not confirmed/u);
});

const senders = ["deliverInOrder", "startPopulation", "registerPopulation", "offerEmit", "openShard", "registerAtShard", "writeShardRecords"] as const;

// The server repeats an attempt unless its outermost failure forbids it, which only an `ApplicationFailure` can.
test("an Activity whose Update was skipped fails as one that Temporal repeats, and its repeat sends the same Update", async () => {
  const activities = createPopulationActivities() as unknown as Readonly<Record<string, (request: object) => Promise<unknown>>>;
  for (const name of senders) {
    const { client, sent } = skipping(1, { outcome: { kind: "committed" }, handOver: null });
    const attempt = () => new MockActivityEnvironment(undefined, { client }).run(activities[name]!, requests[name]);
    const failed = await attempt().then((answer) => assert.fail(`${name} answered ${JSON.stringify(answer)}`), (error: unknown) => error);
    assert.ok(!(failed instanceof ApplicationFailure && failed.nonRetryable === true), `${name}: ${String(failed)}`);
    await attempt();
    oneUpdate(sent, 2, name);
  }
});

// Temporal makes no second attempt of this one.
test("a wake that was skipped is sent again within its one attempt", async () => {
  const { client, sent } = skipping(1, null);
  await new MockActivityEnvironment({ currentAttemptScheduledTimestampMs: Date.now() }, { client })
    .run(createPopulationActivities().wakePopulationEmit, requests.wakePopulationEmit);
  oneUpdate(sent, 2, "emitWake");
});
