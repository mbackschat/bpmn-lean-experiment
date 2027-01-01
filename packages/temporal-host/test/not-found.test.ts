/**
 * What a not-found decides. The SDK makes one error of the server's own word and of a proxy's that found nothing, so whatever nobody
 * could correct afterwards needs the server's word that the chain is absent, or that it closed; else the call is made again.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ScheduleNotFoundError, ServiceError, ValueError, WorkflowNotFoundError, type Client } from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { PopulationActivities } from "../src/population-contract.ts";
import { bareNotFound, describes, notHeld } from "./fixtures/described-chain.ts";
import { requests } from "./fixtures/population-requests.ts";
import { overQueryService } from "./fixtures/query-service.ts";

const load = async (name: string): Promise<unknown> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as unknown;
const { createPopulationActivities } = await load("population-activities") as typeof import("../src/population-activities.ts");
const { deploymentWorkflowId, processInstanceWorkflowId, populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { TimerClient } = await load("timer-client") as typeof import("../src/timer-client.ts");
const { TimerDriverState } = await load("timer-driver") as typeof import("../src/timer-driver.ts");
const { ScheduleClient } = await load("schedule-client") as typeof import("../src/schedule-client.ts");
const { textPage } = await load("capacity") as typeof import("../src/capacity.ts");
const { Scheduling } = await load("protocol") as typeof import("../src/protocol.ts");

/** What stands at an address: `unsaid` where nobody but a proxy answers. */
type Stands = "open" | "closed" | "absent" | "unsaid";
const statuses = { open: 1, closed: 5, absent: null } as const;

/** A client each of whose calls to a chain finds nothing, by what the server says of `at`; `answers` are Queries that are answered all the same. */
function findingNothing(at: (workflowId: string) => Stands, answers: Readonly<Record<string, unknown>> = {}): Client {
  const none = (workflowId: string) => Promise.reject(new WorkflowNotFoundError("workflow not found", workflowId, undefined));
  const statusOf = (workflowId: string): number | null => {
    const stands = at(workflowId);
    if (stands === "unsaid") throw bareNotFound();
    return statuses[stands];
  };
  const service = describes(statusOf);
  const workflow = overQueryService({
    getHandle: (workflowId: string) => ({
      query: ({ name }: { readonly name: string }) => name in answers ? Promise.resolve(answers[name]) : none(workflowId),
      executeUpdate: () => none(workflowId),
      signal: () => none(workflowId),
      getUpdateHandle: () => ({ result: () => none(workflowId) }),
      describe: () => {
        const stands = at(workflowId);
        return stands === "absent" || stands === "unsaid" ? none(workflowId) : Promise.resolve({ runId: "last",
          status: { name: stands === "open" ? "RUNNING" : "TERMINATED", code: statuses[stands] }, raw: { workflowExecutionInfo: { firstRunId: "first" } } });
      },
    }),
    start: () => Promise.reject(new Error("a record is started")),
  }, async ({ workflowId }) => none(workflowId));
  return {
    ...service, workflow,
    workflowService: { ...service.workflowService, getWorkflowExecutionHistory: async ({ execution }: { readonly execution: { readonly workflowId: string } }) => {
      throw at(execution.workflowId) === "unsaid" ? bareNotFound() : notHeld();
    }, getWorkflowExecutionHistoryReverse: async () => ({ history: { events: [{ workflowTaskCompletedEventAttributes: {} }] }, nextPageToken: null }) },
    withAbortSignal: <R>(_signal: AbortSignal, call: () => Promise<R>): Promise<R> => call(),
    withDeadline: <R>(_until: number, call: () => Promise<R>): Promise<R> => call(),
  } as unknown as Client;
}

const run = (name: keyof PopulationActivities, client: Client): Promise<unknown> => new MockActivityEnvironment({ taskQueue: "q" }, { client })
  .run(createPopulationActivities()[name] as (request: unknown) => Promise<unknown>, requests[name]);

/** What each Activity answers for a chain the server says is absent, and for one it says closed where that is an answer too. */
const decided: readonly (readonly [keyof PopulationActivities, absent: unknown, closed?: unknown])[] = [
  ["readPopulationIntents", null],
  ["deliverInOrder", { outcome: { kind: "gone" }, registration: null }],
  ["settlePopulationEmit", undefined],
  ["refuseRegistration", undefined, undefined],
  ["wakePopulationEmit", undefined, undefined],
  ["openShard", false, false],
  ["registerAtShard", { lostShard: { kind: "registry", shard: 0 } }, { lostShard: { kind: "registry", shard: 0 } }],
  ["writeShardRecords", { lostShard: { kind: "keys", shard: 0 } }, { lostShard: { kind: "keys", shard: 0 } }],
  ["readDeployment", null],
  ["readCommandRecord", null],
];

for (const [name, absent, ...closed] of decided) {
  test(`${name} takes a not-found for an answer only with the server's own word`, async () => {
    assert.deepEqual(await run(name, findingNothing(() => "absent")), absent, "absent");
    for (const answer of closed) assert.deepEqual(await run(name, findingNothing(() => "closed")), answer, "closed");
    await assert.rejects(run(name, findingNothing(() => "unsaid")), Error, "nobody but a proxy answers");
    // Nobody describes a command's record: its history's first Event is asked for, whose not-found has the detail itself.
    if (name !== "readCommandRecord") await assert.rejects(run(name, findingNothing(() => "open")), Error, "it runs");
  });
}

test("a start is refused for a lost deployment only where the server says that neither the deployment nor the instance is there", async () => {
  const { population, deploymentId, instanceId } = requests.startPopulation as { readonly population: string; readonly deploymentId: number; readonly instanceId: string };
  const [deployment, instance] = [deploymentWorkflowId(population, deploymentId), processInstanceWorkflowId(population, instanceId)];
  const started = (at: Readonly<Record<string, Stands>>) => run("startPopulation", findingNothing((workflowId) => at[workflowId] ?? assert.fail(workflowId)));
  assert.deepEqual(await started({ [deployment]: "absent", [instance]: "absent" }), { outcome: { kind: "deploymentLost" }, registration: null });
  for (const stands of ["open", "closed", "unsaid"] as const) await assert.rejects(started({ [deployment]: stands, [instance]: "absent" }), Error, `the deployment is ${stands}`);
  for (const stands of ["open", "unsaid"] as const) await assert.rejects(started({ [deployment]: "absent", [instance]: stands }), Error, `the instance is ${stands}`);
});

test("Signals of a closed chain count as owed only where the server says that no record settles them", async () => {
  const held = { instanceId: "I", intents: [{ address: "signal" }] };
  const read = (record: Stands) => run("readPopulationIntents",
    findingNothing((workflowId) => workflowId.startsWith("bpmn-settled-") ? record : "closed", { pendingIntents: textPage(held, 0) }));
  assert.deepEqual([await read("absent"), await read("closed")], [held, null]);
  await assert.rejects(read("unsaid"));
});

test("a date's order takes the population for gone only with the server's word, since that stops the driver for good", async () => {
  const { population } = requests.askForTimerDate as { readonly population: string };
  const asked = (ingress: Stands) => run("askForTimerDate", findingNothing((workflowId) => workflowId === populationIngressWorkflowId(population) ? ingress : "absent"));
  assert.deepEqual(await asked("absent"), { kind: "gone", code: "host.population.absent" });
  for (const stands of ["open", "unsaid"] as const) await assert.rejects(asked(stands), Error, stands);
});

test("a Timer driver and a firing count as missing only with the server's word", async () => {
  const name = { population: "p", deploymentId: 1, startEvent: "Start" };
  const timers = (stands: Stands) => new TimerClient(findingNothing(() => stands), "q", { scheduling: Scheduling.Durable, historyEventBudget: null });
  const order = { state: TimerDriverState.Replaced, revision: 1 } as const;
  assert.deepEqual([await timers("absent").order(name, order), await timers("absent").read(name)], [null, null]);
  await assert.rejects(timers("unsaid").order(name, order));
  await assert.rejects(timers("unsaid").read(name));
  assert.equal(await new ScheduleClient(findingNothing(() => "absent"), "q").firing("firing"), null);
  await assert.rejects(new ScheduleClient(findingNothing(() => "unsaid"), "q").firing("firing"));
});

test("a firing whose answer cannot be read has none for good, and one that the server did not hand out is asked for again", async () => {
  const reading = (stands: Stands, error: Error) => {
    const client = findingNothing(() => stands);
    const handle = { describe: async () => ({ status: { name: "COMPLETED" } }), result: () => Promise.reject(error) };
    return new ScheduleClient({ ...client, workflow: { getHandle: () => handle } } as unknown as Client, "q").firing("firing");
  };
  for (const undecodable of [new ValueError("Unknown encoding: other"), new SyntaxError("Unexpected token")]) {
    assert.deepEqual(await reading("closed", undecodable), { kind: "failed", evidence: "The firing Workflow's answer cannot be read." });
  }
  await assert.rejects(reading("closed", new ServiceError("Failed to get Workflow execution history")), ServiceError);
  const forgotten = new WorkflowNotFoundError("workflow not found", "firing", undefined);
  assert.equal(await reading("absent", forgotten), null, "deleted between the two reads");
  await assert.rejects(reading("unsaid", forgotten));
});

test("a Schedule counts as missing or deleted only with the server's word, since its row is given up and it would go on firing", async () => {
  const schedules = (stands: Stands) => {
    const none = () => Promise.reject(new ScheduleNotFoundError("workflow not found", "schedule"));
    return new ScheduleClient({
      options: { namespace: "default" },
      schedule: { getHandle: () => ({ describe: none, delete: none }) },
      workflowService: { describeSchedule: async () => {
        if (stands === "open") return {};
        throw stands === "absent" ? notHeld() : bareNotFound();
      } },
    } as unknown as Client, "q");
  };
  assert.deepEqual([await schedules("absent").describe("schedule"), await schedules("absent").delete("schedule")], [null, undefined]);
  for (const stands of ["open", "unsaid"] as const) {
    await assert.rejects(schedules(stands).describe("schedule"), Error, stands);
    await assert.rejects(schedules(stands).delete("schedule"), Error, stands);
  }
});
