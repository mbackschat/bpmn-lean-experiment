/** Setting up an engine deployment's population, against a client that answers as Temporal does ([module](../src/population-setup.ts)). */
import assert from "node:assert/strict";
import { test } from "node:test";

import { NamespaceNotFoundError, ScheduleNotFoundError, WorkflowNotFoundError, type Client } from "@temporalio/client";

import { bareNotFound, describes, notHeld } from "./fixtures/described-chain.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { setUpEnginePopulation, setUpFreshEnginePopulation } = await load("population-setup") as typeof import("../src/population-setup.ts");

interface Server {
  /** The name the population is set up on; by default one that Temporal cannot be asked for exactly. */
  readonly taskQueue?: string;
  /** What Temporal says of the ingress; none when absent. */
  readonly ingress?: string;
  /** The Task Queues of the Workflows that Temporal lists, one to a page. */
  readonly workflows?: readonly string[];
  /** Whether another program begins the ingress, a Workflow more, once this one saw none. */
  readonly rival?: boolean;
  /** The Task Queue of each Schedule, by its identifier, and the type of the Workflow it starts. */
  readonly schedules?: Readonly<Record<string, readonly [type: string, taskQueue: string]>>;
  /** What the service answers for a listed Schedule that its description does not find. */
  readonly unfound?: () => Error;
  /** How many starts find no Namespace. */
  readonly unknown?: number;
}

function served({ taskQueue: name = 'a "queue"', ingress, workflows = [], schedules = {}, unknown = 0, rival = false, unfound }: Server) {
  const asked: string[] = [];
  const pageSizes: (number | null)[] = [];
  let [starts, status] = [0, ingress];
  const client = {
    withDeadline: <R>(deadline: number, call: () => Promise<R>): Promise<R> => {
      assert.ok(deadline <= Date.now() + 60_000);
      return call();
    },
    workflow: {
      start: async () => {
        starts += 1;
        if (starts <= unknown) throw new NamespaceNotFoundError("evaluation");
        asked.push("start");
        return { firstExecutionRunId: "first" };
      },
      getHandle: (workflowId: string, runId?: string) => ({
        describe: async () => {
          if (status === undefined) throw new WorkflowNotFoundError("none", workflowId, undefined);
          return { status: { name: status }, runId: "first", raw: { workflowExecutionInfo: { firstRunId: "first" } } };
        },
        signal: async () => void asked.push(`open ${String(runId)}`),
      }),
    },
    options: { namespace: "default" },
    workflowService: {
      ...describes(() => status === undefined ? null : 1).workflowService,
      describeSchedule: () => Promise.reject(unfound?.() ?? assert.fail("a Schedule that is found is not asked for twice")),
      listWorkflowExecutions: async ({ query, pageSize, nextPageToken }: { query: string; pageSize: number | null; nextPageToken: Uint8Array | null }) => {
        pageSizes.push(pageSize);
        if (nextPageToken === null) asked.push(query);
        if (rival) status = "RUNNING";
        const listed = rival ? [name] : workflows;
        const at = nextPageToken?.[0] ?? 0;
        return { executions: listed.slice(at, at + 1).map((taskQueue) => ({ taskQueue })), nextPageToken: at + 1 < listed.length ? Uint8Array.of(at + 1) : new Uint8Array() };
      },
    },
    schedule: {
      list: async function* () {
        for (const [scheduleId, [workflowType]] of Object.entries(schedules)) yield { scheduleId, action: { workflowType } };
      },
      getHandle: (scheduleId: string) => ({ describe: async () => {
        asked.push(`describe ${scheduleId}`);
        if (unfound !== undefined) throw new ScheduleNotFoundError("workflow not found", scheduleId);
        return { action: { taskQueue: schedules[scheduleId]![1] } };
      } }),
    },
  } as unknown as Client;
  return { asked, pageSizes, setUp: () => setUpEnginePopulation(client, name), afresh: () => setUpFreshEnginePopulation(client, "queue") };
}

const free = 'TaskQueue STARTS_WITH "a "';

test("a population is set up on a Task Queue that nothing uses, whatever other Schedules there are", async () => {
  const { asked, setUp } = served({ workflows: ['a "queue', "a "], schedules: { foreign: ["other", 'a "queue"'], ours: ["runTimerStartFiring", "another"] } });
  await setUp();
  assert.deepEqual(asked, [free, "describe ours", "start", "open first"]);
});

test("a Task Queue with a Workflow or a Schedule of an earlier population is refused before anything starts", async () => {
  const left = served({ workflows: ["a ", 'a "queue"'] });
  await assert.rejects(left.setUp(), /not free for a new population: Temporal holds Workflows/u);
  assert.deepEqual(left.asked, [free]);
  const scheduled = served({ schedules: { ours: ["runTimerStartFiring", 'a "queue"'] } });
  await assert.rejects(scheduled.setUp(), /Schedule ours starts a Workflow/u);
  assert.deepEqual(scheduled.asked, [free, "describe ours"]);
});

test("a listed Schedule that is not found leaves the name free only once the server says that it is gone", async () => {
  const schedules = { ours: ["runTimerStartFiring", 'a "queue"'] } as const;
  await served({ schedules, unfound: notHeld }).setUp();
  const unsaid = served({ schedules, unfound: bareNotFound });
  await assert.rejects(unsaid.setUp(), /workflow not found/u);
  assert.deepEqual(unsaid.asked, [free, "describe ours"]);
});

test("one Workflow answers for a name that is asked for exactly, and a full page is read where rows of others may come", async () => {
  const exact = served({ taskQueue: "queue", workflows: ["queue", "queue"] });
  await assert.rejects(exact.setUp(), /not free for a new population: Temporal holds Workflows/u);
  assert.deepEqual([exact.asked, exact.pageSizes], [['TaskQueue = "queue"'], [1]]);
  const other = served({ workflows: ["a "] });
  await other.setUp();
  assert.deepEqual(other.pageSizes, [null]);
});

test("a population that is there needs no free name, and one that ended is refused", async () => {
  const there = served({ ingress: "RUNNING", workflows: ['a "queue"'] });
  await there.setUp();
  assert.deepEqual(there.asked, ["start", "open first"]);
  const ended = served({ ingress: "TERMINATED", workflows: ['a "queue"'] });
  await assert.rejects(ended.setUp(), { name: "PopulationGoneError", code: "host.population.ended" });
  assert.deepEqual(ended.asked, []);
});

test("a population that another program begins at the same time is finished and not taken for an earlier one", async () => {
  const { asked, setUp } = served({ rival: true });
  await setUp();
  assert.deepEqual(asked, [free, "start", "open first"]);
});

test("a Namespace registered just before is asked again while the server does not know it", async () => {
  const { asked, afresh } = served({ unknown: 1 });
  await afresh();
  assert.deepEqual(asked, ["start", "open first"]);
});
