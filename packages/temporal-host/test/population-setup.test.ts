/** Setting up an engine deployment's population, against a client that answers as Temporal does ([module](../src/population-setup.ts)). */
import assert from "node:assert/strict";
import { test } from "node:test";

import { NamespaceNotFoundError, WorkflowNotFoundError, type Client } from "@temporalio/client";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { setUpEnginePopulation, setUpFreshEnginePopulation } = await load("population-setup") as typeof import("../src/population-setup.ts");

interface Server {
  /** What Temporal says of the ingress; none when absent. */
  readonly ingress?: string;
  readonly workflows?: number;
  /** Whether another program begins the ingress, a Workflow more, once this one saw none. */
  readonly rival?: boolean;
  /** The Task Queue of each Schedule, by its identifier, and the type of the Workflow it starts. */
  readonly schedules?: Readonly<Record<string, readonly [type: string, taskQueue: string]>>;
  /** How many starts find no Namespace. */
  readonly unknown?: number;
}

function served({ ingress, workflows = 0, schedules = {}, unknown = 0, rival = false }: Server) {
  const asked: string[] = [];
  let [starts, status] = [0, ingress];
  const client = {
    withDeadline: <R>(deadline: number, call: () => Promise<R>): Promise<R> => {
      assert.ok(deadline <= Date.now() + 60_000);
      return call();
    },
    workflow: {
      count: async (query: string) => {
        asked.push(query);
        if (rival) status = "RUNNING";
        return { count: workflows + (rival ? 1 : 0) };
      },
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
    schedule: {
      list: async function* () {
        for (const [scheduleId, [workflowType]] of Object.entries(schedules)) yield { scheduleId, action: { workflowType } };
      },
      getHandle: (scheduleId: string) => ({ describe: async () => {
        asked.push(`describe ${scheduleId}`);
        return { action: { taskQueue: schedules[scheduleId]![1] } };
      } }),
    },
  } as unknown as Client;
  return { asked, setUp: () => setUpEnginePopulation(client, 'a "queue"', 30_000), afresh: () => setUpFreshEnginePopulation(client, "queue", 30_000) };
}

const free = 'TaskQueue = "a \\"queue\\""';

test("a population is set up on a Task Queue that nothing uses, whatever other Schedules there are", async () => {
  const { asked, setUp } = served({ schedules: { foreign: ["other", 'a "queue"'], ours: ["runTimerStartFiring", "another"] } });
  await setUp();
  assert.deepEqual(asked, [free, "describe ours", "start", "open first"]);
});

test("a Task Queue with a Workflow or a Schedule of an earlier population is refused before anything starts", async () => {
  const left = served({ workflows: 2 });
  await assert.rejects(left.setUp(), /not free for a new population: Temporal holds 2 Workflows/u);
  assert.deepEqual(left.asked, [free]);
  const scheduled = served({ schedules: { ours: ["runTimerStartFiring", 'a "queue"'] } });
  await assert.rejects(scheduled.setUp(), /Schedule ours starts a Workflow/u);
  assert.deepEqual(scheduled.asked, [free, "describe ours"]);
});

test("a population that is there needs no free name, and one that ended is refused", async () => {
  const there = served({ ingress: "RUNNING", workflows: 9 });
  await there.setUp();
  assert.deepEqual(there.asked, ["start", "open first"]);
  const ended = served({ ingress: "TERMINATED", workflows: 9 });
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
