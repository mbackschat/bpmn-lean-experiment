/**
 * A trial that is never merged: how soon a real Temporal server's list of running Workflows shows that an instance took a step,
 * and how long one reading of the whole list takes, at 500 and at 5,000 running instances. It prints numbers and judges none.
 *
 * Written down before the first run. The lists of Product 2 can learn from this list which instances changed if
 *  1. the list shows a mark within 1 s in the median and within 5 s in 99 of 100 cases, counted from the arrival of the step's
 *     answer, at both sizes, at rest and at 20 steps a second, and every mark within 60 s;
 *  2. one reading of the whole list takes less than 0.5 s at 500 and less than 2 s at 5,000 in the median, and none of those made
 *     every five seconds under load takes longer than the five seconds;
 *  3. under load, 95 of 100 steps that meet such a reading are answered within twice the time that 95 of 100 others need,
 *     for this server has one connection to SQLite for the list and the instances alike (`SetMaxOpenConns(1)`,
 *     `sqlplugin/sqlite/plugin.go`, Server 1.31.2);
 *  4. a step with the mark takes at most a tenth longer than one without in the median, and leaves one Event more;
 *  5. a refused question leaves no Event, and the mark of one Run never becomes smaller.
 * If 1 fails, the changes have to come another way. If only 2 or 3 fails at 5,000, the design holds up to a size between.
 * If wanted steps could not be sent or answered, the run says so and proves nothing about that size.
 *
 * The server is the one of the evaluation edition: `start-dev` with a file. It allows 100 questions for the list a second where a
 * server of a customer's own allows ten (`frontend.namespaceRPS.visibility`). It says nothing about PostgreSQL or Elasticsearch.
 */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test, type TestContext } from "node:test";
import { setTimeout as delay } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { DefaultLogger, Worker, bundleWorkflowCode } from "@temporalio/worker";

import { ProcessClient } from "@bpmn-lean/temporal-host/client";
import type { ListedChains } from "@bpmn-lean/temporal-host/host";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";

import { RollMemo, roll, runProcess, step } from "./fixtures/marked-workflows.ts";

const taskQueue = "change-mark";
const unattended = "change-mark-unattended";
/** The whole file ends by itself: no part begins or goes on after this moment. */
const over = Date.now() + 480_000;
const until = (ms: number): number => Math.min(over, Date.now() + ms);
/** Of the size of what the engine notes at a start: its intent's digest, the definition's names and digest, the instance. */
const startMemo = { definition: { ref: "x".repeat(300) }, intent: { protocol: "x".repeat(30), intentSha256: "0".repeat(64) }, processInstanceId: "x".repeat(60) };

let environment: TestWorkflowEnvironment;
let processes: ProcessClient;
let worker: Worker;
let polling: Promise<void>;
let folder: string;
const instances: string[] = [];

before(async () => {
  folder = await mkdtemp(join(tmpdir(), "change-mark-"));
  environment = await createCachedLocalEnvironment({ identity: "change-mark", serverArguments: ["--db-filename", join(folder, "temporal.db")],
    downloadDirectory: fileURLToPath(new URL("../../../.cache/temporal-cli/", import.meta.url)) });
  const workflowBundle = await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("fixtures/marked-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR") });
  worker = await Worker.create({ connection: environment.nativeConnection, taskQueue, workflowBundle });
  polling = worker.run();
  processes = new ProcessClient(environment.client, taskQueue);
}, { timeout: 60_000 });

after(async () => {
  worker.shutdown();
  await polling;
  await environment.teardown();
  await rm(folder, { recursive: true, force: true });
}, { timeout: 60_000 });

function spread(times: readonly number[]): string {
  if (times.length === 0) return "none";
  const sorted = [...times].sort((left, right) => left - right);
  const at = (share: number): string => (sorted[Math.min(sorted.length - 1, Math.ceil(sorted.length * share) - 1)] ?? NaN).toFixed(0);
  return `${String(times.length)} of them, median ${at(0.5)}, 95 % ${at(0.95)}, 99 % ${at(0.99)}, longest ${at(1)} ms`;
}
const messageOf = (error: unknown): string => {
  const { message, cause } = error as Error;
  return cause instanceof Error ? `${message}: ${cause.message}` : message;
};

const begin = async (workflowId: string, marked: boolean): Promise<void> => {
  await environment.client.workflow.start(runProcess, { workflowId, taskQueue, args: [marked], memo: startMemo });
};
const take = async (workflowId: string): Promise<Readonly<{ mark: number; sent: number; answered: number }>> => {
  const sent = performance.now();
  const mark = await environment.client.workflow.getHandle(workflowId).executeUpdate(step, { args: [false] });
  return { mark, sent, answered: performance.now() };
};

type Entry = Readonly<{ workflowId: string; runId: string; mark: number | null; members: readonly string[] }>;
/** What the list says now of the running ones among `ids`. */
async function entries(ids: readonly string[]): Promise<readonly Entry[]> {
  const { executions } = await environment.client.workflowService.listWorkflowExecutions({
    namespace: environment.client.options.namespace, pageSize: 1_000,
    query: `ExecutionStatus = "Running" AND WorkflowId IN (${ids.map((id) => `"${id}"`).join(", ")})`,
  });
  return (executions ?? []).map(({ execution, memo }) => {
    const data = memo?.fields?.["mark"]?.data;
    return { workflowId: execution?.workflowId ?? "", runId: execution?.runId ?? "", members: Object.keys(memo?.fields ?? {}).sort(),
      mark: data == null ? null : JSON.parse(Buffer.from(data).toString("utf8")) as number };
  });
}

/** Asks the list again and again for the instances whose steps it has not shown yet. One question covers up to 100 of them. */
class Watch {
  readonly delays: number[] = [];
  readonly #waiting = new Map<string, { mark: number; answered: number }[]>();
  readonly #seen = new Map<string, number>();
  readonly #pauses: number[] = [];
  readonly #errors: string[] = [];
  #back = 0;
  #stopped = false;
  readonly #running = this.#run();

  expect(workflowId: string, mark: number, answered: number): void {
    this.#waiting.set(workflowId, [...this.#waiting.get(workflowId) ?? [], { mark, answered }]);
  }

  async end(deadline: number): Promise<string> {
    while (this.#waiting.size > 0 && Date.now() < deadline) await delay(50);
    this.#stopped = true;
    await this.#running;
    const unseen = [...this.#waiting.values()].flat().map(({ answered }) => performance.now() - answered);
    return `${spread(this.delays)}; never seen: ${String(unseen.length)}${unseen.length === 0 ? "" : ` (waited for ${spread(unseen)})`}; marks that became smaller: ${String(this.#back)}; `
      + `looked every: ${spread(this.#pauses)}; questions that failed: ${String(this.#errors.length)} ${this.#errors[0] ?? ""}`;
  }

  async #run(): Promise<void> {
    let last: number | null = null;
    while (!this.#stopped && Date.now() < over) {
      const ids = [...this.#waiting.keys()].slice(0, 100);
      if (ids.length === 0) {
        last = null;
        await delay(5);
        continue;
      }
      try {
        const listed = await entries(ids);
        const now = performance.now();
        if (last !== null) this.#pauses.push(now - last);
        last = now;
        for (const { workflowId, runId, mark } of listed) if (mark !== null) this.#show(workflowId, runId, mark, now);
      } catch (error) {
        this.#errors.push(messageOf(error));
      }
      await delay(20);
    }
  }

  #show(workflowId: string, runId: string, mark: number, now: number): void {
    if (mark < (this.#seen.get(runId) ?? 0)) this.#back += 1;
    this.#seen.set(runId, mark);
    const waiting = this.#waiting.get(workflowId) ?? [];
    for (const { mark: expected, answered } of waiting) if (expected <= mark) this.delays.push(now - answered);
    const left = waiting.filter(({ mark: expected }) => expected > mark);
    if (left.length === 0) this.#waiting.delete(workflowId);
    else this.#waiting.set(workflowId, left);
  }
}

/** One reading of the whole list as `engineInstancesSince` makes it, 500 on a page. */
async function wholeList(): Promise<Readonly<{ from: number; to: number; count: number; marked: number }>> {
  const from = performance.now();
  let [count, marked] = [0, 0];
  let page: string | null = null;
  do {
    const answer: ListedChains = await processes.instancesSince(taskQueue, null, page, true);
    count += answer.chains.length;
    marked += answer.chains.filter(({ memo }) => typeof memo?.["mark"] === "number").length;
    page = answer.next;
  } while (page !== null && Date.now() < over);
  return { from, to: performance.now(), count, marked };
}

async function fill(t: TestContext, target: number, deadline: number): Promise<void> {
  const [had, from] = [instances.length, performance.now()];
  let next = had;
  await Promise.all(Array.from({ length: 40 }, async () => {
    while (next < target && Date.now() < deadline) {
      const id = `measured-${String(next++)}`;
      await begin(id, true);
      instances.push(id);
    }
  }));
  const filled = performance.now();
  t.diagnostic(`started ${String(instances.length - had)} in ${((filled - from) / 1_000).toFixed(1)} s, now ${String(instances.length)} of the wanted ${String(target)}`);
  let listed = await wholeList();
  while (listed.marked < instances.length && Date.now() < deadline) {
    await delay(200);
    listed = await wholeList();
  }
  t.diagnostic(`${String(listed.to - filled | 0)} ms after the last start the list held ${String(listed.count)}, ${String(listed.marked)} of them with a mark`);
}

async function reading(t: TestContext): Promise<void> {
  const deadline = until(45_000);
  const [times, counts] = [[] as number[], new Set<number>()];
  while (times.length < 20 && Date.now() < deadline) {
    const { from, to, count } = await wholeList();
    times.push(to - from);
    counts.add(count);
  }
  t.diagnostic(`the whole list (${[...counts].join(" or ")} entries), nothing else under way: ${spread(times)}`);
}

/** `count` steps, `everyMs` apart, whether or not those before are answered; with `feed` the whole list is read every five seconds beside them. */
async function steps(t: TestContext, name: string, count: number, everyMs: number, feed: boolean): Promise<void> {
  const deadline = until(count * everyMs + 10_000);
  const watch = new Watch();
  const readings: Readonly<{ from: number; to: number }>[] = [];
  const taken: Readonly<{ sent: number; answered: number }>[] = [];
  const failures: string[] = [];
  const under = { way: 0, done: false };
  let unsent = 0;
  const feeding = (async () => {
    while (feed && !under.done && Date.now() < deadline) {
      try {
        const read = await wholeList();
        readings.push(read);
        await delay(Math.max(0, 5_000 - (read.to - read.from)));
      } catch (error) {
        failures.push(`the list: ${messageOf(error)}`);
        await delay(1_000);
      }
    }
  })();
  const all: Promise<void>[] = [];
  const begun = performance.now();
  for (let index = 0; index < count; index += 1) {
    await delay(Math.max(0, begun + index * everyMs - performance.now()));
    if (under.way >= 200 || Date.now() >= deadline) {
      unsent += 1;
      continue;
    }
    const id = instances[index * 7_919 % instances.length] ?? "";
    under.way += 1;
    all.push(take(id).then((result) => {
      taken.push(result);
      watch.expect(id, result.mark, result.answered);
    }, (error: unknown) => { failures.push(messageOf(error)); }).finally(() => { under.way -= 1; }));
  }
  const sentIn = (performance.now() - begun) / 1_000;
  await Promise.race([Promise.all(all), delay(20_000, undefined, { ref: false })]);
  under.done = true;
  const said = await watch.end(until(60_000));
  await feeding;
  const during = ({ sent, answered }: Readonly<{ sent: number; answered: number }>) => readings.some(({ from, to }) => sent < to && answered > from);
  t.diagnostic(`${name}: ${String(taken.length)} of ${String(count)} wanted steps answered, sent within ${sentIn.toFixed(1)} s; not sent ${String(unsent)}, failed ${String(failures.length)} ${failures[0] ?? ""}, unanswered ${String(under.way)}`);
  t.diagnostic(`${name}: from the answer until the list shows it: ${said}`);
  t.diagnostic(`${name}: a step's answer took: ${spread(taken.filter((one) => !during(one)).map(({ sent, answered }) => answered - sent))}`);
  if (feed) {
    t.diagnostic(`${name}: with a reading of the whole list under way: ${spread(taken.filter(during).map(({ sent, answered }) => answered - sent))}`);
    t.diagnostic(`${name}: the whole list beside the steps: ${spread(readings.map(({ from, to }) => to - from))}`);
  }
  assert.ok(taken.length > 0, "no step was answered, so nothing was measured");
}

const historyOf = async (workflowId: string): Promise<Readonly<{ events: number; bytes: number }>> => {
  const { historyLength, historySize } = await environment.client.workflow.getHandle(workflowId).describe();
  return { events: historyLength, bytes: historySize ?? NaN };
};

test("500 running instances: reading the list, and steps at rest", { timeout: 175_000 }, async (t) => {
  await fill(t, 500, until(60_000));
  await reading(t);
  await steps(t, "500, four steps a second", 100, 250, false);
});

test("500 running instances: 20 steps a second and the feed beside them", { timeout: 175_000 }, async (t) => {
  await steps(t, "500, 20 steps a second", 600, 50, true);
});

test("what the mark costs a step, what a question leaves, and what a new Run begins with", { timeout: 100_000 }, async (t) => {
  const deadline = until(60_000);
  const kinds = [{ name: "without the mark", marked: false, ids: [] as string[], times: [] as number[] }, { name: "with the mark", marked: true, ids: [] as string[], times: [] as number[] }];
  for (const { marked, ids } of kinds) {
    for (let index = 0; index < 10; index += 1) {
      const id = `price-${String(marked)}-${String(index)}`;
      await begin(id, marked);
      await take(id);
      ids.push(id);
    }
  }
  for (let block = 0; block < 16 && Date.now() < deadline; block += 1) {
    const kind = kinds[block % 2];
    for (let index = 0; kind !== undefined && index < 50; index += 1) {
      const { sent, answered } = await take(kind.ids[index % 10] ?? "");
      kind.times.push(answered - sent);
    }
  }
  for (const { name, ids, times } of kinds) {
    const id = ids[0] ?? "";
    const earlier = await historyOf(id);
    for (let index = 0; index < 10; index += 1) await take(id);
    const later = await historyOf(id);
    t.diagnostic(`a step ${name}: ${spread(times)}; it leaves ${String((later.events - earlier.events) / 10)} Events and ${String((later.bytes - earlier.bytes) / 10)} bytes`);
  }
  const asked = "price-true-1";
  const earlier = await historyOf(asked);
  for (let index = 0; index < 10; index += 1) await assert.rejects(environment.client.workflow.getHandle(asked).executeUpdate(step, { args: [true] }));
  t.diagnostic(`ten refused questions left ${String((await historyOf(asked)).events - earlier.events)} Events`);
  for (const memo of [RollMemo.Inherited, RollMemo.BegunAgain]) {
    const id = `price-true-${memo === RollMemo.Inherited ? "2" : "3"}`;
    const { mark } = await take(id);
    const run = (await environment.client.workflow.getHandle(id).describe()).runId;
    await environment.client.workflow.getHandle(id).executeUpdate(roll, { args: [memo, unattended] });
    const stop = until(20_000);
    let next: Entry | undefined;
    while (next === undefined && Date.now() < stop) {
      next = (await entries([id])).find(({ runId }) => runId !== run);
      if (next === undefined) await delay(50);
    }
    t.diagnostic(`a new Run with its memo ${memo}, after the mark ${String(mark)}: ${next === undefined ? "not listed within 20 s" : `mark ${String(next.mark)}, members ${next.members.join(" ")}`}`);
  }
});

test("towards 5,000 running instances", { timeout: 175_000 }, async (t) => { await fill(t, 5_000, until(160_000)); });

test("5,000 running instances: the rest of them, and reading the list", { timeout: 175_000 }, async (t) => {
  await fill(t, 5_000, until(100_000));
  await reading(t);
});

test("5,000 running instances: steps at rest", { timeout: 175_000 }, async (t) => {
  await steps(t, `${String(instances.length)}, four steps a second`, 100, 250, false);
});

test("5,000 running instances: 20 steps a second and the feed beside them", { timeout: 175_000 }, async (t) => {
  await steps(t, `${String(instances.length)}, 20 steps a second`, 1_000, 50, true);
});
