/**
 * Which Task Queue each Activity of the engine belongs to, read from the code. An Activity keeps its place while it waits.
 * If it waits for something that needs another Activity of the same queue, enough of them stop that queue: the population
 * ingress answers a registration only after an Activity of its own. So every Activity that sends the ingress an Update has
 * the waiting queue (`handler-queue.ts`), and nothing the ingress schedules does.
 */
import assert from "node:assert/strict";
import { readFile, readdir } from "node:fs/promises";
import { test } from "node:test";

import { WorkflowNotFoundError, type Client } from "@temporalio/client";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { PopulationActivities } from "../src/population-contract.ts";
import { describes } from "./fixtures/described-chain.ts";
import { hosted } from "./fixtures/hosted-population.ts";
import { requests } from "./fixtures/population-requests.ts";
import { overQueryService } from "./fixtures/query-service.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createPopulationActivities } = await load("population-activities") as typeof import("../src/population-activities.ts");
const { waitingQueue } = await load("handler-queue") as typeof import("../src/handler-queue.ts");
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");
const { TimerDriverState, beginDriver } = await load("timer-driver") as typeof import("../src/timer-driver.ts");
const { populationUpdates } = await load("protocol") as typeof import("../src/protocol.ts");
const { workerParts } = await load("worker") as typeof import("../src/worker.ts");

type Name = keyof PopulationActivities;
const names = (Object.keys(requests) as Name[]).sort();

const src = new URL("../src/", import.meta.url);
const sources = new Map(await Promise.all((await readdir(src)).filter((name) => name.endsWith(".ts"))
  .map(async (name) => [name, await readFile(new URL(name, src), "utf8")] as const)));
const sourceOf = (name: string): string => sources.get(name) ?? assert.fail(`${name} is no module`);
const words = (text: string): ReadonlySet<string> => new Set(text.match(/\w+/gu));

/** `text` cut where `heading` names a part, each part under its name. */
const partsOf = (text: string, heading: RegExp): ReadonlyMap<string, string> => {
  const found = [...text.matchAll(heading)];
  return new Map(found.map((match, index) => [match[1]!, text.slice(match.index, found[index + 1]?.index)]));
};

/** The rows of the architecture's places table: who receives which Updates, and what their handlers wait for. */
const places = (await readFile(new URL("../../../docs/kernel/ARCHITECTURE-SPEC.md", import.meta.url), "utf8")).split("#### Places for Updates")[1]!
  .split("\n\n").find((block) => block.startsWith("| Receiver | Update |"))!.split("\n").slice(2).flatMap((row) => {
    const [, receiver, updates, sender, waits] = row.split("|").map((cell) => cell.trim());
    return [...updates!.matchAll(/`(\w+)`/gu)].map(([, name]) => ({ receiver: receiver!, name: name!, sender: sender!, waits: waits! }));
  });
/** The constants of `protocol.ts` that define an Update, each with its name; the ingress's and a chain's `command` are two. */
const defined = [...sourceOf("protocol.ts").matchAll(/export const (\w+Update) = defineUpdate\b(?:<[^;]*>)?\("(\w+)"\)/gu)].map(([, constant, name]) => ({ constant: constant!, name: name! }));
/** Those whose handler the ingress sets; the Workflows of its shards and deployments stand in the same module. */
const ingress = [...partsOf(sourceOf("population-ingress.ts"), /^export (?:async )?function (\w+)/gmu).values()].find((text) => text.includes("setHandler(populationRegisterUpdate")) ??
  assert.fail("no Workflow takes registrations");
const ingressUpdates = defined.filter(({ constant }) => ingress.includes(`setHandler(${constant},`));

/** The Updates each Activity sends, by what its body names, directly or through the functions of its module it calls. */
const sends: ReadonlyMap<string, readonly string[]> = (() => {
  const module = sourceOf("population-activities.ts");
  const [helpers, made] = module.split("return settlingOnCancellation({") as [string, string];
  const functions = partsOf(helpers, /^(?:export )?(?:async )?(?:function\*? |const )(\w+)/gmu);
  // The client submits a command by an Update of the ingress; its other methods an Activity calls only read (`population-client.ts`).
  const submits = "submit";
  return new Map([...partsOf(made, /^ {4}(\w+): /gmu)].map(([name, body]) => {
    const reached = new Set([name]);
    const named = new Set<string>();
    for (const todo = [body]; todo.length > 0;) {
      for (const word of words(todo.pop()!)) {
        named.add(word);
        const called = functions.get(word);
        if (called === undefined || reached.has(word)) continue;
        reached.add(word);
        todo.push(called);
      }
    }
    return [name, [...defined.filter(({ constant }) => named.has(constant)).map(({ constant }) => constant), ...named.has(submits) ? ["populationCommandUpdate"] : []]];
  }));
})();
const toIngress = (name: string): boolean => sends.get(name)!.some((constant) => ingressUpdates.some((update) => update.constant === constant));
const waiting = names.filter(toIngress);

test("the code tells of every Activity which Updates it sends, and only this module and the client send the ingress any", () => {
  assert.deepEqual([...sends.keys()].sort(), names);
  assert.deepEqual(ingressUpdates.map(({ name }) => name).sort(), places.filter(({ receiver }) => receiver === "Ingress").map(({ name }) => name).sort());
  const senders = [...sources].filter(([, text]) => ingressUpdates.some(({ constant }) => words(text).has(constant))).map(([name]) => name).sort();
  assert.deepEqual(senders, ["population-activities.ts", "population-client.ts", "population-ingress.ts", "protocol.ts"]);
  assert.ok(waiting.includes("registerPopulation"), "the reading finds what it is for");
});

test("every Update that the ingress sends a chain says what a full Run does with it, and is sent by what looks for the Run's last", () => {
  const sent = places.filter(({ receiver, sender }) => receiver === "Process chain" && sender.startsWith("the ingress")).map(({ name }) => name);
  assert.deepEqual(Object.keys(populationUpdates).sort(), sent.sort());
  const activities = sourceOf("population-activities.ts");
  for (const name of sent) {
    const { constant } = defined.find((update) => update.name === name)!;
    const sendings = [...activities.matchAll(new RegExp(`(?:executeUpdate|executeUpdateWithStart)\\(${constant}\\b`, "gu"))];
    assert.ok(sendings.length > 0, name);
    for (const { index } of sendings) assert.ok(activities.slice(0, index).split("unlessSpent(").at(-1)!.startsWith(`"${name}"`), name);
    assert.ok(sourceOf("workflow-host.ts").includes(`{ validator: populationValidators.${name} }`), name);
  }
});

test("an Activity that sends the ingress an Update has the waiting queue, and every other the engine's", () => {
  const parts = workerParts({ taskQueue: "q", effects: [], scriptTimeoutMs: 1_000 });
  assert.deepEqual(Object.keys(parts.waiting.activities).sort(), waiting);
  assert.deepEqual(Object.keys(parts.engine.activities).sort(), names.filter((name) => !waiting.includes(name)).sort());
});

test("what the ingress needs to answer them has the engine's queue: it schedules no Activity that waits for it", () => {
  const scheduled = [...new Set([...sourceOf("population-ingress.ts").matchAll(/\b(?:activities|calls)\.(\w+)/gu)].map(([, name]) => name!))].sort();
  assert.ok(scheduled.includes("registerAtShard") && scheduled.every((name) => names.includes(name as Name)), scheduled.join());
  assert.deepEqual(scheduled.filter((name) => waiting.includes(name as Name)), []);
  // Nor do these wait for an Activity: the handler of every Update they send waits for none.
  for (const name of scheduled) {
    for (const constant of sends.get(name)!) {
      const update = defined.find((other) => other.constant === constant)!.name;
      const place = places.find((other) => other.name === update) ?? assert.fail(`${update} has no row`);
      assert.match(place.waits, /^(?:nothing|its chain's start, which the Run's first Workflow Task takes)$/u, `${name} sends ${update}`);
    }
  }
});

/** What an Activity on `taskQueue` asks for first, and the Task Queue of every Workflow it would start, by a client that refuses all or, `closed`, tells that every Workflow it is asked for has closed. */
async function asked(name: Name, taskQueue: string, closed = false) {
  const updates: (readonly [ingress: boolean, update: string])[] = [];
  const started: string[] = [];
  let [isBound, sentBound] = [false, false];
  const refused = closed ? new WorkflowNotFoundError("workflow execution already completed", "closed", undefined) : new Error("asked");
  const send = (workflowId: string, { name: update }: { readonly name: string }): never => {
    updates.push([workflowId === populationIngressWorkflowId("p"), update]);
    sentBound ||= isBound;
    throw refused;
  };
  type Start = { readonly startWorkflowOperation: { readonly options: { readonly workflowId: string; readonly taskQueue: string } } };
  const workflow = overQueryService({
    getHandle: (workflowId: string) => ({ query: async () => ({}),
      describe: async () => ({ runId: "last", status: { name: "TERMINATED", code: 5 }, raw: { workflowExecutionInfo: { firstRunId: "first" } } }),
      signal: async () => { throw refused; },
      executeUpdate: async (update: { readonly name: string }) => send(workflowId, update) }),
    executeUpdateWithStart: async (update: { readonly name: string }, { startWorkflowOperation: { options } }: Start) => {
      started.push(options.taskQueue);
      return send(options.workflowId, update);
    },
    start: async (_type: string, options: { readonly taskQueue: string }) => {
      started.push(options.taskQueue);
      throw refused;
    },
  }, async () => { throw refused; });
  const client = { ...describes(() => 5), withAbortSignal: <R>(_signal: AbortSignal, call: () => Promise<R>): Promise<R> => call(),
    withDeadline: async <R>(_until: number, call: () => Promise<R>): Promise<R> => {
      isBound = true;
      try {
        return await call();
      } finally {
        isBound = false;
      }
    }, workflow } as unknown as Client;
  await new MockActivityEnvironment({ taskQueue }, { client }).run(createPopulationActivities()[name] as (request: unknown) => Promise<unknown>, requests[name])
    .catch(() => undefined);
  return { updates, started, sentBound };
}

test("each Activity that is run sends what its code was read to send", async () => {
  const bound: Name[] = [];
  for (const name of names) {
    const { updates, sentBound } = await asked(name, "q");
    if (sentBound) bound.push(name);
    const known = defined.filter(({ constant }) => sends.get(name)!.includes(constant)).map((update) => [ingressUpdates.includes(update), update.name]);
    assert.equal(updates.length, Math.min(1, known.length), name);
    for (const update of updates) assert.ok(known.some((other) => other[0] === update[0] && other[1] === update[1]), `${name} sent ${update[1]}`);
  }
  assert.deepEqual(bound, ["wakePopulationEmit"], "a wake alone ends before Temporal gives it up");
});

test("every Workflow an Activity starts runs on the engine's queue, whichever queue the Activity has", async () => {
  const starting: Name[] = [];
  for (const name of names) {
    const started: string[] = [];
    for (const closed of [false, true]) {
      const [there, here] = [await asked(name, waitingQueue("q"), closed), await asked(name, "q", closed)];
      assert.deepEqual(there.started, here.started, name);
      started.push(...here.started);
    }
    assert.ok(started.every((queue) => queue === "q"), name);
    if (started.length > 0) starting.push(name);
  }
  assert.deepEqual(starting, ["settlePopulationEmit", "startDeployment", "startPopulation", "startShard", "writeCommandRecord"]);
});

test("the Workflows send each Activity to the queue that serves it", async () => {
  const { temporal, publish, deliver, answer } = await hosted();
  // The Signals of a caller's input are offered to the ingress, which so has a receiver to reach before the next command.
  assert.equal((await answer(deliver("R", "First", "N"))).outcome, "committed");
  await answer(publish("next", "nobody"));
  const firing = temporal.begin("runTimerStartFiring", { workflowId: "firing", taskQueue: "q", args: [{ population: "P", config: {}, deploymentId: 1, startEvent: "Start", dueMs: 0 }] }, null);
  const next = { dueMs: 0, commandId: "date", tooEarly: 0, askMs: 0 };
  const driver = temporal.begin("runTimerDriver", { workflowId: "driver", taskQueue: "q", args: [{ population: "P", config: {}, deploymentId: 1, startEvent: "Start",
    driver: { ...beginDriver(TimerDriverState.Active), next } }] }, null);
  await temporal.settle(() => firing.scheduled.length > 0 && driver.scheduled.length > 0, { limit: 200 });
  const sent = new Map<string, Set<string>>();
  for (const { scheduled } of [...temporal.executions.values()].flat()) {
    for (const [name, , queue] of scheduled) sent.set(name, (sent.get(name) ?? new Set()).add(queue));
  }
  for (const name of [...waiting, "deliverInOrder", "registerAtShard"]) assert.ok(sent.has(name), `nothing scheduled ${name}`);
  for (const [name, queues] of sent) assert.deepEqual([...queues], [waiting.includes(name as Name) ? waitingQueue("q") : "q"], name);
});
