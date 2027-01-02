/**
 * Steps that publish several pairs of batches, on a real server and in the SDK's sandbox: an order of 42 lines in one step and
 * a task for 260 people at once. What a reader gets, pair by pair, from closed Runs and from one that another Worker rebuilt,
 * is what the memory host publishes, and every Run replays. A cancellation whose one micro-step is larger than an ordinary page
 * is taken and read as well.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";
import { setTimeout as sleep } from "node:timers/promises";

import type { TestWorkflowEnvironment } from "@temporalio/testing";

import { ProcessClient, Scheduling, type JsonValue, type ProcessHost } from "@bpmn-lean/temporal-host/client";
import { canonicalBytes, chainCapacity } from "@bpmn-lean/temporal-host/host";
import { createMemoryProcessHost } from "@bpmn-lean/temporal-host/memory-host";
import { chainHistories, createCachedLocalEnvironment, replayClosedRuns } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker, type HostWorker } from "@bpmn-lean/temporal-host/worker";

import type { PublicationPage } from "../../src/publication.ts";
import { flows, model, user } from "../fixtures/service-tasks.ts";
import { firstDisagreement } from "../large-values.ts";

const taskQueue = `temporal-host-long-steps-${randomUUID()}`;
let environment: TestWorkflowEnvironment;
let client: ProcessClient;
let worker: HostWorker;
let running: Promise<void>;

/** A Worker that holds no instance in memory. */
async function openWorker(): Promise<void> {
  worker = await createHostWorker({ connection: environment.nativeConnection, taskQueue, scriptTimeoutMs: 1_000, effects: [] });
  running = worker.run();
}
async function closeWorker(): Promise<void> {
  worker.shutdown();
  await running;
}

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-temporal-host-long-steps-test",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)),
  });
  await openWorker();
  client = new ProcessClient(environment.client, taskQueue);
});
after(async () => {
  await closeWorker();
  await environment.teardown();
});

/** `Enter`, then `body` `count` times, one after another or at once, then `Approve`. */
const repeated = (count: number, isSequential: boolean, body: (loop: string) => string): Promise<JsonValue> => model(user("Enter"), user("Approve"),
  body(`<bpmn:multiInstanceLoopCharacteristics isSequential="${String(isSequential)}"><bpmn:loopCardinality>${String(count)}</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>`),
  flows(["Start", "Enter"], ["Enter", "Activity_Lines"], ["Activity_Lines", "Approve"], ["Approve", "End"]));
const order = (lines: number): Promise<JsonValue> => repeated(lines, true, (loop) => `<bpmn:subProcess id="Activity_Lines">${loop}<bpmn:startEvent id="Line_Start"/>
  <bpmn:manualTask id="Activity_Check"/><bpmn:manualTask id="Activity_Price"/><bpmn:manualTask id="Activity_Book"/><bpmn:endEvent id="Line_End"/>
  ${flows(["Line_Start", "Activity_Check"], ["Activity_Check", "Activity_Price"], ["Activity_Price", "Activity_Book"], ["Activity_Book", "Line_End"]).replaceAll('id="F', 'id="L')}</bpmn:subProcess>`);
const vote = (people: number): Promise<JsonValue> => repeated(people, false, (loop) => `<bpmn:userTask id="Activity_Lines">${loop}</bpmn:userTask>`);

/** Everything the chain published, asked for by at most `limit` pairs of batches; what an earlier Run holds is asked for until it is read. */
async function publishedBy(host: Pick<ProcessHost, "publication">, workflowId: string, limit: number) {
  const [execution, occurrences]: [Extract<PublicationPage, { readonly kind: "available" }>["execution"][number][], unknown[]] = [[], []];
  let through = 0;
  for (const stop = Date.now() + 60_000; ;) {
    assert.ok(Date.now() < stop, "the publication was not read within a minute");
    const page = await host.publication(workflowId, through, limit);
    if (page.kind === "pending") {
      await sleep(100);
      continue;
    }
    assert.ok(page.kind === "available", JSON.stringify(page));
    assert.ok(page.execution.length <= limit);
    execution.push(...page.execution);
    occurrences.push(...page.occurrences);
    through = page.execution.at(-1)?.throughRevision ?? through;
    if (through === page.headRevision) return { execution, occurrences };
  }
}

/** The instance on both hosts, and what each input came to on both. The Runs on the server end after each input with `rolls`. */
async function onBoth(label: string, program: JsonValue, rolls: boolean, instanceId: string = randomUUID()) {
  const memory = createMemoryProcessHost({ taskQueue });
  const workflowId = `long-steps-${label.replaceAll(" ", "-")}-${randomUUID()}`;
  const start = { kind: "start", commandId: "start", instanceId, variables: [] };
  const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
  assert.equal((await memory.start({ workflowId, program, config, start })).outcome, "committed");
  assert.equal((await client.start({ workflowId, program, config: { ...config, historyEventBudget: rolls ? 1 : null }, start })).outcome, "committed");
  const send = async (command: JsonValue) => {
    const expected = await memory.command(workflowId, command);
    const began = performance.now();
    assert.deepEqual(await client.command(workflowId, command), expected);
    console.log(`READING ${label}: answered ${expected.outcome} after ${String(Math.round(performance.now() - began))} ms`);
    return expected;
  };
  const completing = (elementId: string, activation = 1): JsonValue => ({ kind: "command", commandId: randomUUID(),
    occurrence: { processInstanceId: instanceId, elementId, activation }, action: { kind: "completeUserTask", values: [] } });
  const read = async (limit: number) => {
    const began = performance.now();
    const told = await publishedBy(client, workflowId, limit);
    console.log(`READING ${label}: read by ${String(limit)} within ${String(Math.round(performance.now() - began))} ms`);
    return told;
  };
  return { workflowId, instanceId, send, completing, read, expected: () => publishedBy(memory, workflowId, 100) };
}

/** The bytes of each pair of batches after the start's. */
const pairsOf = ({ execution, occurrences }: Awaited<ReturnType<typeof publishedBy>>): number[] =>
  execution.map((batch, index) => canonicalBytes(batch) + canonicalBytes(occurrences[index])).slice(1);

test("an order of 42 lines runs in one step, is read pair by pair across its Runs, and replays; one of 43 is refused and stands", async () => {
  const { workflowId, send, completing, read, expected } = await onBoth("order", await order(42), true);
  assert.equal((await send(completing("Enter"))).outcome, "committed");
  const published = await expected();
  const pairs = pairsOf(published);
  assert.equal(pairs.length, 3);
  assert.ok(pairs.every((bytes) => bytes <= chainCapacity.publicationBatchBytes));
  console.log(`READING order: pairs of ${pairs.join(", ")} bytes`);
  for (const limit of [1, 2, 100]) assert.equal(firstDisagreement(await read(limit), published), null, `read by ${String(limit)}`);
  assert.equal((await send(completing("Approve"))).outcome, "committed");
  assert.equal(firstDisagreement(await read(1), await expected()), null);
  await environment.client.workflow.getHandle(workflowId).result();
  const runs = await chainHistories(environment.client, workflowId);
  assert.ok(runs.length > 1, "the instance went on in another Run");
  await replayClosedRuns(workflowId, runs);

  const longer = await onBoth("longer order", await order(43), false);
  const refused = await longer.send(longer.completing("Enter"));
  assert.deepEqual([refused.outcome, refused.code], ["rejected", "host.capacity.publicationBatch"]);
  assert.equal(firstDisagreement(await longer.read(1), await longer.expected()), null);
  assert.deepEqual((await client.hostView(longer.workflowId)).view?.openWaits.map(({ id }) => id.elementId), ["Enter"]);
  await environment.client.workflow.getHandle(longer.workflowId).terminate("read");
});

test("260 people get their task in one step, also from a Worker that has to rebuild the instance, and it can be cancelled", async () => {
  const { workflowId, instanceId, send, completing, read, expected } = await onBoth("vote", await vote(260), false);
  assert.equal((await send(completing("Enter"))).outcome, "committed");
  const tasks = async () => (await client.hostView(workflowId)).view?.openWaits.length;
  assert.equal(await tasks(), 260);
  const published = await expected();
  assert.equal(pairsOf(published).length, 2);
  assert.equal(firstDisagreement(await read(1), published), null);
  await closeWorker();
  await openWorker();
  assert.equal(firstDisagreement(await read(1), published), null, "read from a Run that was rebuilt");
  assert.equal((await send(completing("Activity_Lines", 7))).outcome, "committed");
  assert.equal(await tasks(), 259);
  assert.equal((await send({ kind: "cancelInstance", commandId: randomUUID(), processInstanceId: instanceId, externallyTerminated: true })).outcome, "committed");
  assert.equal(firstDisagreement(await read(2), await expected()), null);
  await environment.client.workflow.getHandle(workflowId).result();
  await replayClosedRuns(workflowId, await chainHistories(environment.client, workflowId));
});

test("an instance with 240 open tasks and an identifier of 1,024 characters is cancelled, and its end, larger than an ordinary page, is read", async () => {
  const groups = ["1", "2", "3", "4"];
  const program = await model('<bpmn:parallelGateway id="Fork"/>', groups.map((group) => user(`Enter${group}`) +
    `<bpmn:userTask id="Ask${group}"><bpmn:multiInstanceLoopCharacteristics isSequential="false"><bpmn:loopCardinality>60</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics></bpmn:userTask>`).join(""),
    flows(["Start", "Fork"], ...groups.flatMap((group) => [["Fork", `Enter${group}`], [`Enter${group}`, `Ask${group}`], [`Ask${group}`, "End"]] as const)));
  const { workflowId, instanceId, send, completing, read, expected } = await onBoth("long identifier", program, false, randomUUID().padEnd(1_024, "0"));
  for (const group of groups) assert.equal((await send(completing(`Enter${group}`))).outcome, "committed");
  assert.equal((await client.hostView(workflowId)).view?.openWaits.length, 240);
  assert.equal((await send({ kind: "cancelInstance", commandId: randomUUID(), processInstanceId: instanceId, externallyTerminated: true })).outcome, "committed");
  const published = await expected();
  const largest = Math.max(...pairsOf(published));
  assert.ok(largest > chainCapacity.queryBytes, String(largest));
  console.log(`READING long identifier: the largest pair holds ${String(largest)} bytes`);
  await environment.client.workflow.getHandle(workflowId).result();
  assert.equal(firstDisagreement(await read(100), published), null);
  await replayClosedRuns(workflowId, await chainHistories(environment.client, workflowId));
});
