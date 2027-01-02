/**
 * What the pinned server makes of the verdict that the Worker gives before it builds a Workflow (`run-verdict.ts`): a running
 * instance whose program another release refuses or cannot read is held and not ended, a closed one still tells its answers,
 * nothing begins on a program whose check does not finish, and a Worker that stops while it waits for a verdict leaves its
 * Run to the next one.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import { after, before, test } from "node:test";

import type { TestWorkflowEnvironment } from "@temporalio/testing";
import { Worker } from "@temporalio/worker";

import { PopulationClient, ProcessClient, ResultKind, Scheduling, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { chainHistories, createCachedLocalEnvironment, replayClosedRuns } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

import { completeTask, instanceId } from "../fixtures/capacity-journey.ts";
import { hasUserTask, servedBy, until } from "../fixtures/live-instance.ts";
import { bundleOfRelease } from "../fixtures/other-release.ts";
import { meshed } from "../fixtures/programs.ts";
import { whileSending } from "../fixtures/sent.ts";
import { flows, model, user } from "../fixtures/service-tasks.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../../dist/${module}.js`, import.meta.url).href);
const { recordedAnswerQuery } = await load("protocol") as typeof import("../../src/protocol.ts");
const { inputUpdateId } = await load("population-address") as typeof import("../../src/population-address.ts");
const { createPopulation } = await load("population-creation") as typeof import("../../src/population-creation.ts");
const { readPages } = await load("capacity") as typeof import("../../src/capacity.ts");
const { programAdmission } = await load("admission-service") as typeof import("../../src/admission-service.ts");
const noVerdict = "host.admission.noVerdict";

let environment: TestWorkflowEnvironment;

before(async () => {
  environment = await createCachedLocalEnvironment({ identity: "run-verdict",
    downloadDirectory: fileURLToPath(new URL("../../../../.cache/temporal-cli/", import.meta.url)) });
}, { timeout: 60_000 });
after(async () => { await environment.teardown(); }, { timeout: 60_000 });

const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const start = { kind: "start", commandId: "start", instanceId, variables: [] };

/** A program of two User Tasks in a row, as `change` leaves it. */
async function changed(change: (program: { flows: { immediate: boolean }[]; later?: number }) => void): Promise<JsonValue> {
  const program = await model(user("T"), user("U"), flows(["Start", "T"], ["T", "U"], ["U", "End"])) as unknown as Parameters<typeof change>[0];
  change(program);
  return program as unknown as JsonValue;
}

/** A flow the reader never writes and admission refuses, while the kernel runs it like any other. */
const refusedProgram = (): Promise<JsonValue> => changed((program) => { program.flows[1]!.immediate = false; });
/** A field that a later release's codec knows and this one's does not. */
const undecodableProgram = (): Promise<JsonValue> => changed((program) => { program.later = 1; });

/** The Worker of the release that takes them (`admitting-workflows.ts`). */
async function admittingWorker(queue: string): Promise<Worker> {
  const workflowBundle = await bundleOfRelease("admitting-workflows");
  return Worker.create({ connection: environment.nativeConnection, taskQueue: queue, workflowBundle });
}

/** Fails with the whole answer, whose code tells why the input was not taken. */
function committed(answer: Awaited<ReturnType<ProcessClient["command"]>>): void {
  assert.equal(answer.outcome, "committed", JSON.stringify(answer));
}

/** What the failed attempts of the instance's Workflow Task said, one that is still being repeated included. */
async function taskFailures(id: string): Promise<readonly string[]> {
  const { events } = await environment.client.workflow.getHandle(id).fetchHistory();
  return (events ?? []).flatMap(({ workflowTaskFailedEventAttributes: failed }) => failed == null ? [] : [failed.failure?.message ?? ""]);
}

for (const { what, programOf, startCode, held, readsWhenClosed } of [
  { what: "refuses", programOf: refusedProgram, startCode: /^flow\.notImmediate$/u, held: /refuses the program of a running instance: flow\.notImmediate/u, readsWhenClosed: true },
  { what: "cannot read", programOf: undecodableProgram, startCode: /^malformed-program/u, held: /cannot be read by this one/u, readsWhenClosed: false },
]) {
  test(`a release that ${what} the program of a running instance holds it until one that takes it is back, and tells its answers once it is over`, { timeout: 120_000 }, async () => {
    const queue = `held-${randomUUID()}`;
    const id = `held-${randomUUID()}`;
    const processes = new ProcessClient(environment.client, queue);
    const chain = environment.client.workflow.getHandle(id);
    const status = async (): Promise<string> => (await chain.describe()).status.name;
    const program = await programOf();
    const complete = (task: string) => {
      const input = completeTask(`complete-${task}`, task, 1);
      return processes.command(id, input, inputUpdateId("command", input));
    };
    const last = inputUpdateId("command", completeTask("complete-U", "U", 1));

    await servedBy(environment.nativeConnection, queue, [], async () => {
      const refused = await processes.start({ workflowId: `${id}-new`, program, config, start });
      assert.equal(refused.outcome, "unsupported");
      assert.match(refused.code ?? "", startCode, "a start is refused as ever");
    });
    await (await admittingWorker(queue)).runUntil(async () => {
      committed(await processes.start({ workflowId: id, program, config, start }));
    });
    let completed: ReturnType<ProcessClient["command"]> | undefined;
    await servedBy(environment.nativeConnection, queue, [], async () => {
      completed = complete("T");
      // The server refuses an input whose Task failed too often, and it is sent again below. One that fails before any Task did never arrived.
      const arrived = completed.catch(async (reason: unknown) => { if ((await taskFailures(id)).length === 0) throw reason; });
      const said = await whileSending(arrived, until("a failed Workflow Task", () => taskFailures(id), (failures) => failures.length > 0));
      assert.match(said[0]!, held);
      await new Promise((resolve) => setTimeout(resolve, 3_000));
      assert.equal(await status(), "RUNNING");
    });
    let answer: Awaited<ReturnType<ProcessClient["command"]>> | undefined;
    await (await admittingWorker(queue)).runUntil(async () => {
      // The waiting call itself, or the same one again where its caller's time ran out meanwhile.
      committed(await completed!.catch(() => complete("T")));
      await until("the second User Task", () => processes.hostView(id), hasUserTask("U"));
      answer = await complete("U");
      committed(answer);
      assert.equal((await processes.result(id)).kind, ResultKind.Ended);
    });
    assert.equal(await status(), "COMPLETED");
    await servedBy(environment.nativeConnection, queue, [], async () => {
      const recorded = readPages((from) => chain.query(recordedAnswerQuery, last, from));
      if (readsWhenClosed) assert.deepEqual(await recorded, answer);
      else await assert.rejects(recorded);
      assert.deepEqual(await complete("U"), answer, "sent again, the input has the answer it had");
      const refused = await processes.start({ workflowId: `${id}-new`, program, config, start });
      assert.equal(refused.code, "workflow-already-started");
    });
  });
}

test("a Worker told to stop while it waits for a verdict stops at once, and the next one refuses the start of a program whose check does not finish", { timeout: 120_000 }, async (context) => {
  const queue = `stopped-${randomUUID()}`;
  const id = `stopped-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const program = await meshed(28, "Dense");
  const open = () => createHostWorker({ connection: environment.nativeConnection, taskQueue: queue, scriptTimeoutMs: 1_000, effects: [] });

  const first = await open();
  const firstOver = first.run();
  const began = Date.now();
  const seconds = (): string => ((Date.now() - began) / 1_000).toFixed(1);
  const started = processes.start({ workflowId: id, program, config, start });
  // The Worker has the Task once the server counts it as started; the check then takes the 10 s an admission may run.
  await whileSending(started, until("the Workflow Task under way", async () => (await environment.client.workflow.getHandle(id).describe().catch(() => null))?.raw.pendingWorkflowTask?.startedTime ?? null,
    (at) => at !== null));
  await new Promise((resolve) => setTimeout(resolve, 1_000));
  const told = Date.now();
  first.shutdown();
  await firstOver;
  const stoppedMs = Date.now() - told;
  context.diagnostic(`the first Worker stopped after ${String(stoppedMs)} ms, ${seconds()} s after the start`);
  assert.ok(stoppedMs < 6_000, "it did not wait for the verdict");

  // A second Worker of one process on the same queue is refused while the first is open.
  const second = await open();
  const secondOver = second.run();
  try {
    const answer = await started;
    context.diagnostic(`answered ${seconds()} s after the start`);
    context.diagnostic(`failed Workflow Tasks: ${JSON.stringify(await taskFailures(id))}`);
    assert.deepEqual([answer.outcome, answer.code], ["unsupported", noVerdict]);
  } finally {
    second.shutdown();
    await secondOver;
  }
});

test("an instance goes on whose program was taken before, though its check does not finish now", { timeout: 120_000 }, async (context) => {
  const queue = `goes-on-${randomUUID()}`;
  const id = `goes-on-${randomUUID()}`;
  const processes = new ProcessClient(environment.client, queue);
  const program = await meshed(28, "DenseBefore", ["T", "U"]);
  await (await admittingWorker(queue)).runUntil(async () => {
    committed(await processes.start({ workflowId: id, program, config, start }));
  });
  // Every verdict the Worker gets of the program: were its check to finish one day, this test would show nothing any more.
  const unfinished: boolean[] = [];
  const admit = programAdmission.admit.bind(programAdmission);
  context.mock.method(programAdmission, "admit", async (...given: Parameters<typeof admit>) => {
    const verdict = await admit(...given);
    if (JSON.stringify(given[0]) === JSON.stringify(program)) unfinished.push(typeof verdict !== "string" && "unfinished" in verdict);
    return verdict;
  });
  await servedBy(environment.nativeConnection, queue, [], async () => {
    committed(await processes.command(id, completeTask("complete", "T", 1)));
    committed(await processes.command(id, { kind: "cancelInstance", commandId: "cancel", processInstanceId: instanceId, externallyTerminated: true }));
    assert.equal((await processes.result(id)).kind, ResultKind.Ended);
  });
  assert.ok(unfinished.length > 0 && unfinished.every((one) => one), `the checks did not finish: ${unfinished.join()}`);
  await replayClosedRuns(id, await chainHistories(environment.client, id));
});

test("a population registers no program that admission refuses or whose check does not finish, whoever sends it", { timeout: 120_000 }, async () => {
  const queue = `registers-${randomUUID()}`;
  const name = `registers-${randomUUID()}`;
  const population = new PopulationClient(environment.client, name, config);
  await servedBy(environment.nativeConnection, queue, [], async () => {
    await createPopulation(environment.client, queue, name, config);
    const register = async (deploymentRequestId: string, program: JsonValue) => {
      const answer = await population.registerDeployment({ deploymentRequestId, label: null, digest: deploymentRequestId, program });
      return "refused" in answer ? answer.refused : answer.deploymentId;
    };
    assert.equal(await register("good", await changed(() => undefined)), 1);
    assert.equal(await register("refused", await refusedProgram()), "flow.notImmediate");
    assert.equal(await register("dense", await meshed(28, "DenseRegistered")), noVerdict);
    assert.equal(await population.deployment("dense"), null);
    assert.deepEqual((await population.deployments()).map(({ deploymentId }) => deploymentId), [1]);
  });
});
