/**
 * The Worker judges a program before the ingress registers it, and computes nothing of one it refused, over the compiled
 * Workflows, Activities and clients on the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { AsyncResource } from "node:async_hooks";
import { readFile } from "node:fs/promises";
import { test, type TestContext } from "node:test";

import { MockActivityEnvironment } from "@temporalio/testing";

import type { HostConfig, ProgramVerdict } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { createdIngress } from "./fixtures/created-ingress.ts";
import { programOf } from "./fixtures/programs.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { AdmissionRepeated, programAdmission } = await load("admission-service") as typeof import("../src/admission-service.ts");
const { NotTakenError } = await load("not-taken") as typeof import("../src/not-taken.ts");
const { createPopulationActivities } = await load("population-activities") as typeof import("../src/population-activities.ts");
const { PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");
const { keyShardOf } = await load("population-keys") as typeof import("../src/population-keys.ts");
const { keyShardWorkflowId, populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");

const repository = new URL("../../../", import.meta.url);
const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], historyEventBudget: null };
const ingressId = populationIngressWorkflowId("P");
const noVerdict = "host.admission.noVerdict";
/** Two versions of one Process under the profile of its scenario, whose admission refuses the second for its asynchronous Signal. */
const { relationships } = (JSON.parse(await readFile(new URL("profiles/cibseven-2.2.0/profile.json", repository), "utf8")) as { readonly bpmn: { readonly relationships: readonly string[] } }).bpmn;
const asynchronous = await readFile(new URL("scenarios/instance-cancellation/batch-sender-asynchronous.bpmn", repository), "utf8");
const versionOf = (text: string): Promise<JsonValue> => programOf(new TextEncoder().encode(text), relationships);
const [good, refused] = [await versionOf(asynchronous.replace(' camunda:async="true"', "")), await versionOf(asynchronous)];
const refusal = "throw.signal.asynchronous";

const request = (deploymentRequestId: string, program: JsonValue) => ({ deploymentRequestId, label: null, digest: `digest of ${deploymentRequestId}`, program });
const message = (commandId: string) => ({ commandId, address: { name: "Nobody" }, criteria: [], variables: [], mode: "executionsOnly" });

/** A population on the stand-in, whose programs `judges` judges, the kernel without it. */
function hosted(judges?: (request: { readonly program: JsonValue }) => Promise<ProgramVerdict>) {
  const temporal = new TemporalStandIn({ workflows, scheduler: inOrder, ...judges === undefined ? {} : { judges },
    activities: createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }) as unknown as ConstructorParameters<typeof TemporalStandIn>[0]["activities"] });
  createdIngress(temporal, config);
  let callers = 0;
  const calling = <T>(call: () => Promise<T>) => {
    callers += 1;
    const told: { answer?: T; error?: unknown; settled: boolean } = { settled: false };
    void temporal.as(`client ${String(callers)}`, call).then((answer) => { Object.assign(told, { answer, settled: true }); },
      (error: unknown) => { Object.assign(told, { error, settled: true }); });
    return told;
  };
  const settled = async <T>(told: ReturnType<typeof calling<T>>): Promise<T> => {
    assert.ok(await temporal.settle(() => told.settled, { limit: 5_000 }), `no answer: ${temporal.history.slice(-3).join("; ")}`);
    if (told.error !== undefined) throw told.error;
    return told.answer as T;
  };
  const population = new PopulationClient(temporal.client(), "P", config);
  return { temporal, calling, settled, population, ask: <T>(call: () => Promise<T>): Promise<T> => settled(calling(call)),
    run: () => temporal.run(ingressId)!, ordinals: async () => (await settled(calling(() => population.deployments()))).map(({ deploymentId }) => deploymentId) };
}

test("a program that admission refuses is refused with the kernel's code as in memory, takes its ordinal, and leaves the version before it current", async () => {
  const { population, ask, ordinals } = hosted();
  const memory = createMemoryProcessHost({ taskQueue: "q", now: () => 0 }).createPopulation("P", config);
  const answers = [];
  for (const [host, asked] of [[population, ask], [memory, <T>(call: () => Promise<T>) => call()]] as const) {
    const first = await asked(() => host.registerDeployment(request("good", good)));
    assert.deepEqual("refused" in first ? first : first.deploymentId, 1);
    answers.push(await asked(() => host.registerDeployment(request("bad", refused))));
    assert.deepEqual((await asked(() => host.deployment("bad")))?.answer, { refused: refusal });
    const next = await asked(() => host.registerDeployment(request("next", good)));
    assert.deepEqual("refused" in next ? next : [next.deploymentId, next.versions.map(([, version]) => version)], [3, [2]]);
  }
  assert.equal((answers[0] as { readonly refused: string }).refused, refusal);
  assert.deepEqual(answers[0], answers[1]);
  assert.deepEqual(await ordinals(), [1, 3]);
});

test("an answered request is never judged again, whatever a check would say now", async () => {
  let [verdict, asked]: [ProgramVerdict, number] = [{ refused: null }, 0];
  const { population, ask } = hosted(async () => { asked += 1; return verdict; });
  const first = await ask(() => population.registerDeployment(request("a", good)));
  verdict = { refused: refusal };
  const second = await ask(() => population.registerDeployment(request("b", good)));
  assert.equal((second as { readonly refused: string }).refused, refusal);
  for (const now of [{ refused: null }, { refused: refusal }, { refused: noVerdict }]) {
    verdict = now;
    assert.deepEqual(await ask(() => population.registerDeployment(request("a", good))), first);
    assert.deepEqual(await ask(() => population.registerDeployment(request("b", good))), second);
    assert.equal((await ask(() => population.registerDeployment({ ...request("a", good), digest: "another" })) as { readonly refused: string }).refused,
      "host.population.deploymentRequestConflict");
  }
  assert.equal(asked, 2);
});

test("a check that did not finish refuses this sending only: nothing of it is kept, and the same request may be taken later", async () => {
  let verdict: ProgramVerdict = { refused: noVerdict };
  const { population, ask, ordinals } = hosted(async () => verdict);
  assert.deepEqual(await ask(() => population.registerDeployment(request("a", good))), { refused: noVerdict });
  assert.equal(await ask(() => population.deployment("a")), null);
  verdict = { refused: null };
  const answer = await ask(() => population.registerDeployment(request("a", good)));
  assert.equal("refused" in answer ? answer.refused : answer.deploymentId, 1);
  assert.deepEqual(await ordinals(), [1]);
});

/** A Process that a Timer starts every hour. */
const hourly = await versionOf(`<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
  id="D" targetNamespace="urn:test"><process id="Hourly" isExecutable="true"><startEvent id="EveryHour"><timerEventDefinition><timeCycle xsi:type="tFormalExpression">R/PT1H</timeCycle></timerEventDefinition></startEvent>
  <userTask id="Task"/><sequenceFlow id="F" sourceRef="EveryHour" targetRef="Task"/></process></definitions>`);

/** A population whose programs the real Activity judges, the check of each of `held` under way until `finish`; `asked` tells whose check was asked for. */
async function whileChecked(context: TestContext, held: readonly JsonValue[]) {
  const texts = held.map((program) => JSON.stringify(program));
  const asked: string[] = [];
  const { promise: checked, resolve: finish } = Promise.withResolvers<void>();
  context.mock.method(programAdmission, "admit", async (program: JsonValue) => {
    asked.push(JSON.stringify(program));
    if (texts.includes(JSON.stringify(program))) await checked;
    return { refusals: [], skipped: [] };
  });
  const host = hosted(createPopulationActivities().judgeProgram);
  const under = (program: JsonValue): number => asked.filter((text) => text === JSON.stringify(program)).length;
  const deploying = async (id: string, program: JsonValue) => {
    const told = host.calling(() => host.population.registerDeployment(request(id, program)));
    const before = under(program);
    assert.ok(await host.temporal.settle(() => under(program) > before, { limit: 5_000 }), `${id} is not checked`);
    return told;
  };
  return { ...host, finish, deploying, under };
}

test("a check under way keeps back its own deployment alone: a Message by process key, a Timer start, another deployment and what stands behind them are answered", async (context) => {
  const { population, ask, deploying, finish, settled } = await whileChecked(context, [refused]);
  assert.ok("deploymentId" in await ask(() => population.registerDeployment(request("hourly", hourly))));
  const slow = await deploying("slow", refused);
  const byKey = await ask(() => population.command("publish", { ...message("by key"), address: { name: "Nobody", definition: { processKey: "Hourly" } } }));
  const plain = await ask(() => population.command("publish", message("plain")));
  const fired = await ask(() => population.command("timerStart", { commandId: "fired", deploymentId: 1, startEvent: "EveryHour", dueMs: 3_600_000 }));
  assert.deepEqual([byKey, plain, fired].map((answer) => "commandId" in answer ? answer.commandId : answer), ["by key", "plain", "fired"]);
  const small = await ask(() => population.registerDeployment(request("small", good)));
  assert.equal("refused" in small ? small.refused : small.deploymentId, 2);
  assert.equal(slow.settled, false);
  finish();
  const last = await settled(slow);
  assert.equal("refused" in last ? last.refused : last.deploymentId, 3);
});

test("a Run that has to end waits for no check: the deployment goes to the next Run, which has it checked anew and registers it once", async (context) => {
  const { temporal, population, calling, run, deploying, finish, settled, under, ordinals } = await whileChecked(context, [good]);
  const slow = await deploying("a", good);
  const { runId } = run().info;
  // It reads a key record, for which the main loop waits, and only that loop ends the Run.
  const byKey = calling(() => population.command("publish", { ...message("n"), address: { name: "Nobody", definition: { processKey: "Nothing" } } }));
  await temporal.settle(() => run().unfinished.includes("command"), { limit: 100 });
  run().info.continueAsNewSuggested = true;
  const behind = calling(() => population.command("publish", message("behind")));
  assert.ok(await temporal.settle(() => run().info.runId !== runId && under(good) === 2, { limit: 5_000 }), "the Run ended though a check was under way");
  assert.equal(slow.settled, false);
  assert.deepEqual([await settled(byKey), await settled(behind)].map((answer) => "commandId" in answer ? answer.commandId : answer), ["n", "behind"]);
  finish();
  const answer = await settled(slow);
  assert.equal("refused" in answer ? answer.refused : answer.deploymentId, 1);
  assert.deepEqual(await ordinals(), [1]);
});

test("nor does a Run that learns with the deployment itself that it has to end", async (context) => {
  const { temporal, run, deploying, finish, settled, ordinals } = await whileChecked(context, [good]);
  await temporal.settle(() => false, { patient: false });
  const { runId } = run().info;
  run().info.continueAsNewSuggested = true;
  const slow = await deploying("a", good);
  await temporal.settle(() => false, { patient: false });
  assert.notEqual(run().info.runId, runId, "the next Run has it checked");
  assert.equal(slow.settled, false);
  finish();
  const answer = await settled(slow);
  assert.equal("refused" in answer ? answer.refused : answer.deploymentId, 1);
  assert.deepEqual(await ordinals(), [1]);
});

test("an ingress that stands waits for no check: the deployment is refused with why it stands", async (context) => {
  const { temporal, population, ask, deploying, settled } = await whileChecked(context, [refused]);
  assert.ok("deploymentId" in await ask(() => population.registerDeployment(request("hourly", hourly))));
  const slow = await deploying("slow", refused);
  const lost = keyShardOf("request", "hourly");
  temporal.terminate(keyShardWorkflowId("P", lost));
  const atLost = Array.from({ length: 100_000 }, (_, index) => `at the lost shard ${String(index)}`).find((id) => keyShardOf("request", id) === lost)!;
  const notTaken = (error: unknown): boolean => error instanceof NotTakenError && error.code === "host.population.shardLost";
  await assert.rejects(ask(() => population.registerDeployment(request(atLost, good))), notTaken);
  await assert.rejects(settled(slow), notTaken);
});

test("two programs are checked at once and a third deployment is told to come again, which its client does until there is room", async (context) => {
  const { population, calling, settled, ask, deploying, finish, run } = await whileChecked(context, [good, refused]);
  const slow = [await deploying("a", good), await deploying("b", refused)];
  await assert.rejects(ask(() => population.registerDeployment(request("c", hourly))), (error) => error instanceof NotTakenError && error.code === "host.population.nextRun");
  assert.deepEqual(run().unfinished, ["registerDeployment", "registerDeployment"], "the third holds no place");
  const again = calling(() => population.registerDeployment(request("c", hourly)));
  finish();
  const answers = [await settled(slow[0]!), await settled(slow[1]!), await settled(again)];
  assert.deepEqual(answers.map((answer) => "refused" in answer ? answer.refused : answer.deploymentId).sort(), [1, 2, 3]);
});

test("one request sent twice while it is checked registers once, and both have its answer", async (context) => {
  const { population, calling, settled, deploying, finish, ordinals } = await whileChecked(context, [good]);
  const first = await deploying("a", good);
  const second = calling(() => population.registerDeployment(request("a", good)));
  finish();
  assert.deepEqual(await settled(second), await settled(first));
  assert.deepEqual(await ordinals(), [1]);
});

test("a check that never ends is told as a deployment that waits, since its own beginning", async (context) => {
  const { temporal, population, ask, deploying } = await whileChecked(context, [good]);
  const began = temporal.now;
  const slow = await deploying("a", good);
  await ask(() => new Promise((resolve) => setTimeout(resolve, 16 * 60_000)));
  const [stand, ...others] = await ask(async () => (await population.standing()).stands);
  assert.deepEqual([stand?.cause, others, slow.settled], ["deploymentWaits", [], false]);
  assert.ok(stand!.sinceMs! >= began && stand!.sinceMs! < began + 60_000);
});

test("the Activity logs a check that V8 broke off once, which its process tells where no Activity is the current one", async (context) => {
  const elsewhere = new AsyncResource("the event of a process");
  context.mock.method(programAdmission, "admit", async (...[, , report]: Parameters<typeof programAdmission.admit>) => {
    elsewhere.runInAsyncScope(() => { report(new AdmissionRepeated(new Error("a helper process ended by SIGTRAP"))); });
    return { refusals: [], skipped: [] };
  });
  const logged: unknown[] = [];
  const quiet = (): void => undefined;
  const logger = { log: quiet, trace: quiet, debug: quiet, info: quiet, error: quiet, warn: (message: string, meta = {}): void => { logged.push([message, (meta as { reason?: unknown }).reason]); } };
  assert.deepEqual(await new MockActivityEnvironment({}, { logger }).run(createPopulationActivities().judgeProgram, { program: good }), { refused: null });
  assert.deepEqual(logged, [["V8 ended the process of an admission by a failed check of its own, and the repeat answered", "a helper process ended by SIGTRAP"]]);
});

test("the Activity itself asks the admission's process", async () => {
  const { judgeProgram } = createPopulationActivities();
  const ask = (program: JsonValue): Promise<unknown> => new MockActivityEnvironment().run(judgeProgram, { program });
  assert.deepEqual([await ask(good), await ask(refused)], [{ refused: null }, { refused: refusal }]);
});
