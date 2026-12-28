/**
 * The Worker judges a program before the ingress registers it, and computes nothing of one it refused, over the compiled
 * Workflows, Activities and clients on the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { MockActivityEnvironment } from "@temporalio/testing";

import type { HostConfig, ProgramVerdict } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { createdIngress } from "./fixtures/created-ingress.ts";
import { programOf } from "./fixtures/programs.ts";
import { TemporalStandIn, inOrder } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { createPopulationActivities } = await load("population-activities") as typeof import("../src/population-activities.ts");
const { PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");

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

const request = (deploymentRequestId: string, program: JsonValue) => ({ deploymentRequestId, digest: `digest of ${deploymentRequestId}`, program });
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

test("while a program is judged the population takes Messages and may continue as new, and the deployment goes to the next Run", async () => {
  let open = (): void => undefined;
  const checked = new Promise<void>((resolve) => { open = resolve; });
  let asked = 0;
  const { temporal, population, calling, settled, ask, run } = hosted(async () => {
    asked += 1;
    await checked;
    return { refused: null };
  });
  const deploying = calling(() => population.registerDeployment(request("a", good)));
  await temporal.settle(() => asked === 1, { limit: 5_000 });
  assert.equal((await ask(() => population.command("publish", message("m"))) as { readonly commandId: string }).commandId, "m");
  const { runId } = run().info;
  run().info.continueAsNewSuggested = true;
  await ask(() => population.command("publish", message("n")));
  assert.ok(await temporal.settle(() => run().info.runId !== runId, { limit: 5_000 }), "the Run ended though a check was under way");
  assert.equal(deploying.settled, false);
  open();
  const answer = await settled(deploying);
  assert.equal("refused" in answer ? answer.refused : answer.deploymentId, 1);
});

test("the Activity itself asks the admission's thread", async () => {
  const { judgeProgram } = createPopulationActivities();
  const ask = (program: JsonValue): Promise<unknown> => new MockActivityEnvironment().run(judgeProgram, { program });
  assert.deepEqual([await ask(good), await ask(refused)], [{ refused: null }, { refused: refusal }]);
});
