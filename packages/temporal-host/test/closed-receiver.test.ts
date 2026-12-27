/**
 * A receiver whose Workflow closes before its delivery is answered: an operator terminates it, or its Run fails, after
 * its Run accepted the Update. The delivery's Activity runs without end until it answers, and the ingress takes one item
 * at a time, so a receiver that never answers would stop every later command of the population. The compiled Workflows,
 * Activities and clients run on the stand-in for Temporal (`temporal-stand-in.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure } from "@temporalio/activity";

import type { HostConfig } from "../src/host-contract.ts";
import type { CommandAnswer, PopulationRefusal } from "../src/population-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { listener, receiver } from "./fixtures/closed-receiver.ts";
import { TemporalStandIn } from "./temporal-stand-in.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { ProcessClient, PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { processInstanceWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");

const config: HostConfig = { scheduling: "external" as HostConfig["scheduling"], effectStartToCloseMs: 60_000, historyEventBudget: null };

const chainOf = (instanceId: string): string => processInstanceWorkflowId("P", instanceId);

/** A population with the instance `R` of `receiver` and `L` of `listener`; `registering` stands for what `R`'s registration does from now on. */
async function hosted() {
  let registering: (() => Promise<never>) | null = null;
  const real = createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 });
  const temporal = new TemporalStandIn({ workflows, activities: { ...real,
    registerPopulation: (request: Parameters<typeof real.registerPopulation>[0]) =>
      registering !== null && request.registration.workflowId === chainOf("R") ? registering() : real.registerPopulation(request) } });
  const processes = new ProcessClient(temporal.client(), "q");
  const population = new PopulationClient(temporal.client(), "q", "P", config);
  const calling = <T>(call: () => Promise<T>) => {
    const told: { answer?: T; error?: unknown } = {};
    void temporal.as("a client", call).then((answer) => { told.answer = answer; }, (error: unknown) => { told.error = error; });
    return told;
  };
  /** What `call` answers within the moves an ordinary command makes, far fewer than an Activity repeated without end. */
  const answer = async <T>(told: ReturnType<typeof calling<T>>): Promise<T> => {
    await temporal.settle(() => told.answer !== undefined || told.error !== undefined, { limit: 2_000 });
    if (told.error !== undefined) throw told.error;
    return told.answer ?? assert.fail("no answer");
  };
  const deployments = [["R", receiver], ["L", listener]] as const;
  for (const [index, [instanceId, program]] of deployments.entries()) {
    const deployed = await answer(calling(() => population.registerDeployment({ deploymentRequestId: instanceId, digest: instanceId, program })));
    assert.equal("deploymentId" in deployed && deployed.deploymentId, index + 1);
    const start = { kind: "start", commandId: "start", instanceId, at: 1, variables: [] };
    assert.equal((await answer(calling(() => processes.start({ workflowId: chainOf(instanceId), program, config,
      population: { population: "P", deploymentId: index + 1 }, start })))).outcome, "committed");
  }
  const publish = (commandId: string, name: string) =>
    calling(() => population.command("publish", { commandId, address: { name }, criteria: [], variables: [], mode: "executionsOnly" }));
  return { temporal, publish, answer, registers: (as: () => Promise<never>) => { registering = as; } };
}

const resolutionOf = (answer: CommandAnswer | PopulationRefusal): JsonValue => "refused" in answer ? assert.fail(answer.refused) : answer.resolution;
/** What a publication did: the instance it reached, and those its Signals reached. */
const reached = (answer: CommandAnswer | PopulationRefusal): unknown => {
  type Entry = { readonly kind: string; readonly target?: { readonly processInstanceId: string } };
  const { kind, target, cascade } = resolutionOf(answer) as Entry & { readonly cascade?: readonly Entry[] };
  return [kind, target?.processInstanceId, cascade?.map((entry) => [entry.kind, entry.target?.processInstanceId])];
};
const waitsAt = (temporal: TemporalStandIn, instanceId: string, elementId: string): boolean => {
  const page = temporal.peek(chainOf(instanceId), "hostView", 0) as { readonly text: string } | undefined;
  return page !== undefined && (JSON.parse(page.text) as { readonly view: { readonly openWaits: readonly { readonly id: { readonly elementId: string } }[] } | null })
    .view?.openWaits.some((wait) => wait.id.elementId === elementId) === true;
};

test("a receiver terminated after it committed a delivery, before its addresses were registered, answers what it committed", async () => {
  const { temporal, publish, answer, registers } = await hosted();
  registers(() => new Promise(() => undefined));
  const sent = publish("first", "N");
  assert.ok(await temporal.settle(() => waitsAt(temporal, "R", "Second")));
  assert.equal(await temporal.settle(() => sent.answer !== undefined, { patient: false }), false, "the delivery waits for the registration");
  temporal.terminate(chainOf("R"));
  assert.deepEqual(reached(await answer(sent)), ["committed", "R", [["delivered", "L"]]]);
  assert.ok(waitsAt(temporal, "L", "Last"), "its Signal arrived");
  assert.deepEqual(reached(await answer(publish("second", "Z"))), ["committed", "L", undefined]);
});

test("a receiver whose Run fails because its registration fails for good answers what it committed", async () => {
  const { temporal, publish, answer, registers } = await hosted();
  registers(() => Promise.reject(ApplicationFailure.nonRetryable("the service refuses the registration")));
  assert.deepEqual(reached(await answer(publish("first", "N"))), ["committed", "R", [["delivered", "L"]]]);
  assert.equal(temporal.run(chainOf("R"))?.status, "FAILED");
  assert.deepEqual(reached(await answer(publish("second", "Z"))), ["committed", "L", undefined]);
});

test("a receiver terminated with the delivery on its way, before it took it, is told as closed and no Signal follows", async () => {
  const { temporal, publish, answer } = await hosted();
  const sent = publish("first", "N");
  const onItsWay = () => [...temporal.run(chainOf("R"))!.updates.values()].some(({ name }) => name === "populationDeliver");
  assert.ok(await temporal.settle(onItsWay));
  assert.ok(waitsAt(temporal, "R", "First"), "nothing committed");
  temporal.terminate(chainOf("R"));
  const { kind, code } = resolutionOf(await answer(sent)) as { readonly kind: string; readonly code: string };
  assert.deepEqual([kind, code], ["failed", "workflow-closed"]);
  assert.ok(waitsAt(temporal, "L", "Heard"), "no Signal arrived");
  assert.deepEqual(reached(await answer(publish("second", "Z"))), ["noMatch", undefined, undefined]);
});
