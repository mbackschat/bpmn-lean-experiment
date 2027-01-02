/**
 * A population begins when somebody creates it and never by a call that needs it, and one that ended is not replaced
 * (`population-creation.ts`), over the compiled Workflows, Activities and clients on the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { HostConfig } from "../src/host-contract.ts";
import type { PopulationActivities } from "../src/population-contract.ts";
import { TemporalStandIn, inOrder, type Move, type Scheduler } from "./temporal-stand-in.ts";
import { startedBy } from "./fixtures/boundary-sequence.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { PopulationClient } = await load("client") as typeof import("../src/client.ts");
const { createPopulation } = await load("population-creation") as typeof import("../src/population-creation.ts");
const { PopulationGoneError } = await load("population-gone") as typeof import("../src/population-gone.ts");
const { createMemoryProcessHost } = await load("memory-host") as typeof import("../src/memory-host.ts");
const { populationIngressWorkflowId } = await load("population-address") as typeof import("../src/population-address.ts");

const config: HostConfig = { scheduling: "durable" as HostConfig["scheduling"], historyEventBudget: null };
const ingressId = populationIngressWorkflowId("P");
const program = await startedBy("message", "S");
const request = { deploymentRequestId: "r", label: null, digest: "d", program };
const message = (commandId: string) => ({ commandId, address: { name: "Nobody" }, criteria: [], variables: [], mode: "executionsOnly" });

/** The host on the stand-in; `scheduler` decides which answers are lost. */
function hosted(scheduler: Partial<Scheduler> = {}, activities: Partial<PopulationActivities> = {}) {
  const temporal = new TemporalStandIn({ workflows, scheduler: { ...inOrder, ...scheduler },
    nameOf: (type) => type === "runPopulationIngress" ? "Ingress" : null,
    activities: { ...createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }), ...activities } });
  const calling = <T>(call: () => Promise<T>) => {
    const told: { answer?: T; error?: unknown; settled: boolean } = { settled: false };
    void temporal.as("a client", call).then((answer) => { Object.assign(told, { answer, settled: true }); },
      (error: unknown) => { Object.assign(told, { error, settled: true }); });
    return told;
  };
  const answered = async <T>(call: () => Promise<T>): Promise<T> => {
    const told = calling(call);
    await temporal.settle(() => told.settled, { limit: 5_000 });
    if (!told.settled) return assert.fail(`no answer: ${temporal.history.slice(-3).join("; ")}`);
    if (told.error !== undefined) throw told.error;
    return told.answer as T;
  };
  return { temporal, calling, answered, population: new PopulationClient(temporal.client(), "P", config),
    create: () => answered(() => createPopulation(temporal.client(), "q", "P", config)) };
}

const gone = (code: string) => (error: unknown): boolean => error instanceof PopulationGoneError && error.code === code;
const absent = gone("host.population.absent");
const ended = gone("host.population.ended");

/** Every call of a population's client that asks its ingress. */
const calls = (population: InstanceType<typeof PopulationClient>): Readonly<Record<string, () => Promise<unknown>>> => ({
  registerDeployment: () => population.registerDeployment(request),
  deployment: () => population.deployment("r"),
  deployments: () => population.deployments(),
  command: () => population.command("publish", message("m")),
  submit: () => population.submit("publish", message("m")),
  result: () => population.result("m"),
  backlog: () => population.backlog(),
});

test("no call begins a population: before its creation each says that there is none, and nothing was started", async () => {
  const { temporal, population, answered } = hosted();
  for (const [name, call] of Object.entries(calls(population))) await assert.rejects(answered(call), absent, name);
  assert.equal(temporal.executions.size, 0);
});

test("a created population is served, and created again it stays as it is", async () => {
  const { population, answered, create, temporal } = hosted();
  await create();
  assert.ok("deploymentId" in await answered(() => population.registerDeployment(request)));
  await create();
  assert.equal((await answered(() => population.deployments())).length, 1);
  temporal.run(ingressId)!.info.continueAsNewSuggested = true;
  await answered(() => population.command("publish", message("rolls over")));
  assert.equal(temporal.run(ingressId)?.ordinal, 2);
  await create();
  assert.equal((await answered(() => population.deployments())).length, 1);
  assert.equal(temporal.executions.get(ingressId)?.length, 2);
});

// A small Worker that came back did not finish a rebuild of the ingress within Temporal's own 10 s, and nothing was answered.
test("the ingress has 30 seconds for each Workflow Task", async () => {
  const started: { readonly workflowTaskTimeout?: string }[] = [];
  const client = { workflow: {
    start: async (_type: string, options: (typeof started)[number]) => { started.push(options); return { firstExecutionRunId: "run" }; },
    getHandle: () => ({ signal: async () => {} }),
  } } as unknown as Parameters<typeof createPopulation>[0];
  await createPopulation(client, "q", "P", config);
  assert.deepEqual(started.map(({ workflowTaskTimeout }) => workflowTaskTimeout), ["30s"]);
});

// The creation runs without a Worker, so the calls of others stand in the first Workflow Task beside the opening.
test("an Update that waited in the ingress's first Workflow Task finds it open", async () => {
  const { temporal, population, calling } = hosted({ pick: (open) => Math.max(0, open.findIndex((move) => !move.timer && !move.label.startsWith("task Ingress"))) });
  const creating = calling(() => createPopulation(temporal.client(), "q", "P", config));
  await temporal.settle(() => creating.settled);
  const deployed = calling(() => population.registerDeployment(request));
  await temporal.settle(() => deployed.settled);
  assert.ok(deployed.answer !== undefined && "deploymentId" in deployed.answer, String(deployed.error));
});

test("an ingress that was started and not opened serves nobody, and creating the population again opens it", async () => {
  const opening = ({ label }: Move): boolean => label.startsWith("answer of start Ingress");
  let dies = true;
  const { temporal, population, answered, create } = hosted({ loses: (move) => dies && opening(move) });
  await assert.rejects(create());
  dies = false;
  for (const [name, call] of Object.entries(calls(population))) await assert.rejects(answered(call), absent, name);
  assert.equal(temporal.executions.size, 1);
  await create();
  assert.ok("deploymentId" in await answered(() => population.registerDeployment(request)));
});

test("an ingress that ended is told as ended by every call and is not begun again", async () => {
  const { temporal, population, answered, create } = hosted();
  await create();
  assert.ok("deploymentId" in await answered(() => population.registerDeployment(request)));
  const settled = await answered(() => population.command("publish", message("before")));
  temporal.terminate(ingressId);
  await assert.rejects(create(), ended);
  for (const [name, call] of Object.entries(calls(population))) await assert.rejects(answered(call), ended, name);
  assert.equal(temporal.executions.get(ingressId)?.length, 1);
  assert.deepEqual(await answered(() => population.command("publish", message("before"))), settled, "a command's record outlives the ingress");
  assert.deepEqual(await answered(() => population.result("before")), { kind: "settled", answer: settled });
});

test("the memory host creates a population as Temporal does", async () => {
  const processes = createMemoryProcessHost({ taskQueue: "q", now: () => 0 });
  const population = processes.population("P", config);
  const { submit: _submit, ...asked } = calls(population as unknown as InstanceType<typeof PopulationClient>);
  for (const [name, call] of Object.entries(asked)) await assert.rejects(call, absent, name);
  assert.equal(processes.createPopulation("P", config).population, "P");
  assert.ok("deploymentId" in await population.registerDeployment(request));
  processes.createPopulation("P", config);
  assert.equal((await population.deployments()).length, 1);
});
