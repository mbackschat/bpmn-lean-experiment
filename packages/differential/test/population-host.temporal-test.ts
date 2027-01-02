/**
 * Hosted witnesses of the population ingress ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)):
 * population scenarios replayed through the Temporal ingress, its deployment Workflows and process chains answer every
 * command with the kernel population runner's resolution and leave each instance in the runner's status with the same
 * variables and open waits. Receivers step at host time, so logical times are not compared. One replay runs with an ingress forced to
 * continue as new every few events, so commands settle across its Runs, mid-fan-out included.
 */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { readFile } from "node:fs/promises";
import path from "node:path";
import { after, before, test } from "node:test";

import { runPopulation, timerInstanceId } from "@bpmn-lean/kernel";
import { ProcessClient, type PopulationClient, Scheduling, processInstanceWorkflowId, type JsonValue } from "@bpmn-lean/temporal-host/client";
import { createCachedLocalEnvironment } from "@bpmn-lean/temporal-host/testing";
import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

import { projectRoot } from "./pipeline-target-support.ts";
import { populationStepDigests } from "./population-digest.ts";
import { deploymentOrder, populationPrograms } from "./population-programs.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput, type PopulationScenarioDocument } from "./scenario-discovery.ts";
import { createdPopulation } from "../../temporal-host/test/fixtures/created-population.ts";

const taskQueue = "bpmn-lean-differential-population-host";
const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
const deadlineMs = 20_000;

/** One witness each of the hosted population's mechanisms. */
const witnesses = [
  "scenarios/open-rows/signal-broadcast-population/broadcast-start-fails-catch-still-delivered.population-scenario.json",
  "scenarios/open-rows/signal-broadcast-population/broadcast-expired-receiver-unchanged.population-scenario.json",
  "scenarios/open-rows/signal-broadcast-population/broadcast-explicit-order.population-scenario.json",
  "scenarios/open-rows/signal-broadcast-population/broadcast-two-definitions-starts-and-catches.population-scenario.json",
  "scenarios/open-rows/signal-broadcast-population/broadcast-superseded-version-not-started.population-scenario.json",
  "scenarios/open-rows/signal-broadcast-population/broadcast-replay.population-scenario.json",
  "scenarios/open-rows/signal-broadcast-population/emitter-first-cascade.population-scenario.json",
  "scenarios/open-rows/signal-broadcast-population/sibling-branch-cascade.population-scenario.json",
  "scenarios/open-rows/signal-broadcast-population/thrown-signal-receiver-fails.population-scenario.json",
  // Receivers in called instances, in the order of their root instances.
  "scenarios/open-rows/signal-broadcast-population/kernel-two-bids-one-award.population-scenario.json",
  // A wait in a called process of another deployment, by the called instance's own identity and business key.
  "scenarios/open-rows/call-binding-versions/callee-wait-in-another-deployment.population-scenario.json",
  "scenarios/open-rows/message-start-population/criteria-select-one-of-two-instances.population-scenario.json",
  "scenarios/open-rows/message-start-population/criteria-ambiguous-two-instances.population-scenario.json",
  "scenarios/open-rows/message-start-population/criteria-none-no-start-definition.population-scenario.json",
  "scenarios/open-rows/message-start-population/criterion-reaching-start.population-scenario.json",
  "scenarios/open-rows/message-start-population/object-valued-criterion-with-start.population-scenario.json",
  "scenarios/open-rows/message-start-population/publish-falls-back-to-start.population-scenario.json",
  "scenarios/open-rows/message-start-population/publish-waiting-catch-wins-over-start.population-scenario.json",
  "scenarios/open-rows/message-start-population/publish-waiting-receive-task-wins-over-start.population-scenario.json",
  "scenarios/open-rows/message-start-population/start-only-with-criteria.population-scenario.json",
  "scenarios/open-rows/message-start-population/start-replay-different-content.population-scenario.json",
  "scenarios/open-rows/conditional-start-population/one-start-fails-others-start.population-scenario.json",
  "scenarios/open-rows/conditional-start-population/two-definitions-one-request.population-scenario.json",
  "scenarios/message-key-correlation/unique.population-scenario.json",
  // The issuer: `camunda:initiator` variables hold the user each start was made as, whichever Workflow handed it on.
  "scenarios/open-rows/signal-broadcast-population/issuer-broadcast.population-scenario.json",
  "scenarios/open-rows/signal-broadcast-population/issuer-thrown-signal.population-scenario.json",
  "scenarios/open-rows/message-start-population/issuer-publication.population-scenario.json",
  "scenarios/open-rows/conditional-start-population/issuer-evaluation.population-scenario.json",
];

type Step = Readonly<Record<string, JsonValue>>;
type Expected = Readonly<{
  steps: readonly Readonly<{ commandId: string; resolution: JsonValue }>[];
  processStates: readonly Readonly<{ instanceId: string; status: string; variables: JsonValue; openWaits: readonly Readonly<{ id: Readonly<{ elementId: string }> }>[] }>[];
}>;

let environment: Awaited<ReturnType<typeof createCachedLocalEnvironment>>;
let worker: Awaited<ReturnType<typeof createHostWorker>>;
let running: Promise<void>;
let processes: ProcessClient;

before(async () => {
  environment = await createCachedLocalEnvironment({
    identity: "bpmn-lean-differential-population-host",
    downloadDirectory: path.join(projectRoot, ".cache/temporal-cli/"),
  });
  worker = await createHostWorker({
    connection: environment.nativeConnection,
    taskQueue,
    scriptTimeoutMs: 1_000,
    effects: [],
  });
  running = worker.run();
  processes = new ProcessClient(environment.client, taskQueue);
});

after(async () => {
  worker.shutdown();
  await running;
  await environment.teardown();
});

const withoutTime = (json: Step): Step => {
  const { at: _at, ...rest } = json;
  return rest;
};

async function quiet(population: PopulationClient): Promise<void> {
  const stop = Date.now() + deadlineMs;
  while (await population.backlog() > 0) {
    if (Date.now() > stop) throw new Error(`the population did not settle within ${String(deadlineMs)} ms`);
    await new Promise((resolve) => setTimeout(resolve, 50));
  }
}

/** Replay `document` through a fresh hosted population; the resolutions of its commands, in order. */
async function replay(relativePath: string, document: PopulationScenarioDocument, rolloverEvents: number | null) {
  const sources = await populationPrograms(relativePath, document);
  const name = `population-${randomUUID()}`;
  const population = await createdPopulation(environment.client, taskQueue, name, config, { rolloverEvents });
  const steps = document.steps as readonly Step[];
  const order = deploymentOrder((document as unknown as Readonly<{ definitions: readonly Step[] }>).definitions
    .map((definition) => definition["definitionRef"] as string), steps);
  const deployed = new Map<string, Readonly<{ deploymentId: number; program: JsonValue }>>();
  let next = 0;
  const deploy = async (): Promise<void> => {
    const program = sources[next] as JsonValue;
    const definitionRef = order[next] as string;
    const deploymentRequestId = `${name}:${String(next)}`;
    const answer = await population.registerDeployment({ deploymentRequestId, label: null, digest: definitionRef, program });
    // The registry records the digest and the answer the caller received, deploy time included, across the start Activity's await.
    assert.deepEqual(await population.deployment(deploymentRequestId), { deploymentRequestId, digest: definitionRef, answer }, `${relativePath}: deployment ${deploymentRequestId}`);
    if ("deploymentId" in answer) deployed.set(definitionRef, { deploymentId: answer.deploymentId, program });
    next += 1;
  };
  // The definitions no deploy step names deploy first, in list order (`deploymentOrder`).
  const implicit = order.length - steps.filter((step) => step["kind"] === "deploy").length;
  while (next < implicit) await deploy();
  const chains = new Map<string, string>();
  const resolutions: JsonValue[] = [];
  for (const step of steps) {
    switch (step["kind"]) {
      case "deploy":
        await deploy();
        break;
      case "instance": {
        const instanceId = step["instanceId"] as string;
        const stimulus = withoutTime(step["stimulus"] as Step);
        if (stimulus["kind"] === "start") {
          const target = deployed.get(step["definitionRef"] as string);
          assert.ok(target !== undefined, `${relativePath}: ${instanceId} starts an undeployed definition`);
          const workflowId = `${name}-${instanceId}`;
          chains.set(instanceId, workflowId);
          await processes.start({ workflowId, program: target.program, config, start: stimulus, population: { population: name, deploymentId: target.deploymentId } });
        } else {
          const workflowId = chains.get(instanceId) ?? processInstanceWorkflowId(name, instanceId);
          await (stimulus["kind"] === "deliver" ? processes.deliver(workflowId, stimulus) : processes.command(workflowId, stimulus));
        }
        break;
      }
      default: {
        const answer = await population.command(step["kind"] as string, withoutTime(step) as JsonValue & { commandId: string });
        assert.ok(!("refused" in answer), `${relativePath}: ${String(step["commandId"])} refused before acceptance`);
        resolutions.push(answer.resolution);
      }
    }
    await quiet(population);
  }
  return { resolutions, chains, name };
}

async function populationScenarios(only: readonly string[]) {
  return (await discoverScenarios()).flatMap((scenario) =>
    scenario.kind === DiscoveredKind.PopulationScenario && only.includes(scenario.relativePath) ? [scenario] : []);
}

async function runnerExpected(relativePath: string, document: PopulationScenarioDocument): Promise<Expected> {
  return JSON.parse(JSON.stringify(runPopulation(await populationPrograms(relativePath, document), document,
    populationStepDigests(document.steps)))) as Expected;
}

async function witnessed(rolloverEvents: number | null, only: readonly string[]): Promise<number> {
  let compared = 0;
  for (const scenario of await populationScenarios(only)) {
    const document = scenario.document;
    const expected = await runnerExpected(scenario.relativePath, document);
    const { resolutions, chains, name } = await replay(scenario.relativePath, document, rolloverEvents);
    assert.deepEqual(resolutions, expected.steps.map((step) => step.resolution), scenario.relativePath);
    for (const state of expected.processStates) {
      const observed = await processes.observation(chains.get(state.instanceId) ?? processInstanceWorkflowId(name, state.instanceId)) as Expected["processStates"][number];
      assert.deepEqual([observed.status, observed.variables, observed.openWaits.map((wait) => wait.id.elementId)],
        [state.status, state.variables, state.openWaits.map((wait) => wait.id.elementId)], `${scenario.relativePath}: ${state.instanceId}`);
    }
    compared += 1;
  }
  return compared;
}

test("each population mechanism answers through the hosted ingress as through the kernel's population runner", async () => {
  assert.equal(await witnessed(null, witnesses), witnesses.length);
});

test("commands settle with the runner's resolutions while the ingress continues as new between their receivers", async () => {
  const fanOuts = witnesses.filter((witness) =>
    witness.includes("broadcast-two-definitions") || witness.includes("one-start-fails") || witness.includes("/issuer-broadcast"));
  assert.equal(await witnessed(12, fanOuts), fanOuts.length);
});

test("two populations of one namespace that derive the same instance identity run two chains, each with its own waits", async () => {
  const pair = witnesses.filter((witness) => witness.includes("one-start-fails") || witness.includes("two-definitions-one-request"));
  const identities = await Promise.all((await populationScenarios(pair)).map(async (scenario) =>
    (await runnerExpected(scenario.relativePath, scenario.document)).processStates.map((state) => state.instanceId)));
  // The guard holds only while both scenarios' `s01-evaluate` starts deployment 1's StartLargeOrder under one identity.
  assert.ok(identities.length === 2 && identities[0]?.some((id) => identities[1]?.includes(id)), "a shared instance identity");
  assert.equal(await witnessed(null, pair), pair.length);
});

test("a population start onto a directly started chain of its instance identity is refused at once, never waited on", async () => {
  const relativePath = "scenarios/timer-start-event/scenario.json";
  const document = JSON.parse(await readFile(path.join(projectRoot, relativePath), "utf8")) as
    Readonly<{ bpmn: Parameters<typeof scenarioKernelInput>[1]; profile: string }>;
  const input = await scenarioKernelInput(relativePath, document.bpmn, document.profile);
  if (input.kind === "refused") throw new Error(`${relativePath} is refused`);
  const program = JSON.parse(JSON.stringify(input.program)) as JsonValue;
  const name = `population-${randomUUID()}`;
  const population = await createdPopulation(environment.client, taskQueue, name, config);
  const deployed = await population.registerDeployment({ deploymentRequestId: name, label: null, digest: "timer-start-event", program });
  if (!("deploymentId" in deployed)) throw new Error(`deployment refused: ${deployed.refused}`);
  const startEvent = "TimerStart_PT1S";
  const dueMs = deployed.deployedAtMs + 1_000;
  const instanceId = timerInstanceId(deployed.deploymentId, startEvent, dueMs);
  // A direct start of the occurrence's identity, on time in its own single-instance reading.
  const direct = await processes.start({
    workflowId: processInstanceWorkflowId(name, instanceId), program, config,
    population: { population: name, deploymentId: deployed.deploymentId },
    start: { kind: "start", commandId: "direct", instanceId, startEvent, trigger: { kind: "timer", logicalTimeMs: 1_000 }, variables: [] },
  });
  assert.equal(direct.outcome, "committed");
  await new Promise((resolve) => setTimeout(resolve, Math.max(0, dueMs - Date.now()) + 250));
  const answer = await population.command("timerStart",
    { commandId: `fire-${name}`, deploymentId: deployed.deploymentId, startEvent, dueMs });
  assert.ok(!("refused" in answer), `refused before acceptance: ${JSON.stringify(answer)}`);
  assert.deepEqual(answer.resolution, {
    kind: "fanOut",
    entries: [{ kind: "failed", target: { kind: "start", deploymentId: deployed.deploymentId, startEvent }, outcome: "rejected",
      code: "host.population.instanceIdentityInUse" }],
  });
});
