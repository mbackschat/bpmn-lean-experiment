/**
 * A hand-off is named by its chain and the publication revision its commit reached, never by the input's command
 * identifier, which a caller chooses and may use again: two inputs that each throw a Signal hand on two. The compiled
 * Workflows, Activities and clients run on the stand-in for Temporal (`temporal-stand-in.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { HostConfig, HostSnapshot } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { boundarySequence, signalThrowerTwice } from "./fixtures/boundary-sequence.ts";
import { TemporalStandIn } from "./temporal-stand-in.ts";
import { createdIngress } from "./fixtures/created-ingress.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const workflows = { ...await load("workflows") as object } as ConstructorParameters<typeof TemporalStandIn>[0]["workflows"];
const { createHostActivities } = await load("activities") as typeof import("../src/activities.ts");
const { ProcessClient, PopulationClient } = await load("client") as typeof import("../src/client.ts");

const config: HostConfig = { scheduling: "external" as HostConfig["scheduling"], effectStartToCloseMs: 60_000, historyEventBudget: null };

test("two inputs of one instance under one command identifier hand on the Signals of both", async () => {
  const temporal = new TemporalStandIn({ workflows,
    activities: { ...createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }) } });
  const processes = new ProcessClient(temporal.client(), "q");
  const population = new PopulationClient(temporal.client(), "P", config);
  createdIngress(temporal, config);
  /** What `call` answers, once everything it set going is over. */
  const answered = async <T>(call: () => Promise<T>): Promise<T> => {
    let answer: { readonly value: T } | undefined;
    void temporal.as("a client", call).then((value) => { answer = { value }; });
    await temporal.settle();
    return answer?.value ?? assert.fail("no answer");
  };
  const programs = { Waits: await boundarySequence("signal", false, ["W", ["Z"]]), Twice: await signalThrowerTwice("Z") };
  for (const [index, [instanceId, program]] of Object.entries(programs).entries()) {
    const deployed = await answered(() => population.registerDeployment({ deploymentRequestId: instanceId, digest: instanceId, program }));
    assert.equal("deploymentId" in deployed ? deployed.deploymentId : deployed.refused, index + 1);
    assert.equal((await answered(() => processes.start({ workflowId: instanceId, program, config, population: { population: "P", deploymentId: index + 1 },
      start: { kind: "start", commandId: "start", instanceId, variables: [] } }))).outcome, "committed");
  }
  const complete = (elementId: string): JsonValue => ({ kind: "command", commandId: "same",
    occurrence: { processInstanceId: "Twice", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } });
  for (const elementId of ["T1", "T2"]) assert.equal((await answered(() => processes.command("Twice", complete(elementId)))).outcome, "committed");

  const { text } = temporal.peek("Waits", "hostView", 0) as { readonly text: string };
  const caught = (JSON.parse(text) as HostSnapshot).view?.openWaits.filter(({ id }) => id.elementId === "OnWZ").map(({ id }) => id.activation);
  assert.deepEqual(caught, [1, 2]);
});
