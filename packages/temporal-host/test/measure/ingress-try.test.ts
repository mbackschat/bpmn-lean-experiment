/** The way of C's model on one instance, before a server depends on it: read, deployed, started, and found by its Message. It reads only what the mainline has too. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { Scheduling, processInstanceWorkflowId } from "@bpmn-lean/temporal-host/client";
import { createMemoryProcessHost } from "@bpmn-lean/temporal-host/memory-host";

import { keyOf, keyedPublicationOf, paid, publicationOf, standing, startOf } from "./throughput-model.ts";

test("the model that fills today's ingress is read, deployed and started, and its Message finds the instance", { timeout: 20_000 }, async () => {
  const config = { scheduling: Scheduling.Durable, historyEventBudget: null };
  const host = createMemoryProcessHost({ taskQueue: "q" });
  const population = host.createPopulation("q", config);
  const program = await standing();
  const deployed = await population.registerDeployment({ deploymentRequestId: "waits", label: null, digest: "waits", program });
  assert.ok("deploymentId" in deployed, JSON.stringify(deployed));
  const workflowId = processInstanceWorkflowId("q", "f1-1");
  const started = await host.start({ workflowId, program, config, population: { population: "q", deploymentId: deployed.deploymentId }, start: startOf("f1-1") });
  assert.equal(started.outcome, "committed", JSON.stringify(started));
  const snapshot = await host.hostView(workflowId);
  assert.equal(snapshot.startAnswered, true);
  assert.deepEqual(snapshot.view?.openWaits.map(({ id }) => id.elementId), ["Waits"]);
  const publish = async (command: ReturnType<typeof publicationOf>): Promise<unknown> => {
    const answer = await population.command("publish", command);
    return "resolution" in answer ? (answer.resolution as { readonly kind?: string }).kind : answer;
  };
  assert.equal(await publish(publicationOf("none-f1-1", paid, "nobody")), "noMatch");
  assert.equal(await publish(keyedPublicationOf("to-f1-1", paid, keyOf("f1-1"))), "committed");
  assert.equal((await host.hostView(workflowId)).view?.status, "completed");
});
