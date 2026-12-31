/** What Product 2 is told of an instance without a committed step, and of one the engine does not know. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { BpmnEngineGateway, BpmnProcessExecutionPublicationGateway, BpmnProcessFlowNodeOccurrenceGateway, BpmnProcessOperationsGateway, BpmnProcessReadingGateway, BpmnProcessWorkGateway } from "@bpmn-lean/platform-engine-gateway";

import { limits, profileRelations, register, scenarioBytes, sha256, standardProfile, testHost } from "./support.ts";

test("an instance without a committed step is asked for again, only one the engine does not know is not found, and one it stopped tells why", async () => {
  const host = testHost();
  const engine = new BpmnEngineGateway({ ...limits, host, profileRelations });
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const version = {
    bytes, resources: [], sourceId: "s", expectedSha256: await sha256(bytes), semanticProfile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask", version: 1,
  };
  await register(engine, version);
  await engine.startDefinitionVersion({ ...version, processInstanceId: "started", initialVariables: [] });
  const locators = new BpmnProcessWorkGateway(host);
  const definition = {
    ref: { definitionKey: version.expectedProcessId, version: 1, sha256: version.expectedSha256 }, profile: standardProfile, sourceOverlay: null,
  };
  for (const processInstanceId of ["started", "unheard-of"]) {
    const place = { locator: locators.canonicalLocator(processInstanceId), definition, processInstanceId, afterRevision: 0 };
    const { mark, running, revision, activities, lookAgainAtMs, ...parts } = await new BpmnProcessReadingGateway(host).read(place);
    const incidents = await new BpmnProcessOperationsGateway(host).observeIncidents({ ...place, hostingProcessInstanceId: processInstanceId });
    assert.deepEqual(parts, {
      work: await locators.observeOpenWork({ ...place, hostingProcessInstanceId: processInstanceId }), incidents,
      execution: await new BpmnProcessExecutionPublicationGateway(host).observe(place), occurrences: await new BpmnProcessFlowNodeOccurrenceGateway(host).observe(place),
    }, "one reading tells what the four single questions do");
    assert.deepEqual([typeof mark, running, revision !== null, activities, lookAgainAtMs], processInstanceId === "started" ? ["string", true, true, false, null] : ["object", false, false, false, null]);
  }
  // A time that the host names comes with the reading, so that the instance is read again though nothing changes its mark.
  const view = host.processes.hostView.bind(host.processes);
  host.processes.hostView = async (id) => ({ ...await view(id), lookAgainAtMs: 5_000 });
  assert.equal((await new BpmnProcessReadingGateway(host).read({ locator: locators.canonicalLocator("started"), definition, processInstanceId: "started", afterRevision: 0 })).lookAgainAtMs, 5_000);
  host.processes.hostView = view;
  for (const gateway of [new BpmnProcessExecutionPublicationGateway(host), new BpmnProcessFlowNodeOccurrenceGateway(host)]) {
    const observe = async (processInstanceId: string) =>
      await gateway.observe({ locator: locators.canonicalLocator(processInstanceId), definition, processInstanceId, afterRevision: 0 });
    assert.equal((await observe("started")).kind, "available");
    assert.deepEqual(await observe("unheard-of"), { kind: "notFound" });
    const publication = host.processes.publication;
    Object.defineProperty(host.processes, "publication", {
      configurable: true, value: async () => ({ kind: "available", headRevision: 0, execution: [], occurrences: [] }),
    });
    assert.deepEqual(await observe("started"), { kind: "unavailable", paused: true });
    Object.defineProperty(host.processes, "publication", { configurable: true, value: publication });
  }

  const executions = new BpmnProcessExecutionPublicationGateway(host);
  const halted = async (code: string) => {
    const hostView = host.processes.hostView.bind(host.processes);
    Object.defineProperty(host.processes, "hostView", {
      configurable: true, value: async (id: string) => ({ ...await hostView(id), halt: { commandId: "c", outcome: "unsupported", code } }),
    });
    const answer = await executions.observe({ locator: locators.canonicalLocator("started"), definition, processInstanceId: "started", afterRevision: 0 });
    Object.defineProperty(host.processes, "hostView", { configurable: true, value: hostView });
    return answer.kind === "available" ? [answer.page.current?.stopped, answer.page.current?.stopReason] : answer.kind;
  };
  for (const [code, reason] of [["host.population.registrationCapacity", "waitingInstancesFull"], ["host.population.addressKeyCapacity", "waitedAddressesFull"],
    ["host.population.registryShardFull", "recordPartFull"], ["host.population.registrationSuperseded", "earlierEntry"], ["of a later release", undefined]] as const) {
    assert.deepEqual(await halted(code), ["stoppedByEngine", reason], code);
  }
});
