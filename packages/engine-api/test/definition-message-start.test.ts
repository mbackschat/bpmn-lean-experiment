/**
 * Message Start: the selected published Message start dispatches once under the caller's Workflow ID, a repeated
 * publication reuses that address and is the same start, and a selection the definition does not publish is refused.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionMessageStartFailureCode,
  EngineDefinitionMessageStartStatus,
  EngineFailingReason,
  EngineStartDescriptionStatus,
  compileBpmnDefinition,
  describeBpmnDefinitionMessageStart,
  engineDefinitionMessageStartWorkflowId,
  engineInstanceIdentityReservedCode,
  engineDeploymentScope,
  observeEngineProcessFlowNodeOccurrences,
  observeOpenWork,
  engineProcessLocatorForCanonicalProcess,
  prepareBpmnDefinitionMessageStart,
  startBpmnDefinitionMessageStart,
  EngineOpenWorkStatus,
  EnginePublicationStatus,
  type EngineDefinitionMessageStartPreparationRequest,
  type EngineDeploymentScope,
  type EngineHost,
} from "@bpmn-lean/engine-api";

import { deployed, heldStart, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation } from "./support.ts";

const channel = {
  kind: "operationMessage",
  interfaceId: "Interface_ProcessMessages",
  interfaceOperationId: "Operation_ReceiveApprovalRequest",
  messageId: "Message_ApprovalRequest",
} as const;

async function request(host: EngineHost): Promise<EngineDefinitionMessageStartPreparationRequest> {
  const bytes = await scenarioBytes("message-start-event/process.bpmn");
  const compiled = await compileBpmnDefinition({ bytes, sourceId: "m", profile: standardProfile, limits });
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error("not admitted");
  return deployed({
    host,
    bytes,
    sourceId: "m",
    expectedSha256: await sha256(bytes),
    expectedByteLength: bytes.byteLength,
    profile: standardProfile,
    expectedProcessId: compiled.definition.ref.definitionKey,
    version: 2,
    expectedStarts: compiled.capabilities.starts,
    messageStart: { startEventId: "MessageStart_ApprovalRequest", channel },
    processInstanceId: "message-instance",
    commandId: "publication-command",
    workflowId: engineDefinitionMessageStartWorkflowId(testPopulation, "message-instance"),
    limits,
  });
}

/** The deployment `host` registered the requested version under, as a caller reads it before it dispatches the start. */
async function deploymentOf(host: EngineHost): Promise<EngineDeploymentScope> {
  const { expectedProcessId, version, expectedSha256, profile } = await request(host);
  const scope = await engineDeploymentScope(host, {
    ref: { definitionKey: expectedProcessId, version, sha256: expectedSha256 }, profile: profile.id, sourceOverlay: null,
  });
  if ("code" in scope) throw new Error(scope.code);
  return scope;
}

test("a deployment read from another store is refused, though its population has the same name", async () => {
  const [host, other] = [testHost(), testHost()];
  assert.equal(host.population.population, other.population.population);
  const prepared = await prepareBpmnDefinitionMessageStart(await request(host));
  if (prepared.status !== EngineDefinitionMessageStartStatus.Admitted) throw new Error("not admitted");
  const start = { ...await request(host), expectedIntent: prepared.intent };
  const own = await deploymentOf(host);
  for (const deployment of [await deploymentOf(other), { ...own }]) {
    const answer = await startBpmnDefinitionMessageStart({ ...start, deployment });
    assert.equal("failure" in answer && answer.failure.code, "startDeploymentMismatch");
  }
  assert.equal(await host.processes.describe(start.workflowId), null);
  assert.deepEqual(await startBpmnDefinitionMessageStart({ ...start, deployment: own }), { status: EngineDefinitionMessageStartStatus.Started });
});

test("a Message start is sent under the deployment it is given, without reading the registry again", async () => {
  const memory = testHost();
  let readable = true;
  const population = { ...memory.population, deployment: (id: string) => readable
    ? memory.population.deployment(id)
    : Promise.reject(new Error("the registry could not be read")) };
  const host = { ...memory, population };
  const prepared = await prepareBpmnDefinitionMessageStart(await request(host));
  if (prepared.status !== EngineDefinitionMessageStartStatus.Admitted) throw new Error("not admitted");
  const start = { ...await request(host), expectedIntent: prepared.intent, deployment: await deploymentOf(host) };
  readable = false;
  assert.deepEqual(await startBpmnDefinitionMessageStart(start),
    { status: EngineDefinitionMessageStartStatus.Started });
});

test("the selected Message start runs once under its address, opening the model's User Task", async () => {
  const host = testHost();
  const prepared = await prepareBpmnDefinitionMessageStart(await request(host));
  assert.equal(prepared.status, EngineDefinitionMessageStartStatus.Admitted);
  if (prepared.status !== EngineDefinitionMessageStartStatus.Admitted) return;
  const deployment = await deploymentOf(host);
  const started = await startBpmnDefinitionMessageStart({ ...await request(host), expectedIntent: prepared.intent, deployment });
  assert.deepEqual(started, { status: EngineDefinitionMessageStartStatus.Started });
  assert.deepEqual(await startBpmnDefinitionMessageStart({ ...await request(host), expectedIntent: prepared.intent, deployment }), { ...started, found: true });
  const work = await observeOpenWork({
    host,
    locator: engineProcessLocatorForCanonicalProcess(testPopulation, "message-instance"),
    hostingProcessInstanceId: "message-instance",
  });
  assert.equal(work.status, EngineOpenWorkStatus.Open);
  if (work.status === EngineOpenWorkStatus.Open) assert.equal(work.openUserTasks[0]?.id.elementId, "UserTask_Approve");
  assert.equal(await describeBpmnDefinitionMessageStart({
    host, workflowId: engineDefinitionMessageStartWorkflowId(testPopulation, "message-instance"), expectedIntent: prepared.intent }),
    EngineStartDescriptionStatus.Matching);
});

test("the business key of a Message start belongs to its intent, and a start without one has the intent it had before there were keys", async () => {
  const host = testHost();
  const intentOf = async (added: Readonly<{ businessKey?: string | null }>) => {
    const prepared = await prepareBpmnDefinitionMessageStart({ ...await request(host), ...added });
    if (prepared.status !== EngineDefinitionMessageStartStatus.Admitted) throw new Error("not admitted");
    return prepared.intent.intentSha256;
  };
  const without = await intentOf({});
  assert.equal(without, "17d49364288512e9296db69eeaf3ebec1270530ef9c936950524a2bcbf54d660");
  assert.equal(await intentOf({ businessKey: null }), without);
  const named = await intentOf({ businessKey: "4711" });
  assert.notEqual(named, without);
  assert.equal(await intentOf({ businessKey: "4711" }), named);
  assert.notEqual(await intentOf({ businessKey: "4712" }), named);
  await assert.rejects(intentOf({ businessKey: "" }), TypeError);
});

test("the instance publishes the business key its Message start named, and another key at its address is another start", async () => {
  const host = testHost();
  const named = { ...await request(host), businessKey: "4711" };
  const prepared = await prepareBpmnDefinitionMessageStart(named);
  if (prepared.status !== EngineDefinitionMessageStartStatus.Admitted) throw new Error("not admitted");
  const deployment = await deploymentOf(host);
  const wrong = await startBpmnDefinitionMessageStart({ ...named, businessKey: "4712", expectedIntent: prepared.intent, deployment });
  assert.equal("failure" in wrong && wrong.failure.code, EngineDefinitionMessageStartFailureCode.ConstructorDrift);
  assert.deepEqual(await startBpmnDefinitionMessageStart({ ...named, expectedIntent: prepared.intent, deployment }), { status: EngineDefinitionMessageStartStatus.Started });
  const definition = { ref: { definitionKey: named.expectedProcessId, version: named.version, sha256: named.expectedSha256 }, profile: named.profile.id, sourceOverlay: null };
  const page = await observeEngineProcessFlowNodeOccurrences({
    host, locator: engineProcessLocatorForCanonicalProcess(testPopulation, "message-instance"), definition, processInstanceId: "message-instance", afterRevision: 0 });
  if (page.status !== EnginePublicationStatus.Available) throw new Error("not published");
  assert.deepEqual(page.batches.flatMap(({ transitions }) => transitions).flatMap(({ instances }) => instances ?? []),
    [{ processInstanceId: "message-instance", definition: null, businessKey: "4711", caller: null }]);
  const other = await prepareBpmnDefinitionMessageStart({ ...named, businessKey: "4712" });
  if (other.status !== EngineDefinitionMessageStartStatus.Admitted) throw new Error("not admitted");
  assert.equal(await describeBpmnDefinitionMessageStart({ host, workflowId: named.workflowId, expectedIntent: other.intent }), EngineStartDescriptionStatus.Divergent);
});

test("a start another constructor's protocol marked is never established by the memo it retains", async () => {
  const host = testHost();
  const prepared = await prepareBpmnDefinitionMessageStart(await request(host));
  if (prepared.status !== EngineDefinitionMessageStartStatus.Admitted) throw new Error("not admitted");
  await startBpmnDefinitionMessageStart({
    ...await request(host), expectedIntent: prepared.intent, deployment: await deploymentOf(host) });
  const older = { ...prepared.intent, protocol: "message-start-v0" };
  const processes: EngineHost["processes"] = Object.assign(Object.create(host.processes), {
    describe: async (workflowId: string) => {
      const retained = await host.processes.describe(workflowId);
      return retained === null ? null : { ...retained, memo: { ...retained.memo, intent: older } };
    },
  });
  assert.equal(await describeBpmnDefinitionMessageStart({
    host: { ...host, processes }, workflowId: engineDefinitionMessageStartWorkflowId(testPopulation, "message-instance"),
    expectedIntent: older }), EngineStartDescriptionStatus.Missing);
});

test("a Message start whose step fails again and again is described as failing until the step succeeds", async () => {
  const host = testHost();
  const prepared = await prepareBpmnDefinitionMessageStart(await request(host));
  if (prepared.status !== EngineDefinitionMessageStartStatus.Admitted) throw new Error("not admitted");
  await startBpmnDefinitionMessageStart({ ...await request(host), expectedIntent: prepared.intent, deployment: await deploymentOf(host) });
  let failing: EngineFailingReason | null = EngineFailingReason.NotFinished;
  const processes: EngineHost["processes"] = Object.assign(Object.create(host.processes), {
    describe: async (workflowId: string) => {
      const retained = await host.processes.describe(workflowId);
      return retained === null ? null : { ...retained, failing };
    },
    hostView: (workflowId: string) => host.processes.hostView(workflowId),
  });
  const described = () => describeBpmnDefinitionMessageStart({ host: { ...host, processes },
    workflowId: engineDefinitionMessageStartWorkflowId(testPopulation, "message-instance"), expectedIntent: prepared.intent });
  assert.equal(await described(), EngineStartDescriptionStatus.Failing);
  failing = null;
  assert.equal(await described(), EngineStartDescriptionStatus.Matching);
});

for (const verdict of ["commits", "refuses"] as const) {
  test(`a description racing a Message start the kernel ${verdict} answers pending, then that start's own verdict`, async () => {
    const held = heldStart(testHost());
    const prepared = await prepareBpmnDefinitionMessageStart(await request(held.host));
    if (prepared.status !== EngineDefinitionMessageStartStatus.Admitted) throw new Error("not admitted");
    const describe = () => describeBpmnDefinitionMessageStart({
      host: held.host, workflowId: engineDefinitionMessageStartWorkflowId(testPopulation, "message-instance"), expectedIntent: prepared.intent });
    const started = startBpmnDefinitionMessageStart({
      ...await request(held.host), expectedIntent: prepared.intent, deployment: await deploymentOf(held.host),
    });
    await held.reached;
    assert.equal(await describe(), EngineStartDescriptionStatus.Pending);
    held.release(verdict);
    assert.equal((await started).status,
      verdict === "commits" ? EngineDefinitionMessageStartStatus.Started : EngineDefinitionMessageStartStatus.Rejected);
    assert.equal(await describe(),
      verdict === "commits" ? EngineStartDescriptionStatus.Matching : EngineStartDescriptionStatus.NotCommitted);
  });
}

test("a Message start the definition does not publish is refused; changed capabilities are drift", async () => {
  const host = testHost();
  const unselected = await prepareBpmnDefinitionMessageStart({
    ...await request(host),
    messageStart: { startEventId: "MessageStart_ApprovalRequest", channel: { ...channel, messageId: "Other" } },
  });
  assert.equal(unselected.status, EngineDefinitionMessageStartStatus.Rejected);
  if (unselected.status === EngineDefinitionMessageStartStatus.Rejected) {
    assert.equal(unselected.failure.code, EngineDefinitionMessageStartFailureCode.CapabilityNotSelected);
  }
  const drifted = await prepareBpmnDefinitionMessageStart({ ...await request(host), expectedStarts: [] });
  assert.equal(drifted.status, EngineDefinitionMessageStartStatus.IntegrityFailure);
  if (drifted.status === EngineDefinitionMessageStartStatus.IntegrityFailure) {
    assert.equal(drifted.failure.code, EngineDefinitionMessageStartFailureCode.CapabilityDrift);
  }
});

test("a Message start under an identity of the engine's own form is refused", async () => {
  const refused = await prepareBpmnDefinitionMessageStart({ ...await request(testHost()), processInstanceId: "timer:1:1:1:S:0" });
  assert.equal(refused.status, EngineDefinitionMessageStartStatus.Rejected);
  if (refused.status === EngineDefinitionMessageStartStatus.Rejected) assert.equal(refused.failure.code, engineInstanceIdentityReservedCode);
});
