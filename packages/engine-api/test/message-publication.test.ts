/**
 * Message publication without a process target, by channel or by Message name: the population delivers it to the one
 * open wait whose criteria, business key and address match at delivery time among the selected deployments' instances,
 * or, outside executions-only, starts the one Message start candidate; none is `noMatch`, several `ambiguous`. A
 * repeated command identifier answers the recorded result, other content under it is an identity conflict, and every
 * settled publication is read back by its command identifier. A population that refuses a request before accepting it
 * answers the typed refusal, and throws only where it could not find out about an earlier sending.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus,
  EngineDefinitionStartStatus,
  EngineMessagePublicationMode,
  EngineDeploymentStatus,
  EnginePopulationCommandStatus,
  EnginePopulationResolutionKind,
  EnginePopulationResultStatus,
  EnginePublicationStatus,
  compileBpmnDefinition,
  engineDefinitionNotDeployedCode,
  engineProcessLocatorForCanonicalProcess,
  engineProcessLocatorForWorkflowId,
  engineMessageContentSha256,
  observeEnginePopulationResult,
  observeEngineProcessExecution,
  publishEngineMessage,
  publishedEngineStart,
  registerEngineDeployment,
  startBpmnDefinitionVersion,
  type EngineBinding,
  type EngineDefinitionIdentity,
  type EngineHost,
  type EngineMessagePublicationRequest,
  type EngineProfile,
  type EngineValue,
} from "@bpmn-lean/engine-api";
import { EarlierUnreadError, NotTakenError, Scheduling, type CommandAnswer } from "@bpmn-lean/temporal-host/host";

import { cibProfile, deployed, limits, scenarioBytes, servesEverything, sha256, testHost, testPopulation, type TestHost } from "./support.ts";

/** Modeled key correlation (CIB-LIM-0002): a key matches as a Process-variable criterion named by the key. */
const keyProfile: EngineProfile = { id: "test-correlation", relations: ["CIB-AGR-0001", "CIB-OP-0001", "CIB-LIM-0002"] };
/** Message names as addresses (CIB-LIM-0022), API criteria and installed delivery variables (CIB-EXT-0025). */
const criteriaProfile = await cibProfile();

const settlementChannel = {
  kind: "operationMessage",
  interfaceId: "Interface_ClearingHouse",
  interfaceOperationId: "Operation_ConfirmSettlement",
  messageId: "Message_SettlementConfirmed",
} as const;
const correlationKey = "CorrelationKey_SettlementReference";

const orderModel = "open-rows/message-correlation-criteria/order-confirmation.bpmn";
const intakeModel = "open-rows/message-start-population/confirmation-intake.bpmn";
const payloadModel = "open-rows/message-payload-catches/payload-catches.bpmn";

const text = (value: string) => ({ kind: "string", value }) as const;
const locatorOf = (instance: string) => engineProcessLocatorForCanonicalProcess(testPopulation, instance);

type Model = Readonly<{ path: string; sourceId: string; processId: string; profile: EngineProfile }>;
const settlement: Model = { path: "message-key-correlation/process.bpmn", sourceId: "settlement", processId: "Process_SettlementCorrelation", profile: keyProfile };
const orders: Model = { path: orderModel, sourceId: "orders", processId: "Process_OrderConfirmation", profile: criteriaProfile };
const intake: Model = { path: intakeModel, sourceId: "intake", processId: "Process_ConfirmationIntake", profile: criteriaProfile };
const collections: Model = { path: "open-rows/receive-task-payload-correlation/embedded-payment.bpmn", sourceId: "collections", processId: "Process_EmbeddedPayment", profile: criteriaProfile };
const arrivals: Model = { path: "open-rows/message-start-population/payment-arrival.bpmn", sourceId: "arrivals", processId: "Process_PaymentArrival", profile: criteriaProfile };
const payloads: Model = { path: payloadModel, sourceId: "payloads", processId: "Process_PayloadCatches", profile: criteriaProfile };

async function identity(model: Model): Promise<EngineDefinitionIdentity> {
  const bytes = await scenarioBytes(model.path);
  const compiled = await compileBpmnDefinition({ bytes, sourceId: model.sourceId, profile: model.profile, limits });
  if (compiled.status !== EngineDefinitionCompilationStatus.Accepted) throw new Error(`not admitted: ${compiled.diagnostics[0].code}`);
  return { ...compiled.definition, ref: { ...compiled.definition.ref, version: 1 } };
}

async function deploy(host: TestHost, model: Model): Promise<void> {
  const bytes = await scenarioBytes(model.path);
  await deployed({
    host, bytes, sourceId: model.sourceId, expectedSha256: await sha256(bytes), profile: model.profile,
    expectedProcessId: model.processId, version: 1, limits,
  });
}

async function start(host: TestHost, model: Model, instance: string, variables: readonly EngineBinding[]): Promise<void> {
  const bytes = await scenarioBytes(model.path);
  const started = await startBpmnDefinitionVersion({
    host, bytes, sourceId: model.sourceId, expectedSha256: await sha256(bytes), profile: model.profile,
    expectedProcessId: model.processId, version: 1, processInstanceId: instance, initialVariables: variables, limits,
  });
  assert.equal(started.status, EngineDefinitionStartStatus.Started);
}

/** The committed variables of `instance`, read through the public execution publication. */
async function variablesOf(host: TestHost, model: Model, instance: string): Promise<readonly EngineBinding[]> {
  const page = await observeEngineProcessExecution({
    host, locator: locatorOf(instance), definition: await identity(model), processInstanceId: instance, afterRevision: 0,
  });
  if (page.status !== EnginePublicationStatus.Available || page.current === null) throw new Error("no committed state");
  return page.current.state.variables;
}

const request = (host: TestHost, overrides: Partial<EngineMessagePublicationRequest>): EngineMessagePublicationRequest => ({
  host,
  commandId: "publication-1",
  message: { kind: "name", name: "order-confirmed" },
  definition: null,
  criteria: [],
  payload: null,
  variables: [],
  businessKey: null,
  mode: EngineMessagePublicationMode.ExecutionsOnly,
  ...overrides,
});

/** Two orders waiting at their confirmation catch, `A-1` and `B-2`. */
async function waitingOrders(): Promise<TestHost> {
  const host = testHost();
  await deploy(host, orders);
  await start(host, orders, "order-a", [{ name: "orderId", value: text("A-1") }]);
  await start(host, orders, "order-b", [{ name: "orderId", value: text("B-2") }]);
  return host;
}

const onOrder = (orderId: string) => [{ target: { kind: "processVariable", name: "orderId" }, expected: text(orderId) }] as const;

test("a publication by name reaches the one instance its criterion matches and installs its variables there", async () => {
  const host = await waitingOrders();
  const published = await publishEngineMessage(request(host, {
    criteria: onOrder("B-2"), variables: [{ name: "confirmedBy", value: text("ops") }],
  }));
  assert.deepEqual(published, {
    status: EnginePopulationCommandStatus.Resolved,
    result: {
      commandId: "publication-1",
      ingressOrdinal: 1,
      resolution: {
        kind: EnginePopulationResolutionKind.Committed,
        target: { processInstanceId: "order-b", elementId: "AwaitConfirmation", activation: 1 },
        locator: locatorOf("order-b"),
        cascade: [],
      },
    },
  });
  assert.deepEqual((await variablesOf(host, orders, "order-b")).find((binding) => binding.name === "confirmedBy"),
    { name: "confirmedBy", value: text("ops") });
  assert.equal((await variablesOf(host, orders, "order-a")).some((binding) => binding.name === "confirmedBy"), false);
});

test("a publication by name or by channel reaches a waiting Receive Task before a Message start of the same name", async () => {
  const addresses = [
    { kind: "name", name: "paymentReceived" }, { kind: "channel", channel: { kind: "directMessage", messageId: "Message_Payment" } },
  ] as const;
  for (const message of addresses) {
    const host = testHost();
    await deploy(host, collections);
    await deploy(host, arrivals);
    await start(host, collections, "order-a", [{ name: "orderId", value: text("A-1") }]);
    await start(host, collections, "order-b", [{ name: "orderId", value: text("B-2") }]);
    const published = await publishEngineMessage(request(host, {
      message, mode: EngineMessagePublicationMode.Any, criteria: onOrder("B-2"), variables: [{ name: "paidBy", value: text("bank") }],
    }));
    assert.deepEqual(published.status === EnginePopulationCommandStatus.Resolved && published.result.resolution, {
      kind: EnginePopulationResolutionKind.Committed,
      target: { processInstanceId: "order-b", elementId: "AwaitPayment", activation: 1 },
      locator: locatorOf("order-b"),
      cascade: [],
    }, message.kind);
    assert.deepEqual((await variablesOf(host, collections, "order-b")).find((binding) => binding.name === "paidBy"),
      { name: "paidBy", value: text("bank") });
    assert.equal((await variablesOf(host, collections, "order-a")).some((binding) => binding.name === "paidBy"), false);
  }
});

test("a result names the deployments a Signal could not ask, and one that names none of them is no result", async () => {
  const host = await waitingOrders();
  const answering = (lostDeployments: unknown): TestHost => ({ ...host, population: { ...host.population,
    command: async (kind, command) => ({ ...await host.population.command(kind, command), lostDeployments }) as CommandAnswer } });
  const published = await publishEngineMessage(request(answering({ count: 2, first: 7 }), { criteria: onOrder("B-2") }));
  assert.deepEqual(published.status === EnginePopulationCommandStatus.Resolved && published.result.lostDeployments, { count: 2, first: 7 });
  for (const malformed of [null, {}, { count: 1 }, { count: 0, first: 1 }, { count: 1, first: 0 }, { count: "1", first: 1 }, { count: 1, first: 1.5 }]) {
    await assert.rejects(publishEngineMessage(request(answering(malformed), { criteria: onOrder("B-2") })), TypeError, JSON.stringify(malformed));
  }
});

test("several matching instances, none, and another business key change no instance", async () => {
  const host = await waitingOrders();
  const resolution = async (commandId: string, overrides: Partial<EngineMessagePublicationRequest>) => {
    const published = await publishEngineMessage(request(host, { commandId, ...overrides }));
    return published.status === EnginePopulationCommandStatus.Resolved ? published.result.resolution : published;
  };
  assert.deepEqual(await resolution("ambiguous", {}), { kind: EnginePopulationResolutionKind.Ambiguous });
  assert.deepEqual(await resolution("unmatched", { criteria: onOrder("Z-9") }), { kind: EnginePopulationResolutionKind.NoMatch });
  assert.deepEqual(await resolution("other-key", { criteria: onOrder("A-1"), businessKey: "ORD-9" }),
    { kind: EnginePopulationResolutionKind.NoMatch });
  const matched = await resolution("matched", { criteria: onOrder("A-1") });
  assert.equal("kind" in matched && matched.kind, EnginePopulationResolutionKind.Committed);
});

test("a model under modeled keys takes no criterion from a Message sent by name to a model whose names address", async () => {
  const host = await waitingOrders();
  await deploy(host, settlement);
  const resolution = async (commandId: string, overrides: Partial<EngineMessagePublicationRequest>) => {
    const published = await publishEngineMessage(request(host, { commandId, ...overrides }));
    return published.status === EnginePopulationCommandStatus.Resolved ? published.result.resolution : published;
  };
  const inOrderB = { criteria: [{ target: { kind: "processInstance" }, expected: text("order-b") }] } as const;
  const byChannel = await resolution("by-channel", { ...inOrderB, message: { kind: "channel", channel: settlementChannel } });
  assert.deepEqual(byChannel, { kind: EnginePopulationResolutionKind.Unsupported, code: "profile-message-correlation-api-criteria" });
  const byName = await resolution("by-name", inOrderB);
  assert.deepEqual("target" in byName && byName.target, { processInstanceId: "order-b", elementId: "AwaitConfirmation", activation: 1 });
});

/** A parallel loop over `items`, each instance waiting for a payment: in a catch named by its item, or in a process called under it. */
const itemLoop = '<multiInstanceLoopCharacteristics camunda:collection="items" camunda:elementVariable="item"/>';
const between = (prefix: string, step: string, id: string) => `<startEvent id="${prefix}Start"/>${step}<endEvent id="${prefix}End"/>
  <sequenceFlow id="${prefix}In" sourceRef="${prefix}Start" targetRef="${id}"/><sequenceFlow id="${prefix}Out" sourceRef="${id}" targetRef="${prefix}End"/>`;
const itemModel = (message: string, step: string, called = "") => new TextEncoder().encode(`<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL"
  xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Items" targetNamespace="urn:items"><message id="Paid" name="${message}"/>
  <process id="Payments" isExecutable="true">${between("Outer", step, "Each")}</process>${called}</definitions>`);
const namedByItem = itemModel("paid-${item}", `<subProcess id="Each">${itemLoop}${between("Inner",
  '<intermediateCatchEvent id="Await"><messageEventDefinition id="AwaitPaid" messageRef="Paid"/></intermediateCatchEvent>', "Await")}</subProcess>`);
const calledPerItem = itemModel("paid", `<callActivity id="Each" calledElement="Payment"><extensionElements><camunda:in businessKey="\${item}"/></extensionElements>${itemLoop}</callActivity>`,
  `<process id="Payment" isExecutable="true">${between("Called", '<receiveTask id="Await" messageRef="Paid"/>', "Await")}</process>`);

const itemAddresses: readonly (readonly [way: string, bytes: Uint8Array, address: (item: string) => Partial<EngineMessagePublicationRequest>])[] = [
  ["a Message name that contains it", namedByItem, (item: string) => ({ message: { kind: "name", name: `paid-${item}` } })],
  ["the business key of the process called for it", calledPerItem, (item: string) => ({ message: { kind: "name", name: "paid" }, businessKey: item })],
];
for (const [way, bytes, address] of itemAddresses) {
  test(`one item of a parallel loop is reached by ${way}, once`, async () => {
    const host = testHost();
    const started = await startBpmnDefinitionVersion(await deployed({
      host, bytes, sourceId: "items", expectedSha256: await sha256(bytes), profile: criteriaProfile, expectedProcessId: "Payments", version: 1,
      processInstanceId: "payments", initialVariables: [{ name: "items", value: { kind: "list", value: [text("apple"), text("pear")] } }], limits,
    }));
    assert.equal(started.status, EngineDefinitionStartStatus.Started);
    const publish = async (commandId: string, item: string) => {
      const published = await publishEngineMessage(request(host, { commandId, ...address(item) }));
      return published.status === EnginePopulationCommandStatus.Resolved ? published.result.resolution.kind : published;
    };
    assert.equal(await publish("pear", "pear"), EnginePopulationResolutionKind.Committed);
    assert.equal(await publish("pear-again", "pear"), EnginePopulationResolutionKind.NoMatch);
    assert.equal(await publish("apple", "apple"), EnginePopulationResolutionKind.Committed);
  });
}

test("a payload reaches the Data Output of the catch it is published to; a catch without one refuses it", async () => {
  const host = testHost();
  await deploy(host, payloads);
  await start(host, payloads, "payloads", [{ name: "items", value: { kind: "stringList", value: [] } }]);
  const quoted = await publishEngineMessage(request(host, { message: { kind: "name", name: "quote" }, payload: text("quote 7") }));
  assert.equal(quoted.status === EnginePopulationCommandStatus.Resolved && quoted.result.resolution.kind,
    EnginePopulationResolutionKind.Committed);
  assert.deepEqual((await variablesOf(host, payloads, "payloads")).find((binding) => binding.name === "Property_Quote"),
    { name: "Property_Quote", value: text("quote 7") });

  const ordered = await waitingOrders();
  const refused = await publishEngineMessage(request(ordered, { criteria: onOrder("A-1"), payload: text("unexpected") }));
  assert.deepEqual(refused.status === EnginePopulationCommandStatus.Resolved && refused.result.resolution, {
    kind: EnginePopulationResolutionKind.Failed,
    target: { processInstanceId: "order-a", elementId: "AwaitConfirmation", activation: 1 },
    locator: locatorOf("order-a"),
    outcome: "rejected",
    code: "message-payload-not-accepted",
  });
});

test("outside executions-only a publication no wait takes starts the one Message start of the selected key", async () => {
  const host = testHost();
  await deploy(host, intake);
  const executionsOnly = await publishEngineMessage(request(host, { commandId: "waits-only" }));
  assert.equal(executionsOnly.status === EnginePopulationCommandStatus.Resolved && executionsOnly.result.resolution.kind,
    EnginePopulationResolutionKind.NoMatch);
  const started = await publishEngineMessage(request(host, {
    commandId: "starts", mode: EngineMessagePublicationMode.Any,
    definition: { kind: "currentVersion", definitionKey: "Process_ConfirmationIntake" },
  }));
  assert.equal(started.status, EnginePopulationCommandStatus.Resolved);
  if (started.status !== EnginePopulationCommandStatus.Resolved) return;
  assert.equal(started.result.resolution.kind, EnginePopulationResolutionKind.FanOut);
  if (started.result.resolution.kind !== EnginePopulationResolutionKind.FanOut) return;
  const [entry] = started.result.resolution.entries;
  assert.equal(entry?.kind, "started");
  if (entry?.kind !== "started") return;
  assert.deepEqual({ ...entry, processInstanceId: null, locator: null },
    { kind: "started", processInstanceId: null, locator: null, deploymentId: 1, version: 1, startEventId: "StartConfirmation" });

  // The started instance publishes like one a caller started, and only as the definition and instance it runs.
  const definition = await identity(intake);
  const observed = (expected: EngineDefinitionIdentity, processInstanceId: string) => observeEngineProcessExecution({
    host, locator: entry.locator, definition: expected, processInstanceId, afterRevision: 0 });
  const execution = await observed(definition, entry.processInstanceId);
  assert.equal(execution.status, EnginePublicationStatus.Available);
  if (execution.status === EnginePublicationStatus.Available) {
    assert.equal(execution.current?.state.instanceId, entry.processInstanceId);
  }
  await deploy(host, orders);
  for (const other of [
    await observed(definition, "another"),
    await observed(await identity(orders), entry.processInstanceId),
    await observed({ ...definition, ref: { ...definition.ref, version: 2 } }, entry.processInstanceId),
  ]) {
    assert.equal(other.status, EnginePublicationStatus.IntegrityFailure);
  }
  assert.equal(entry.locator, locatorOf(entry.processInstanceId));
  const unknownKey = await publishEngineMessage(request(host, {
    commandId: "unknown-key", mode: EngineMessagePublicationMode.StartOnly, definition: { kind: "currentVersion", definitionKey: "Process_Unknown" },
  }));
  assert.deepEqual(unknownKey.status === EnginePopulationCommandStatus.Resolved && unknownKey.result.resolution,
    { kind: EnginePopulationResolutionKind.Rejected, code: engineDefinitionNotDeployedCode });
});

test("the instance that a publication started is told from those its Signals started, in whatever order the entries stand", async () => {
  const host = testHost();
  await deploy(host, intake);
  const starts = async (commandId: string) => {
    const published = await publishEngineMessage(request(host, { commandId, mode: EngineMessagePublicationMode.StartOnly }));
    if (published.status !== EnginePopulationCommandStatus.Resolved || published.result.resolution.kind !== EnginePopulationResolutionKind.FanOut) throw new Error("started nothing");
    return published.result.resolution.entries;
  };
  const [[own], [other]] = [await starts("own"), await starts("other")];
  assert.ok(own?.kind === "started" && other?.kind === "started");
  for (const entries of [[own], [own, other], [other, own]]) assert.equal(publishedEngineStart("own", entries), own);
  assert.equal(publishedEngineStart("own", [other]), null);
  const failed = { kind: "failed", receiver: { kind: "start", deploymentId: 1, startEventId: "StartConfirmation" }, outcome: "semanticFailure", code: "c" } as const;
  assert.equal(publishedEngineStart("own", [failed]), failed, "a start that failed threw no Signal");
  assert.equal(publishedEngineStart("own", [failed, own]), own);
  assert.equal(publishedEngineStart("own", []), null);
});

test("a publication whose Signals are still under way is pending with what it did by itself", async () => {
  const host = await waitingOrders();
  const pending = async (reached: unknown) => await observeEnginePopulationResult({ host: { ...host, population: { ...host.population,
    result: async () => ({ kind: "pending", ...reached === undefined ? {} : { reached } }) as never } }, commandId: "m" });
  const target = { processInstanceId: "order-a", elementId: "Confirmed", activation: 1 };
  assert.deepEqual(await pending(undefined), { status: EnginePopulationResultStatus.Pending });
  assert.deepEqual(await pending({ resolution: { kind: "committed", target }, chain: "order-a-chain" }), { status: EnginePopulationResultStatus.Pending,
    reached: { kind: EnginePopulationResolutionKind.Committed, target, locator: engineProcessLocatorForWorkflowId("order-a-chain"), cascade: [] } });
  await assert.rejects(pending({ resolution: { kind: "unheardOf" }, chain: null }), TypeError);
});

test("a settled publication is read back by its command identifier; an unknown identifier is unknown", async () => {
  const host = await waitingOrders();
  const published = await publishEngineMessage(request(host, { criteria: onOrder("A-1") }));
  assert.equal(published.status, EnginePopulationCommandStatus.Resolved);
  if (published.status !== EnginePopulationCommandStatus.Resolved) return;
  assert.deepEqual(await observeEnginePopulationResult({ host, commandId: "publication-1" }),
    { status: EnginePopulationResultStatus.Settled, result: published.result });
  assert.deepEqual(await observeEnginePopulationResult({ host, commandId: "publication-2" }), { status: EnginePopulationResultStatus.Unknown });
});

test("a publication is asked for by its content too, and another one's answer under the same identifier is not taken for its own", async () => {
  const host = await waitingOrders();
  const own = request(host, { criteria: onOrder("A-1") });
  const asked = (publication: EngineMessagePublicationRequest, commandId = publication.commandId) =>
    observeEnginePopulationResult({ host, commandId, contentSha256: engineMessageContentSha256(publication) });
  assert.deepEqual(await asked(own), { status: EnginePopulationResultStatus.Unknown });
  const published = await publishEngineMessage(own);
  assert.ok(published.status === EnginePopulationCommandStatus.Resolved);
  assert.deepEqual(await asked(own), { status: EnginePopulationResultStatus.Settled, result: published.result });
  const others = [{ criteria: onOrder("B-1") }, { variables: [{ name: "paid", value: text("yes") }] }, { businessKey: "k" }, { payload: text("p") },
    { mode: EngineMessagePublicationMode.Any }, { message: { kind: "name", name: "other" } as const }];
  for (const other of others) {
    assert.deepEqual(await asked({ ...own, ...other }), { status: EnginePopulationResultStatus.OtherContent }, JSON.stringify(other));
  }
  const refused = { kind: "settled", answer: { commandId: "m", ordinal: 2, atMs: 0, chain: null, resolution: { kind: "rejected", code: "command-content-mismatch" } } };
  assert.deepEqual(await observeEnginePopulationResult({ host: { ...host, population: { ...host.population, result: async () => refused as never } }, commandId: "m", contentSha256: "0" }),
    { status: EnginePopulationResultStatus.OtherContent });
});

test("a channel publication delivers by the modeled correlation key at delivery time", async () => {
  const host = testHost();
  await deploy(host, settlement);
  // The model's first catch writes the settlement reference its correlated catch then waits on.
  for (const [index, reference] of ["settlement-42", "settlement-43"].entries()) {
    const instance = `settlement-${String(index)}`;
    await start(host, settlement, instance, []);
    const initialized = await host.processes.deliver(decodeURIComponent(locatorOf(instance).slice("bpmn-process:".length)), {
      kind: "deliver", commandId: `initialize-${instance}`,
      occurrence: { processInstanceId: instance, elementId: "MessageCatch_InitialSettlement", activation: 1 },
      trigger: { kind: "message", channel: settlementChannel }, payload: text(reference),
    });
    assert.equal(initialized.outcome, "committed");
  }
  const settlementIdentity = await identity(settlement);
  const keyed = (commandId: string, reference: string) => publishEngineMessage(request(host, {
    commandId, message: { kind: "channel", channel: settlementChannel },
    definition: { kind: "version", definition: settlementIdentity },
    criteria: [{ target: { kind: "processVariable", name: correlationKey }, expected: text(reference) }],
  }));
  const first = await keyed("publication-1", "settlement-43");
  assert.deepEqual(first.status === EnginePopulationCommandStatus.Resolved && first.result.resolution, {
    kind: EnginePopulationResolutionKind.Committed,
    target: { processInstanceId: "settlement-1", elementId: "MessageCatch_CorrelatedSettlement", activation: 1 },
    locator: locatorOf("settlement-1"),
    cascade: [],
  });
  // A repeat answers the recorded result under the population's next ordinal (population contract §7).
  assert.deepEqual(await keyed("publication-1", "settlement-43"),
    first.status === EnginePopulationCommandStatus.Resolved ? { ...first, result: { ...first.result, ingressOrdinal: 2 } } : null);
  assert.deepEqual(await keyed("publication-1", "settlement-42"), { status: EnginePopulationCommandStatus.IdentityConflict });
  const again = await keyed("publication-2", "settlement-43");
  assert.deepEqual(again.status === EnginePopulationCommandStatus.Resolved && again.result.resolution,
    { kind: EnginePopulationResolutionKind.NoMatch });
});

test("a publication sends the content it was called with, whatever becomes of the caller's objects while the version is read", async () => {
  const host = await waitingOrders();
  const criteria = [{ target: { kind: "processVariable" as const, name: "orderId" }, expected: text("B-2") }];
  const sent = { ...request(host, { definition: { kind: "version", definition: await identity(orders) } }), criteria };
  const answer = publishEngineMessage(sent);
  criteria[0]!.expected = text("A-1");
  Object.assign(sent, { host: testHost(), message: { kind: "name", name: "other" }, businessKey: "other" });
  const published = await answer;
  assert.equal(published.status === EnginePopulationCommandStatus.Resolved &&
    published.result.resolution.kind === EnginePopulationResolutionKind.Committed && published.result.resolution.target.processInstanceId, "order-b");
});

test("a publication to an undeployed version, or to a deployment that serves no Messages, is refused before any process", async () => {
  const definition = await identity(orders);
  assert.deepEqual(await publishEngineMessage(request(testHost(), { definition: { kind: "version", definition } })), {
    status: EnginePopulationCommandStatus.Refused,
    failure: { code: engineDefinitionNotDeployedCode, evidence: "No population registration holds the definition version." },
  });
  assert.deepEqual(await publishEngineMessage(request(testHost({ ...servesEverything, messages: false }), {})), {
    status: EnginePopulationCommandStatus.Refused,
    failure: { code: "host.messages", evidence: "The deployment does not serve Messages." },
  });
});

test("a payload the value codec cannot read is refused before acceptance with a typed answer, and the population records nothing", async () => {
  const host = await waitingOrders();
  const published = await publishEngineMessage(request(host, {
    criteria: onOrder("A-1"), payload: { kind: "date", value: "2026-11-14" } as unknown as EngineValue,
  }));
  assert.equal(published.status, EnginePopulationCommandStatus.Refused);
  if (published.status !== EnginePopulationCommandStatus.Refused) return;
  assert.match(published.failure.code, /^malformed-command: /u);
  assert.equal(published.failure.evidence, `The population refused this sending of the publication (${published.failure.code}). No earlier one is known.`);
  assert.deepEqual(await observeEnginePopulationResult({ host, commandId: "publication-1" }), { status: EnginePopulationResultStatus.Unknown });
  const retried = await publishEngineMessage(request(host, { criteria: onOrder("A-1") }));
  assert.equal(retried.status === EnginePopulationCommandStatus.Resolved && retried.result.resolution.kind,
    EnginePopulationResolutionKind.Committed, "the same command identifier, now readable, reaches the still open wait");
});

test("a population running under another chain configuration refuses a registration and a publication with typed answers", async () => {
  const host = await waitingOrders();
  const conflicting: EngineHost = {
    ...host,
    population: host.processes.population(testPopulation, { scheduling: Scheduling.Durable, historyEventBudget: 5 }),
  };
  const code = "host.population.configurationConflict";
  const bytes = await scenarioBytes(intake.path);
  assert.deepEqual(await registerEngineDeployment({
    host: conflicting, bytes, sourceId: intake.sourceId, expectedSha256: await sha256(bytes), profile: intake.profile,
    expectedProcessId: intake.processId, version: 1, limits,
  }), {
    status: EngineDeploymentStatus.Undecided,
    failure: { code, evidence: `The population refused this sending of the registration (${code}), which decides nothing about the version.` },
  });
  assert.deepEqual(await publishEngineMessage(request(host, { host: conflicting, criteria: onOrder("A-1") })), {
    status: EnginePopulationCommandStatus.Refused,
    failure: { code, evidence: `The population refused this sending of the publication (${code}). No earlier one is known.` },
  });
  assert.deepEqual(await observeEnginePopulationResult({ host: conflicting, commandId: "publication-1" }),
    { status: EnginePopulationResultStatus.Unknown }, "a reading takes no configuration, as the ingress's Query does");
  const published = await publishEngineMessage(request(host, { criteria: onOrder("A-1") }));
  assert.equal(published.status === EnginePopulationCommandStatus.Resolved && published.result.resolution.kind,
    EnginePopulationResolutionKind.Committed, "the refused requests left the population unchanged");
});

// Whoever records a refusal of the retry of an answer that was lost would deny a registration or publication that took effect.
test("under another chain configuration a registered version is registered still, and a refused publication tells of an earlier sending", async () => {
  const host = await waitingOrders();
  const conflicting: EngineHost = {
    ...host,
    population: host.processes.population(testPopulation, { scheduling: Scheduling.Durable, historyEventBudget: 5 }),
  };
  const code = "host.population.configurationConflict";
  const bytes = await scenarioBytes(orders.path);
  const registration = { bytes, sourceId: orders.sourceId, expectedSha256: await sha256(bytes), profile: orders.profile,
    expectedProcessId: orders.processId, version: 1, limits };
  assert.deepEqual(await registerEngineDeployment({ ...registration, host: conflicting }), await registerEngineDeployment({ ...registration, host }));
  const publication = { criteria: onOrder("A-1") };
  const published = await publishEngineMessage(request(host, publication));
  assert.equal(published.status, EnginePopulationCommandStatus.Resolved);
  assert.deepEqual(await publishEngineMessage(request(host, { ...publication, host: conflicting })), {
    status: EnginePopulationCommandStatus.Refused,
    failure: { code, evidence: `The population refused this sending of the publication (${code}). An earlier one settled, and its result stands.` },
  });
  const waiting: EngineHost = { ...host, population: { ...host.population, command: async () => ({ refused: code, earlier: { kind: "pending" } }) } };
  const unread = new EarlierUnreadError(code, new Error("no Worker answers"));
  const unknowing: EngineHost = { ...host, population: { ...host.population, command: () => Promise.reject(unread) } };
  await assert.rejects(publishEngineMessage(request(host, { ...publication, host: unknowing })), (error: unknown) => error === unread);
  const refused = await publishEngineMessage(request(host, { ...publication, host: waiting }));
  assert.equal(refused.status === EnginePopulationCommandStatus.Refused && refused.failure.evidence,
    `The population refused this sending of the publication (${code}). An earlier one waits for its result.`);
});

// Whoever stores a refusal stores it for good, while an earlier sending may be registering or arrive later and be taken.
test("a registration is refused for good by its content or its record alone, and undecided by the settings or the moment of a sending", async () => {
  const host = await waitingOrders();
  const bytes = await scenarioBytes(intake.path);
  const registration = {
    bytes, sourceId: intake.sourceId, expectedSha256: await sha256(bytes), profile: intake.profile,
    expectedProcessId: intake.processId, version: 1, limits,
  };
  const answered = async (answer: Awaited<ReturnType<EngineHost["population"]["registerDeployment"]>>) => {
    const result = await registerEngineDeployment({ ...registration,
      host: { ...host, population: { ...host.population, registerDeployment: async () => answer } } });
    return [result.status, "failure" in result ? result.failure.code : null];
  };
  const conflict = "host.population.configurationConflict";
  for (const code of [conflict, "host.population.messageStartSubscribersBound", "host.population.registryKeysFull", "host.population.unheardOf",
    // The server compiled the program itself, so a Worker that cannot read it is of another release, and the next one may.
    "malformed-program: program: codec.unknownField: $.later"]) {
    assert.deepEqual(await answered({ refused: code }), [EngineDeploymentStatus.Undecided, code]);
  }
  for (const code of ["host.capacity.program", "host.capacity.elementIdentifier", "host.population.deploymentCapacity",
    "host.population.deploymentRequestIdBound", "host.population.deploymentDigestBound",
    "host.population.processKeyBound", "host.population.messageStartNameBound", "host.population.deploymentKeysBound",
    "host.population.deploymentMessageStartsBound"]) {
    assert.deepEqual(await answered({ refused: code }), [EngineDeploymentStatus.Refused, code]);
  }
  const full = await registerEngineDeployment({ ...registration,
    host: { ...host, population: { ...host.population, registerDeployment: async () => ({ refused: "host.population.messageStartSubscribersBound" }),
      messageStarters: async () => { throw new Error("no answer"); } } } });
  assert.match("failure" in full ? full.failure.evidence : "", /^64 other processes begin with a Message named `[^`]+`\. The engine takes at most 64\.$/u, "told without the population's word too");
  const recorded = "deployment.messageStartName";
  assert.deepEqual(await answered({ refused: recorded, earlier: { refused: recorded } }), [EngineDeploymentStatus.Refused, recorded]);
  assert.deepEqual(await answered({ refused: conflict, earlier: { refused: recorded } }), [EngineDeploymentStatus.Refused, recorded], "the request's own answer");
  assert.deepEqual(await answered({ refused: conflict, earlier: { deploymentId: 7, versions: [], deployedAtMs: 1 } }), [EngineDeploymentStatus.Registered, null]);
});

// The stored bytes were read when they were deployed, so a lower byte limit or a slow parse now says nothing about them.
test("a stored version this engine's limits keep it from reading is undecided, and one whose bytes changed fails its integrity", async () => {
  const host = testHost();
  const bytes = await scenarioBytes(intake.path);
  const registration = {
    host, bytes, sourceId: intake.sourceId, expectedSha256: await sha256(bytes), profile: intake.profile,
    expectedProcessId: intake.processId, version: 1, limits,
  };
  const unread = await registerEngineDeployment({ ...registration, limits: { ...limits, maxBytes: 10 } });
  assert.deepEqual([unread.status, "failure" in unread && unread.failure.code], [EngineDeploymentStatus.Undecided, "source.tooLarge"]);
  assert.equal((await registerEngineDeployment({ ...registration, expectedSha256: "0".repeat(64) })).status, EngineDeploymentStatus.IntegrityFailure);
  assert.equal((await registerEngineDeployment(registration)).status, EngineDeploymentStatus.Registered);
});

// The registration is no refusal of the program, so a caller that records refusals must be able to tell the two apart.
test("a registration the population could not take at that moment is typed as not taken and registers when repeated", async () => {
  const host = await waitingOrders();
  const code = "host.population.queueFull";
  const full = { ...host, population: { ...host.population, registerDeployment: () => Promise.reject(new NotTakenError(code)) } };
  const bytes = await scenarioBytes(intake.path);
  const registration = {
    bytes, sourceId: intake.sourceId, expectedSha256: await sha256(bytes), profile: intake.profile,
    expectedProcessId: intake.processId, version: 1, limits,
  };
  assert.deepEqual(await registerEngineDeployment({ ...registration, host: full }), { status: EngineDeploymentStatus.NotTaken, code });
  assert.equal((await registerEngineDeployment({ ...registration, host })).status, EngineDeploymentStatus.Registered);
});

// The population takes the publication once its queue drained, so the caller is told so and nothing is recorded.
test("a publication the population could not take at that moment is typed as not taken and takes effect when repeated", async () => {
  const host = await waitingOrders();
  const code = "host.population.queueFull";
  const full = { ...host, population: { ...host.population, command: () => Promise.reject(new NotTakenError(code)) } };
  assert.deepEqual(await publishEngineMessage(request(host, { host: full, criteria: onOrder("A-1") })), {
    status: EnginePopulationCommandStatus.NotTaken, code,
  });
  const lost = new Error("connection lost");
  await assert.rejects(publishEngineMessage(request(host, { host: { ...full, population: { ...full.population, command: () => Promise.reject(lost) } } })),
    (error: unknown) => error === lost);
  const published = await publishEngineMessage(request(host, { criteria: onOrder("A-1") }));
  assert.equal(published.status === EnginePopulationCommandStatus.Resolved && published.result.resolution.kind,
    EnginePopulationResolutionKind.Committed);
});
