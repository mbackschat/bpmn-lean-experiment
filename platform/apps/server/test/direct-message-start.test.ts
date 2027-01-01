/** A process as it is modelled for CIB Seven, whose Message start names no Operation: from the unchanged file to the started instance, over HTTP and the engine. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeDefinitionNoticesResponse, decodeProcessInstanceSearchPage, decodeWorkTaskSnapshot, definitionNoticesPath, messageStartPublicationPath, processInstancesPath, workTasksPath } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, PublicMessageStartCapability } from "@bpmn-lean/platform-contracts";

import { deploying, withSilenceableServer } from "./support/silenceable-server.ts";
import type { SilenceableServer } from "./support/silenceable-server.ts";

type Message = Readonly<{ id: string; name?: string; operation?: string }>;
const profile = "cibseven-2.2.0";

/** A process with a start for each of `starts`, behind which one task of its own waits. */
function modelled(processId: string, messages: readonly Message[], starts: readonly (string | null)[]): string {
  const operations = messages.flatMap(({ id, operation }) => operation === undefined ? []
    : [`<bpmn:operation id="${operation}" name="${operation}"><bpmn:inMessageRef>${id}</bpmn:inMessageRef></bpmn:operation>`]);
  const begun = starts.map((messageId, index) => {
    const operation = messages.find(({ id }) => id === messageId)?.operation;
    return `<bpmn:startEvent id="Start_${index}" name="Start ${index}">
      <bpmn:messageEventDefinition id="Definition_${index}"${messageId === null ? "" : ` messageRef="${messageId}"`}>${operation === undefined ? "" : `<bpmn:operationRef>${operation}</bpmn:operationRef>`}</bpmn:messageEventDefinition>
    </bpmn:startEvent><bpmn:sequenceFlow id="Flow_${index}" sourceRef="Start_${index}" targetRef="Task_${index}"/>
    <bpmn:userTask id="Task_${index}" camunda:candidateGroups="reviewers"/><bpmn:sequenceFlow id="Last_${index}" sourceRef="Task_${index}" targetRef="End"/>`;
  });
  return `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions_1" targetNamespace="http://bpmn.io/schema/bpmn" exporter="Camunda Modeler" exporterVersion="5.22.0">
  ${messages.map(({ id, name }) => `<bpmn:message id="${id}"${name === undefined ? "" : ` name="${name}"`}/>`).join("")}
  ${operations.length === 0 ? "" : `<bpmn:interface id="Shop" name="Shop">${operations.join("")}</bpmn:interface>`}
  <bpmn:process id="${processId}" isExecutable="true" camunda:historyTimeToLive="180">${begun.join("")}<bpmn:endEvent id="End"/></bpmn:process></bpmn:definitions>`;
}

const direct = (startEventId: string, messageId: string): PublicMessageStartCapability => ({ startEventId, channel: { kind: "directMessage", messageId } });
const ordered = { id: "Message_0k2x9ab", name: "Order received" };

const publishing = ({ send }: SilenceableServer, { processId, version }: DeployedDefinitionVersion) =>
  async (publicationId: string, messageStart: PublicMessageStartCapability | undefined, businessKey?: string) =>
    await send("PUT", messageStartPublicationPath(publicationId), JSON.stringify({ definition: { processId, version }, messageStart, ...(businessKey === undefined ? {} : { businessKey }) }));

const openTasks = async ({ send }: SilenceableServer) =>
  decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks.map(({ task: { id }, businessKeys }) => [id.elementId, businessKeys?.thisProcess?.businessKey ?? null]).toSorted();

test("a CIB model that begins with a Message deploys unchanged, and its Message starts an instance once, also after a restart", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const definition = await server.deploy("order.bpmn", profile, modelled("Order", [ordered], [ordered.id]));
    assert.deepEqual(definition.startCapabilities, { messageStarts: [direct("Start_0", ordered.id)], timerStarts: [] });

    const publish = publishing(server, definition);
    const [start] = definition.startCapabilities.messageStarts;
    const first = await publish("order-4711", start, "ORDER-4711");
    assert.equal(first.status, 201, JSON.stringify(first.body));
    const { status, messageStart } = first.body as Readonly<{ status: string; messageStart: unknown }>;
    assert.deepEqual([status, messageStart], ["accepted", direct("Start_0", ordered.id)]);
    assert.deepEqual(await openTasks(server), [["Task_0", "ORDER-4711"]]);
    const { instances, startedBy } = decodeProcessInstanceSearchPage((await server.send("GET", processInstancesPath({}))).body);
    assert.deepEqual(startedBy, [{ processInstanceId: instances[0]?.processInstanceId, person: "demo-user" }], "whoever sent the Message is the one who the server takes the request from");

    await server.restart();
    const again = await publish("order-4711", start, "ORDER-4711");
    assert.deepEqual([again.status, again.body], [200, first.body], "the same publication starts nothing more");
    assert.deepEqual(await server.send("GET", messageStartPublicationPath("order-4711")), { status: 200, body: first.body });
    assert.equal((await publish("order-4711", start, "ORDER-4712")).status, 409);
    assert.deepEqual(await openTasks(server), [["Task_0", "ORDER-4711"]]);
    assert.deepEqual(server.failures.reports, []);
  });
});

test("each of two Message starts begins its own branch, and no start takes another one's Message", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const messages = [{ id: "Message_A", name: "By shop" }, { id: "Message_B", name: "By phone" }];
    const definition = await server.deploy("two.bpmn", profile, modelled("Two", messages, ["Message_A", "Message_B"]));
    const { messageNames } = decodeDefinitionNoticesResponse((await server.send("GET", definitionNoticesPath("Two", 1))).body);
    assert.deepEqual(messageNames, messages.map(({ id, name }) => ({ messageId: id, name })));
    const publish = publishing(server, definition);
    assert.equal((await publish("crossed", direct("Start_1", "Message_A"))).status, 422);
    const phoned = await publish("phoned", direct("Start_1", "Message_B"));
    assert.equal(phoned.status, 201, JSON.stringify(phoned.body));
    assert.deepEqual(await openTasks(server), [["Task_1", null]]);
  });
});

test("where BPMN's own profile lets two starts share one Message, the Start Event named in the request decides", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const definition = await server.deploy("shared.bpmn", "bpmn-2.0.2", modelled("Shared", [ordered], [ordered.id, ordered.id]));
    assert.deepEqual(definition.startCapabilities.messageStarts, [direct("Start_0", ordered.id), direct("Start_1", ordered.id)]);
    const second = await publishing(server, definition)("second", direct("Start_1", ordered.id));
    assert.equal(second.status, 201, JSON.stringify(second.body));
    assert.deepEqual(await openTasks(server), [["Task_1", null]]);
  });
});

test("a version with an Operation and one without each start by their own channel", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const withOperation = await server.deploy("with.bpmn", profile, modelled("Changed", [{ ...ordered, operation: "Submit" }], [ordered.id]));
    const without = await server.deploy("without.bpmn", profile, modelled("Changed", [ordered], [ordered.id]));
    const operation = { startEventId: "Start_0", channel: { kind: "operationMessage", interfaceId: "Shop", interfaceOperationId: "Submit", messageId: ordered.id } } as const;
    assert.deepEqual([withOperation, without].map(({ version, startCapabilities }) => [version, startCapabilities.messageStarts]),
      [[1, [operation]], [2, [direct("Start_0", ordered.id)]]]);
    assert.deepEqual([
      (await publishing(server, withOperation)("one-direct", direct("Start_0", ordered.id))).status, (await publishing(server, without)("two-operation", operation)).status,
      (await publishing(server, withOperation)("one", operation)).status, (await publishing(server, without)("two", direct("Start_0", ordered.id))).status,
    ], [422, 422, 201, 201]);
  });
});

test("a refused Message start tells its author what to change", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const findings = async (source: string) => {
      const { status, body } = await server.send(...deploying("refused.bpmn", profile, source));
      assert.equal(status, 422);
      return (body as Readonly<{ diagnostics: readonly unknown[] }>).diagnostics;
    };
    const refusing = (why: string): string => `Kernel admission refused the definition: ${why}.`;
    assert.deepEqual(await findings(modelled("NoMessage", [], [null])), [{ code: "message.unspecified", element: "Start_0",
      evidence: refusing("message.unspecified; the element names no Message, so choose one for it in the modeler, or create one and give it a name") }]);
    assert.deepEqual(await findings(modelled("NoName", [{ id: "Message_A" }], ["Message_A"])), [{ code: "message.unnamed", element: "Start_0",
      evidence: refusing("message.unnamed; the Message of the element has no name, by which it is addressed, so give it one in the modeler") }]);
    const same = [{ id: "Message_A", name: "Same" }, { id: "Message_B", name: "Same" }];
    assert.deepEqual(await findings(modelled("SameName", same, ["Message_A", "Message_B"])), [{ code: "message.duplicateName", element: null,
      evidence: refusing("message.duplicateName; the Start Events `Start_0` and `Start_1` have Messages of the same name `Same`, so nobody could tell which one a Message means; give each Message its own name, or keep only one of the Events") }]);
    const boundary = (index: number): string => `<bpmn:boundaryEvent id="Late_${index}" attachedToRef="Task_0"><bpmn:messageEventDefinition id="By_${index}" messageRef="${same[index]!.id}"/></bpmn:boundaryEvent>
      <bpmn:sequenceFlow id="Out_${index}" sourceRef="Late_${index}" targetRef="End"/>`;
    assert.deepEqual(await findings(modelled("SameBoundary", same, ["Message_A"]).replace("</bpmn:process>", `${boundary(0)}${boundary(1)}</bpmn:process>`)), [{ code: "message.duplicateName", element: null,
      evidence: refusing("message.duplicateName; two Events that wait in one place have Messages of the same name: two Start Events of one process, two Event Sub-Processes side by side, an Event Sub-Process and a boundary Event of the Sub-Process around it, " +
        "two boundary Events of one step, a Receive Task and its own boundary Event, or two Events behind one Event-Based Gateway; " +
        "so nobody could tell which one a Message means; give each Message its own name, or keep only one of the Events") }]);
    assert.deepEqual(await findings(modelled("Computed", [{ id: "Message_A", name: "Order ${number}" }], ["Message_A"])), [{ code: "start.messageNameExpression", element: "Start_0",
      evidence: refusing("start.messageNameExpression; the Message begins the process, when there is no variable yet to compute its name from, so give it a fixed name without an expression") }]);
  });
});

test("where BPMN's own profile lets a Message have no name, an empty or blank one counts as none, and the Message still starts the process", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    for (const [processId, name] of [["Empty", ""], ["Blank", "  "]] as const) {
      const definition = await server.deploy("nameless.bpmn", "bpmn-2.0.2", modelled(processId, [{ id: "Message_A", name }], ["Message_A"]));
      assert.deepEqual(decodeDefinitionNoticesResponse((await server.send("GET", definitionNoticesPath(processId, 1))).body).messageNames ?? [], [], processId);
      assert.equal((await publishing(server, definition)(processId, direct("Start_0", "Message_A"))).status, 201);
    }
    assert.deepEqual(server.failures.reports, []);
  });
});

test("a Message start that stores what its Message brings deploys with a notice, and is refused with its reason, since no publication has content yet", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const storing = (processId: string, messages: readonly Message[]) => modelled(processId, messages, messages.map(({ id }) => id))
      .replace(`<bpmn:messageEventDefinition id="Definition_0"`, `<bpmn:dataOutput id="Content" name="content"/>
        <bpmn:dataOutputAssociation id="Kept"><bpmn:sourceRef>Content</bpmn:sourceRef><bpmn:targetRef>Order</bpmn:targetRef></bpmn:dataOutputAssociation>
        <bpmn:outputSet id="Out"><bpmn:dataOutputRefs>Content</bpmn:dataOutputRefs></bpmn:outputSet><bpmn:messageEventDefinition id="Definition_0"`)
      .replace(`historyTimeToLive="180">`, `historyTimeToLive="180"><bpmn:property id="Order" name="Order"/>`);
    const noticesOf = async (body: unknown): Promise<readonly unknown[]> => {
      const { definition: { processId, version }, notices } = body as Readonly<{ definition: DeployedDefinitionVersion; notices: readonly unknown[] }>;
      assert.deepEqual(decodeDefinitionNoticesResponse((await server.send("GET", definitionNoticesPath(processId, version))).body).notices, notices, "told later as at the deployment");
      return notices;
    };
    const told = "it stores what its Message brings, and a Message sent through the platform cannot bring anything yet. So its Message is refused and starts nothing.";
    const { body: alone } = await server.send(...deploying("storing.bpmn", profile, storing("Storing", [ordered])));
    assert.deepEqual(await noticesOf(alone), [{ code: "platform.messageStartNeedsContent", element: "Start_0",
      detail: `${told} The process has no other Start Event. For the Message to start it now, take the data output out of this Start Event and deploy the file again.` }]);
    const { body: beside } = await server.send(...deploying("beside.bpmn", profile, storing("Beside", [{ id: "Message_B", name: "Order changed" }, { id: "Message_C", name: "Order dropped" }])));
    assert.deepEqual(await noticesOf(beside), [{ code: "platform.messageStartNeedsContent", element: "Start_0",
      detail: `${told} The other Start Events of the process work. For this Message to start it now, take the data output out of this Start Event and deploy the file again.` }]);
    const other = (beside as Readonly<{ definition: DeployedDefinitionVersion }>).definition;
    assert.equal((await publishing(server, other)("other-start", direct("Start_1", "Message_C"))).status, 201);
    const { definition } = alone as Readonly<{ definition: DeployedDefinitionVersion }>;
    const { status, body } = await publishing(server, definition)("without-content", direct("Start_0", ordered.id));
    assert.deepEqual([status, (body as Readonly<{ refusal: unknown }>).refusal], [422, { outcome: "rejected", code: "message-payload-required" }]);
    assert.deepEqual(await openTasks(server), [["Task_1", null]]);
  });
});
