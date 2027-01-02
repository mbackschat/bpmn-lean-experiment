/** The business keys of three processes that call one another, over HTTP and the engine: what the list of tasks shows and what the operations group finds. */
import assert from "node:assert/strict";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import { decodeProcessInstanceSearchPage, decodeWorkTaskSnapshot, messageStartPublicationPath, workTasksPath } from "@bpmn-lean/platform-contracts";

import { withSilenceableServer } from "./support/silenceable-server.ts";

const flow = (from: string, to: string) => `<bpmn:sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;
const task = (id: string) => `<bpmn:userTask id="${id}" camunda:candidateGroups="reviewers"/>`;
const call = (id: string, called: string, businessKey: string) =>
  `<bpmn:callActivity id="${id}" calledElement="${called}"><bpmn:extensionElements><camunda:in businessKey="${businessKey}"/></bpmn:extensionElements></bpmn:callActivity>`;
/** A process that waits in a task of its own while the process it calls runs. */
const caller = (id: string, start: string, beside: string, calling: string) => `<bpmn:process id="${id}" isExecutable="true">${start}<bpmn:parallelGateway id="${id}Fork"/>
  ${task(beside)}${calling}<bpmn:parallelGateway id="${id}Join"/><bpmn:endEvent id="${id}End"/>
  ${flow(`${id}Start`, `${id}Fork`)}${flow(`${id}Fork`, beside)}${flow(`${id}Fork`, `${id}Call`)}${flow(beside, `${id}Join`)}${flow(`${id}Call`, `${id}Join`)}${flow(`${id}Join`, `${id}End`)}</bpmn:process>`;
const model = `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:nested-keys">
  <bpmn:message id="Ordered" name="Ordered"/><bpmn:interface id="Shop" name="Shop"><bpmn:operation id="Submit" name="Submit"><bpmn:inMessageRef>Ordered</bpmn:inMessageRef></bpmn:operation></bpmn:interface>
  ${caller("Order", '<bpmn:startEvent id="OrderStart"><bpmn:messageEventDefinition id="OnOrder" messageRef="Ordered"><bpmn:operationRef>Submit</bpmn:operationRef></bpmn:messageEventDefinition></bpmn:startEvent>', "Pack", call("OrderCall", "Payment", "PAY-22"))}
  ${caller("Payment", '<bpmn:startEvent id="PaymentStart"/>', "Book", call("PaymentCall", "Credit", "CREDIT-333"))}
  <bpmn:process id="Credit" isExecutable="true"><bpmn:startEvent id="CreditStart"/>${task("Check")}<bpmn:endEvent id="CreditEnd"/>${flow("CreditStart", "Check")}${flow("Check", "CreditEnd")}</bpmn:process></bpmn:definitions>`;

test("of three nested processes with three keys a task shows its own and the outermost one, and each key finds the started instance", async () => {
  await withSilenceableServer(async ({ dataDirectory, deploy, send, failures, close, restart }) => {
    const { startCapabilities } = await deploy("order.bpmn", "cibseven-2.2.0", model);
    const publish = async (publicationId: string, businessKey: string) => await send("PUT", messageStartPublicationPath(publicationId),
      JSON.stringify({ definition: { processId: "Order", version: 1 }, messageStart: startCapabilities.messageStarts[0], businessKey }), "application/json");
    const started = await publish("order", "ORDER-1");
    assert.equal(started.status, 201, JSON.stringify(started.body));
    assert.equal(JSON.stringify(started.body).includes("ORDER-1"), false, "the publication, which everybody may read, does not tell the key");
    assert.deepEqual([(await publish("order", "ORDER-1")).status, (await publish("order", "ORDER-2")).status], [200, 409]);

    const keysOfTasks = async () => Object.fromEntries(decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks
      .map(({ task: { id }, businessKeys }) => [id.elementId, businessKeys]));
    const order = { processId: "Order", businessKey: "ORDER-1" };
    assert.deepEqual(await keysOfTasks(), { Pack: { thisProcess: order }, Book: { originalProcess: order }, Check: { originalProcess: order } });

    // Without recovery Workers the server asks for the keys of called instances by itself; nobody opens the instance or a metric here.
    const { processInstanceId } = (started.body as { instance: { processInstanceId: string } }).instance;
    // The key the order was started with is gone as well, as where the platform stopped before it had recorded the instance.
    await close();
    const stored = new DatabaseSync(join(dataDirectory, "process-instances.sqlite"));
    try { assert.equal(stored.prepare("DELETE FROM business_keys").run().changes, 1); } finally { stored.close(); }
    await restart(undefined, 20);
    for (let look = 0; look < 200 && (await keysOfTasks()).Check?.thisProcess === undefined; look += 1) await delay(20);
    assert.deepEqual(await keysOfTasks(), {
      Pack: { thisProcess: order },
      Book: { thisProcess: { processId: "Payment", businessKey: "PAY-22" }, originalProcess: order },
      Check: { thisProcess: { processId: "Credit", businessKey: "CREDIT-333" }, originalProcess: order },
    });
    for (const [businessKey, found] of [["ORDER-1", 1], ["PAY-22", 1], ["CREDIT-333", 1], ["credit-333", 0]] as const) {
      const { instances } = decodeProcessInstanceSearchPage((await send("GET", `/api/v1/process-instances?businessKey=${businessKey}`)).body);
      assert.deepEqual(instances.map((instance) => instance.processInstanceId), found === 1 ? [processInstanceId] : [], businessKey);
    }
    const found = async (find: string) => decodeWorkTaskSnapshot((await send("GET", workTasksPath(find))).body).tasks.map(({ task: { id } }) => id.elementId).toSorted();
    assert.deepEqual([await found("credit-33"), await found("order-1 pay-22"), await found("order-1"), await found("order-1 absent")], [["Check"], ["Book", "Check"], ["Book", "Check", "Pack"], []]);
    assert.deepEqual(failures.reports, []);
  });
});
