/** An order whose process calls two processes of other files, one of them through the other, over HTTP and the engine, as the persons who work with it meet it. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  decodeFlowNodeMetricsResult, decodePublicTaskDetail, decodeWorkTaskSnapshot, definitionVersionStartPath, executionPublicationPath,
  flowNodeMetricsPath, workTaskClaimPath, workTaskCompletionPath, workTaskPath, workTasksPath,
} from "@bpmn-lean/platform-contracts";
import type { PublicWorkTaskId } from "@bpmn-lean/platform-contracts";

import { type SilenceableServer, withSilenceableServer } from "./support/silenceable-server.ts";

const flow = (...ids: readonly string[]) => ids.slice(1).map((to, index) => `<bpmn:sequenceFlow id="To${to}" sourceRef="${ids[index]!}" targetRef="${to}"/>`).join("");
const file = (processId: string, steps: string, order: readonly string[]) => `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL"
  xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:calls-of-other-files"><bpmn:process id="${processId}" name="${processId}" isExecutable="true">
  <bpmn:startEvent id="Start"/>${steps}<bpmn:endEvent id="End"/>${flow("Start", ...order, "End")}</bpmn:process></bpmn:definitions>`;
const call = (called: string) => `<bpmn:callActivity id="Call" name="Ask ${called}" calledElement="${called}"><bpmn:extensionElements>
  <camunda:in businessKey="${called}-KEY"/><camunda:in source="granted" target="granted"/><camunda:out source="granted" target="granted"/></bpmn:extensionElements></bpmn:callActivity>`;
/** Every file has a task of the same id, and only the innermost one asks for something. */
const review = (name: string, form: string) => `<bpmn:userTask id="Review" name="${name}" camunda:candidateGroups="reviewers">${form}</bpmn:userTask>`;
const asksGranted = '<bpmn:extensionElements><camunda:formData><camunda:formField id="granted" type="boolean"/></camunda:formData></bpmn:extensionElements>';
const credit = (name: string) => file("Credit", review(name, asksGranted), ["Review"]);

async function tasksOf({ send }: SilenceableServer) {
  return decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks;
}

async function complete({ send }: SilenceableServer, id: PublicWorkTaskId, action: string, submittedValues: readonly object[]): Promise<unknown> {
  const claimed = await send("PUT", workTaskClaimPath(id), JSON.stringify({ actionId: `claim-${action}`, expectedGeneration: 0 }));
  assert.equal(claimed.status, 201, JSON.stringify(claimed.body));
  const { status, body } = await send("PUT", workTaskCompletionPath(action), JSON.stringify({ taskId: id, expectedClaimGeneration: 1, submittedValues }));
  assert.equal(status, 200, JSON.stringify(body));
  return (body as Readonly<{ state: string }>).state;
}

test("a form in the innermost of three files is shown, completed and gives its value back to the outermost process", async () => {
  await withSilenceableServer(async (server) => {
    const { send, deploy, failures } = server;
    await deploy("credit.bpmn", "cibseven-2.2.0", credit("Check the credit"));
    await deploy("payment.bpmn", "cibseven-2.2.0", file("Payment", call("Credit"), ["Call"]));
    const order = await deploy("order.bpmn", "cibseven-2.2.0", file("Order", `${call("Payment")}${review("Send the goods", "")}`, ["Call", "Review"]));
    const started = await send("PUT", definitionVersionStartPath("Order", 1, "one"), JSON.stringify({ initialVariables: [{ name: "granted", value: { kind: "boolean", value: false } }] }));
    assert.equal(started.status, 201, JSON.stringify(started.body));
    const { processInstanceId } = (started.body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance;

    const [asked, ...others] = await tasksOf(server);
    assert.deepEqual([asked?.task.name, asked?.task.calledProcess?.processId, asked?.hostingInstance.definition.processId, others], ["Check the credit", "Credit", "Order", []]);
    // A newer version of the innermost file changes nothing for the order that runs.
    await deploy("credit.bpmn", "cibseven-2.2.0", credit("Check the credit twice"));
    const detail = await send("GET", workTaskPath(asked!.task.id));
    assert.equal(detail.status, 200, JSON.stringify(detail.body));
    const { form, workTask } = decodePublicTaskDetail(detail.body);
    assert.deepEqual([workTask.task.name, form?.fields[0]], ["Check the credit", { key: "granted", type: "boolean", currentValue: { kind: "boolean", value: false }, compatibility: "compatible" }]);
    assert.equal(await complete(server, asked!.task.id, "grant", [{ key: "granted", value: { kind: "boolean", value: true } }]), "committed");

    const [goods] = await tasksOf(server);
    assert.deepEqual([goods?.task.name, goods?.task.calledProcess, goods?.task.id.processInstanceId], ["Send the goods", undefined, processInstanceId]);
    assert.equal(await complete(server, goods!.task.id, "send", []), "committed");
    assert.deepEqual(await tasksOf(server), []);

    const metrics = decodeFlowNodeMetricsResult((await send("GET", flowNodeMetricsPath("Order", 1))).body, order);
    assert.ok(metrics.kind === "available");
    assert.deepEqual(metrics.snapshot.flowNodes.map(({ elementId, completed }) => [elementId, completed]), [["Call", 1], ["End", 1], ["Review", 1], ["Start", 1]],
      "the statistics of a version count its own elements, not those of the same id in the files it calls");
    const history = await send("GET", executionPublicationPath({ processInstanceId, afterRevision: 0 }));
    assert.equal(history.status, 200, JSON.stringify(history.body));
    assert.deepEqual(failures.reports, []);
  });
});
