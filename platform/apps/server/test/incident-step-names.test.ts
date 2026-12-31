/** The names of steps in the list of incidents, over HTTP and the engine, where the step that failed is in a called process. */
import assert from "node:assert/strict";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { decodePublicIncidentSnapshot, definitionVersionStartPath, incidentsPath } from "@bpmn-lean/platform-contracts";

import { localWorkflowIdQuery } from "../../../modules/definitions/test/support/open-start-guide.ts";
import { withSilenceableServer } from "./support/silenceable-server.ts";

const file = (body: string) => `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:names">${body}</bpmn:definitions>`;
const flow = (from: string, to: string) => `<bpmn:sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;
const order = `<bpmn:process id="Order" isExecutable="true"><bpmn:startEvent id="Start"/>
  <bpmn:callActivity id="Pay" name="Collect money" calledElement="Payment"><bpmn:extensionElements><camunda:in businessKey="PAY-22"/></bpmn:extensionElements></bpmn:callActivity><bpmn:endEvent id="Done"/>${flow("Start", "Pay")}${flow("Pay", "Done")}</bpmn:process>`;
const when = (id: string, to: string, condition: string) => `<bpmn:sequenceFlow id="${id}" sourceRef="Decide" targetRef="${to}"><bpmn:conditionExpression xsi:type="bpmn:tFormalExpression">\${${condition}}</bpmn:conditionExpression></bpmn:sequenceFlow>`;
/** `Decide` fails for good, because nothing gives it the variable of its condition. */
const payment = (name: string) => `<bpmn:process id="Payment" isExecutable="true"><bpmn:startEvent id="Begin"/>
  <bpmn:exclusiveGateway id="Decide" name="${name}" camunda:asyncBefore="true"/><bpmn:endEvent id="End"/>
  <bpmn:endEvent id="Unpaid"/>${flow("Begin", "Decide")}${when("Paid", "End", "amount > 1")}${when("Not", "Unpaid", "amount &lt; 2")}</bpmn:process>`;
const name = "Is the amount paid?";

const cases = {
  "of the same file": [["order.bpmn", file(order + payment(name))], ["order.bpmn", file(order + payment("A newer name"))]],
  "of another file": [["payment.bpmn", file(payment(name))], ["order.bpmn", file(order)], ["payment.bpmn", file(payment("A newer name"))]],
} as const;

for (const [where, files] of Object.entries(cases)) test(`an incident in a called process ${where} is found by the step's name in the version that runs, and by a business key`, async () => {
  await withSilenceableServer(async ({ dataDirectory, deploy, engine, send, failures }) => {
    for (const [fileName, source] of files) await deploy(fileName, "cibseven-2.2.0", source);
    const started = await send("PUT", definitionVersionStartPath("Order", 1, "start"), JSON.stringify({ initialVariables: [], businessKey: "ORDER-1" }));
    assert.equal(started.status, 201, JSON.stringify(started.body));
    const list = async (find?: string) => decodePublicIncidentSnapshot((await send("GET", incidentsPath(find))).body);
    const { processInstanceId } = (started.body as { instance: { processInstanceId: string } }).instance;
    const database = new DatabaseSync(join(dataDirectory, "definitions.sqlite"), { readOnly: true });
    const workflowId = String(database.prepare(localWorkflowIdQuery(processInstanceId)).get()?.["workflow_id"]);
    database.close();
    for (let attempt = 0; attempt < 3; attempt += 1) {
      const { body } = await send("GET", `/api/v1/process-instances/${processInstanceId}/execution?afterRevision=0`);
      const [wait] = (body as { current: { state: { openWaits: { id: Readonly<Record<string, string | number>>; detail: { dueMs: number } }[] } } }).current.state.openWaits;
      const { outcome } = await engine.arrive(workflowId, { kind: "timerFire", occurrence: wait!.id, logicalTimeMs: wait!.detail.dueMs });
      assert.equal(outcome, "committed");
    }
    const named = async (find?: string) => (await list(find)).unsupportedIncidents?.map(({ entry, stepName, businessKeys }) => [entry.elementId, stepName, businessKeys]);
    assert.deepEqual(await named(), [["Decide", name, undefined]]);
    assert.deepEqual(await named("PAID amount"), [["Decide", name, undefined]]);
    assert.deepEqual(await named("order-1"), [["Decide", name, { originalProcess: { processId: "Order", businessKey: "ORDER-1" } }]]);
    assert.deepEqual([await named("newer"), await named("collect money")], [undefined, undefined], "neither the newer version's name nor that of the step that called");
    assert.deepEqual(failures.reports, []);
  });
});
