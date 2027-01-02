/** Retry and Cancel of a step that failed inside a called process, over HTTP, the stored actions and the engine. */
import assert from "node:assert/strict";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { calledDefinitionPath, decodeCalledDefinitionResponse, decodePublicIncident, decodePublicIncidentSnapshot, definitionVersionStartPath, incidentActionPath, incidentDetailPath, incidentsPath } from "@bpmn-lean/platform-contracts";
import type { PublicIncident } from "@bpmn-lean/platform-contracts";

import { localWorkflowIdQuery } from "../../../modules/definitions/test/support/open-start-guide.ts";
import { withSilenceableServer } from "./support/silenceable-server.ts";
import type { SilenceableServer } from "./support/silenceable-server.ts";

const file = (body: string) => `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:called">${body}</bpmn:definitions>`;
const flow = (from: string, to: string) => `<bpmn:sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;
const mail = (id: string, name: string) => `<bpmn:serviceTask id="${id}" name="${name}" camunda:type="external" camunda:topic="mail"/>`;
const payment = `<bpmn:process id="Payment" isExecutable="true"><bpmn:startEvent id="Begin"/>${mail("Send", "Send the bill")}<bpmn:endEvent id="End"/>${flow("Begin", "Send")}${flow("Send", "End")}</bpmn:process>`;
/** A step fails in the order itself too, so an action has to reach the right one of two incidents. */
const order = `<bpmn:process id="Order" isExecutable="true"><bpmn:startEvent id="Start"/><bpmn:parallelGateway id="Fork"/><bpmn:callActivity id="Pay" calledElement="Payment"/>
  ${mail("Send_Order", "Send the order")}<bpmn:userTask id="Later"/><bpmn:endEvent id="Paid"/><bpmn:endEvent id="Sent"/>
  ${flow("Start", "Fork")}${flow("Fork", "Pay")}${flow("Fork", "Send_Order")}${flow("Pay", "Later")}${flow("Later", "Paid")}${flow("Send_Order", "Sent")}</bpmn:process>`;

type Wait = Readonly<{ id: Readonly<Record<string, string | number>>; detail: Readonly<{ kind: string }> }>;

const cases = {
  "of the same file": { files: [["order.bpmn", file(order + payment)]], named: false },
  "of another file": { files: [["payment.bpmn", file(payment)], ["order.bpmn", file(order)]], named: true },
} as const;

for (const [where, { files, named }] of Object.entries(cases)) {
  const withFailedSteps = async (use: (server: SilenceableServer, steps: Readonly<{
    hosting: string; called: () => Promise<PublicIncident>; fail: () => Promise<void>; waits: () => Promise<readonly Wait[]>;
  }>) => Promise<void>) => {
    await withSilenceableServer(async (server) => {
      const { dataDirectory, deploy, engine, send, failures } = server;
      let checksum = "";
      for (const [fileName, source] of files) {
        const { processId, source: { sha256 } } = await deploy(fileName, "cibseven-2.2.0", source);
        if (processId === "Payment") checksum = sha256;
      }
      const started = await send("PUT", definitionVersionStartPath("Order", 1, "start"), JSON.stringify({ initialVariables: [] }));
      assert.equal(started.status, 201, JSON.stringify(started.body));
      const hosting = (started.body as { instance: { processInstanceId: string } }).instance.processInstanceId;
      const database = new DatabaseSync(join(dataDirectory, "definitions.sqlite"), { readOnly: true });
      const workflowId = String(database.prepare(localWorkflowIdQuery(hosting)).get()?.["workflow_id"]);
      database.close();
      const waits = async () => {
        const { body } = await send("GET", `/api/v1/process-instances/${hosting}/execution?afterRevision=0`);
        return (body as { current: { state: { openWaits: readonly Wait[] } } }).current.state.openWaits;
      };
      let attempts = 0;
      const fail = async () => {
        for (let attempt = 0; attempt < 3; attempt += 1) {
          for (const { id, detail } of await waits()) {
            if (detail.kind !== "effect") continue;
            attempts += 1;
            const { outcome } = await engine.arrive(workflowId, { kind: "effectResult", commandId: `attempt-${attempts}`, occurrence: id, outcome: { kind: "technicalFailure" } } as never);
            assert.equal(outcome, "committed");
          }
        }
      };
      const called = async () => {
        const { incidents, unsupportedIncidents } = decodePublicIncidentSnapshot((await send("GET", incidentsPath())).body);
        assert.equal(unsupportedIncidents, undefined);
        const found = incidents.find(({ incident }) => incident.id.effectId.elementId === "Send");
        const byProcess = decodePublicIncidentSnapshot((await send("GET", incidentsPath("payment"))).body);
        assert.deepEqual(byProcess.incidents.map(({ incident }) => incident.id.effectId.elementId), named ? ["Send"] : [], "the process that the row names finds it");
        assert.ok(found !== undefined, "the step in the called process is listed as an incident");
        assert.notEqual(found.incident.id.effectId.processInstanceId, hosting);
        assert.equal(found.hostingInstance.processInstanceId, hosting);
        assert.deepEqual(found.incident.calledProcess, named ? { processId: "Payment", version: 1, sourceSha256: checksum } : undefined);
        return found;
      };
      await fail();
      const { incident: { calledProcess } } = await called();
      if (calledProcess !== undefined) {
        const { definition } = decodeCalledDefinitionResponse((await send("GET", calledDefinitionPath("Order", 1, calledProcess))).body);
        assert.deepEqual([definition?.processId, definition?.version, definition?.source.sha256], ["Payment", 1, checksum]);
      }
      await use(server, { hosting, called, fail, waits });
      assert.deepEqual(failures.reports, []);
    });
  };
  const act = async ({ send }: SilenceableServer, actionId: string, interaction: object) =>
    await send("PUT", incidentActionPath(actionId), JSON.stringify(interaction));
  const audited = async ({ send }: SilenceableServer) =>
    ((await send("GET", "/api/v1/incident-audit")).body as { events: { actionId: string; hostingProcessInstanceId: string; incidentId: unknown; outcome: string }[] }).events;

  test(`Retry repeats the failed step in a called process ${where} alone, once for one action, and again after the next failure`, async () => {
    await withFailedSteps(async (server, { hosting, called, fail, waits }) => {
      const first = await called();
      const { incident: { id }, availableInteractions: [retry] } = first;
      const detail = await server.send("GET", incidentDetailPath(id));
      assert.deepEqual([detail.status, decodePublicIncident(detail.body).incident], [200, first.incident]);
      const done = await act(server, "repeat-1", retry);
      assert.equal(done.status, 200, JSON.stringify(done.body));
      assert.deepEqual((await waits()).map(({ id: { elementId }, detail: { kind } }) => [elementId, kind]).toSorted(), [["Send", "effect"], ["Send_Order", "incident"]]);
      await server.restart();
      assert.deepEqual(await act(server, "repeat-1", retry), done, "the same action is recognized and not carried out again");
      assert.equal((await act(server, "repeat-late", retry)).status, 409);
      await fail();
      const second = await called();
      assert.equal(second.incident.id.generation, 2);
      assert.equal((await act(server, "repeat-2", second.availableInteractions[0])).status, 200);
      const events = await audited(server);
      assert.deepEqual(events.map(({ actionId, outcome }) => [actionId, outcome]).toSorted(), [["repeat-1", "committed"], ["repeat-1", "reserved"], ["repeat-2", "committed"], ["repeat-2", "reserved"]]);
      assert.deepEqual(new Set(events.map(({ hostingProcessInstanceId }) => hostingProcessInstanceId)), new Set([hosting]));
      assert.ok(events.some(({ incidentId }) => JSON.stringify(incidentId) === JSON.stringify(id)));
    });
  });

  test(`Cancel at the failed step in a called process ${where} ends the whole hosting instance, and nothing else can be named`, async () => {
    await withFailedSteps(async (server, { hosting, called, waits }) => {
      const { incident: { id }, availableInteractions: [, cancel] } = await called();
      assert.ok(cancel !== undefined);
      assert.equal(cancel.processInstanceId, hosting);
      const before = await waits();
      for (const [index, other] of [
        { ...cancel, processInstanceId: id.effectId.processInstanceId },
        { ...cancel, incidentId: { ...id, generation: 2 } },
        { ...cancel, incidentId: { ...id, effectId: { ...id.effectId, processInstanceId: hosting } } },
      ].entries()) assert.equal((await act(server, `wrong-${index}`, other)).status, 409);
      assert.deepEqual([await waits(), await audited(server)], [before, []], "a refused address leaves nothing behind");
      const done = await act(server, "cancel-1", cancel);
      assert.equal(done.status, 200, JSON.stringify(done.body));
      assert.deepEqual(decodePublicIncidentSnapshot((await server.send("GET", incidentsPath())).body).incidents, []);
      assert.deepEqual((await audited(server)).map(({ outcome }) => outcome).toSorted(), ["committed", "reserved"]);
    });
  });
}
