/** A task whose model names a person, over HTTP and the engine: who sees it, who completes it, and what becomes of it once it is freed. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  claimedTasksPath, decodeDefinitionDeployResult, decodePublicTaskDetail, decodeWorkAuditPage, decodeWorkTaskSnapshot, definitionVersionStartPath, freedClaimPath,
  workAuditPath, workTaskClaimPath, workTaskCompletionPath, workTaskPath, workTasksPath,
} from "@bpmn-lean/platform-contracts";

import { deploying, withSilenceableServer, type SilenceableServer } from "./support/silenceable-server.ts";

const model = (attributes: string, inside = "") => `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:for-one-person">
  <bpmn:process id="P" isExecutable="true"><bpmn:startEvent id="Start"/><bpmn:userTask id="Review" ${attributes}>${inside}</bpmn:userTask><bpmn:endEvent id="End"/>
    <bpmn:sequenceFlow id="In" sourceRef="Start" targetRef="Review"/><bpmn:sequenceFlow id="Out" sourceRef="Review" targetRef="End"/></bpmn:process></bpmn:definitions>`;
const field = '<bpmn:extensionElements><camunda:formData><camunda:formField id="approved" type="boolean"/></camunda:formData></bpmn:extensionElements>';
const group = 'camunda:candidateGroups="reviewers"';

/** Deploys the model and starts it once; `complete` completes its task under the claim of `generation`. */
async function started({ send }: SilenceableServer, source: string, initialVariables: readonly object[] = []) {
  const { status, body } = await send(...deploying("p.bpmn", "cibseven-2.2.0", source));
  const result = decodeDefinitionDeployResult(body);
  assert.ok(status === 201 && result.status === "deployed", JSON.stringify(body));
  const put = async (path: string, sent: object) => await send("PUT", path, JSON.stringify(sent), "application/json");
  const answer = await put(definitionVersionStartPath("P", result.definition.version, "start"), { initialVariables });
  assert.equal(answer.status, 201, JSON.stringify(answer.body));
  const { processInstanceId } = (answer.body as { instance: { processInstanceId: string } }).instance;
  const id = { processInstanceId, elementId: "Review", activation: 1 };
  const submittedValues = source.includes("formField") ? [{ key: "approved", value: { kind: "boolean", value: true } }] : [];
  return {
    id, notices: result.notices.map(({ code, detail }) => [code, detail]),
    inbox: async () => decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body),
    held: async () => decodeWorkTaskSnapshot((await send("GET", claimedTasksPath())).body).tasks.map(({ task, claim }) => [task.id, claim]),
    opened: async () => await send("GET", workTaskPath(id)),
    claim: async (actionId: string, expectedGeneration: number) => (await put(workTaskClaimPath(id), { actionId, expectedGeneration })).status,
    free: async (heldBy: string) => (await put(freedClaimPath(`free-${heldBy}`), { taskId: id, heldBy, generation: 1 })).status,
    complete: async (generation: number) => await put(workTaskCompletionPath(`complete-${String(generation)}`), { taskId: id, expectedClaimGeneration: generation, submittedValues }),
  };
}

test("whom the model names, by a fixed name or a variable, completes the task in no group and with or without a form, and claims nothing for it", async () => {
  for (const [attributes, inside] of [['camunda:assignee="demo-user"', ""], ['camunda:assignee="${person}"', field], [`camunda:assignee="demo-user" ${group}`, field]] as const) {
    await withSilenceableServer(async (server) => {
      const { id, notices, inbox, opened, complete } = await started(server, model(attributes, inside), [{ name: "person", value: { kind: "string", value: "demo-user" } }]);
      await server.actAs("clerks");
      assert.deepEqual(notices, attributes.includes(group) ? [] : [["platform.taskWithoutGroup", "assignee"]]);
      const { tasks } = await inbox();
      assert.deepEqual(tasks.map(({ task, claim, claimableByCurrentActor }) => [task.id, claim, claimableByCurrentActor]), [[id, { actorId: "demo-user", generation: 1 }, false]]);
      assert.deepEqual(decodePublicTaskDetail((await opened()).body).workTask.claim, { actorId: "demo-user", generation: 1 });
      const { status, body } = await complete(1);
      assert.deepEqual([status, (body as { state: string }).state], [200, "committed"], JSON.stringify(body));
      assert.deepEqual((await inbox()).tasks, []);
      assert.deepEqual(decodeWorkAuditPage((await server.send("GET", workAuditPath())).body).events.map(({ action }) => action.outcome), ["reserved", "committed"]);
      assert.deepEqual(server.failures.reports, []);
    });
  }
});

test("nobody but operators learns of another person's task, and once they have freed it its group does it, or they do where there is none", async () => {
  for (const [attributes, next] of [[`camunda:assignee="mary" ${group}`, "reviewers"], ['camunda:assignee="mary"', "operators"]] as const) {
    await withSilenceableServer(async (server) => {
      const { id, inbox, held, opened, claim, free, complete } = await started(server, model(attributes));
      await server.actAs("reviewers");
      assert.deepEqual(await inbox(), { tasks: [] });
      assert.deepEqual([(await opened()).status, await claim("early", 0), await claim("later", 1), await free("mary"), (await complete(1)).status], [404, 404, 404, 403, 404]);
      await server.actAs("operators");
      assert.deepEqual(await inbox(), { tasks: [] });
      assert.deepEqual(await held(), [[id, { actorId: "mary", generation: 1 }]]);
      assert.deepEqual([await claim("operator", 1), await free("ann"), await free("mary")], [404, 409, 200]);
      assert.deepEqual(await held(), []);
      await server.actAs(next);
      assert.equal(JSON.stringify(await inbox()).includes("mary"), false);
      assert.equal(await claim("colleague", 2), 201);
      const { status, body } = await complete(3);
      assert.deepEqual([status, (body as { state: string }).state], [200, "committed"], JSON.stringify(body));
      assert.deepEqual(server.failures.reports, []);
    });
  }
});

test("a task whose expression names nobody goes to its group, or to the operations group", async () => {
  for (const [attributes, who] of [[`camunda:assignee="\${person}" ${group}`, "reviewers"], ['camunda:assignee="${person}"', "operators"]] as const) {
    await withSilenceableServer(async (server) => {
      const { id, inbox, claim } = await started(server, model(attributes), [{ name: "person", value: { kind: "null" } }]);
      await server.actAs(who);
      assert.deepEqual((await inbox()).tasks.map(({ task, claim: holder, claimableByCurrentActor }) => [task.id, holder, claimableByCurrentActor]), [[id, null, true]]);
      assert.equal(await claim("claim", 0), 201);
    });
  }
});
