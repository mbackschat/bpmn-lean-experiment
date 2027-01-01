/** A task whose model names a person, over HTTP and the engine: who sees it, who completes it, and what becomes of it once it is freed. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  claimedTasksPath, decodeDefinitionDeployResult, decodePublicTaskDetail, decodeWorkAuditPage, decodeWorkTaskSnapshot, definitionVersionStartPath, freedClaimPath,
  workAuditPath, workTaskClaimPath, workTaskCompletionPath, workTaskPath, workTaskReleasePath, workTasksPath,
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
    release: async (actionId: string, generation: number) => (await send("DELETE", workTaskReleasePath(id, { actionId, generation }))).status,
    free: async (heldBy: string) => (await put(freedClaimPath(`free-${heldBy}`), { taskId: id, heldBy, generation: 1 })).status,
    complete: async (generation: number) => await put(workTaskCompletionPath(`complete-${String(generation)}`), { taskId: id, expectedClaimGeneration: generation, submittedValues }),
  };
}

test("whom the model names, by a fixed name or a variable, completes the task in no group and with or without a form, and claims nothing for it", async () => {
  for (const [attributes, inside] of [['camunda:assignee="demo-user"', ""], ['camunda:assignee="${person}"', field], [`camunda:assignee="demo-user" ${group}`, field]] as const) {
    await withSilenceableServer(async (server) => {
      const { id, notices, inbox, opened, complete } = await started(server, model(attributes, inside), [{ name: "person", value: { kind: "string", value: "demo-user" } }]);
      await server.actAs("clerks");
      assert.deepEqual(notices, [attributes.includes(group) ? ["platform.taskForOnePerson", "candidateGroups"] : ["platform.taskWithoutGroup", "assignee"]]);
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

test("whoever releases the task of their name is told before that they lose it, and then has no right to it outside the group", async () => {
  for (const [attributes, groups, isLost] of [[`camunda:assignee="demo-user" ${group}`, "clerks", true], ['camunda:assignee="demo-user"', "reviewers", true], [`camunda:assignee="demo-user" ${group}`, "reviewers", false], ['camunda:assignee="demo-user"', "operators", false]] as const) {
    await withSilenceableServer(async (server) => {
      const { id, inbox, opened, claim, release, complete } = await started(server, model(attributes));
      await server.actAs(groups);
      assert.deepEqual((await inbox()).tasks.map(({ lostByRelease }) => lostByRelease), [isLost ? true : undefined]);
      assert.equal(decodePublicTaskDetail((await opened()).body).workTask.lostByRelease, isLost ? true : undefined);
      assert.equal(await release("release", 1), 200);
      assert.equal(await release("release", 1), 200, "a repeat after a lost answer");
      assert.deepEqual((await inbox()).tasks.map(({ task }) => task.id), isLost ? [] : [id]);
      assert.deepEqual([(await complete(1)).status, await claim("again", 2)], [404, isLost ? 404 : 201], "nobody completes what they do not hold");
      assert.deepEqual(server.failures.reports, []);
    });
  }
});

test("a name counts exactly as the model writes it: a task for Demo-User is not one for demo-user", async () => {
  await withSilenceableServer(async (server) => {
    const { id, inbox, held, claim, release, complete } = await started(server, model(`camunda:assignee="Demo-User" ${group}`));
    await server.actAs("reviewers");
    assert.deepEqual([await inbox(), await claim("claim", 1), await release("release", 1), (await complete(1)).status], [{ tasks: [] }, 404, 404, 404]);
    await server.actAs("operators");
    assert.deepEqual(await held(), [[id, { actorId: "Demo-User", generation: 1 }]]);
  });
});

test("whoever starts a process does the task that its model gives to its starter, and a start that names another starter is refused", async () => {
  await withSilenceableServer(async (server) => {
    const source = model(`camunda:assignee="\${starter}" ${group}`).replace('<bpmn:startEvent id="Start"/>', '<bpmn:startEvent id="Start" camunda:initiator="starter"/>');
    const { id, notices, inbox, claim, complete } = await started(server, source);
    assert.deepEqual(notices, [["platform.taskForOnePerson", "candidateGroups"]]);
    await server.actAs("clerks");
    assert.deepEqual((await inbox()).tasks.map(({ task, claim: holder }) => [task.id, holder]), [[id, { actorId: "demo-user", generation: 1 }]]);
    const forged = await server.send("PUT", definitionVersionStartPath("P", 1, "forged"), JSON.stringify({ initialVariables: [{ name: "starter", value: { kind: "string", value: "anna" } }] }), "application/json");
    assert.deepEqual((forged.body as { failure: object }).failure, { code: "startStarterGiven", evidence: "This process records who started it in `starter`. Leave this value out." });
    assert.equal(await claim("again", 1), 409);
    assert.equal((await complete(1)).status, 200);
    assert.deepEqual([(await inbox()).tasks, server.failures.reports], [[], []]);
  });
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
