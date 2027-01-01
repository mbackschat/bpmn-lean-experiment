/** A task without a form over HTTP and the engine: from its deployment to its completion, and where it cannot be completed. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  candidateGroupOf, claimedTasksPath, decodeDefinitionDeployResult, decodePublicTaskDetail, decodeWorkAuditPage, decodeWorkTaskSnapshot, definitionVersionStartPath, freedClaimPath, workAuditPath,
  workTaskClaimPath, workTaskCompletionPath, workTaskPath, workTasksPath,
} from "@bpmn-lean/platform-contracts";

import { deploying, withSilenceableServer, type SilenceableServer } from "./support/silenceable-server.ts";

const flow = (from: string, to: string) => `<bpmn:sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;
const model = (task: string, before = "") => `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:without-form">
  <bpmn:process id="P" isExecutable="true">${before}<bpmn:startEvent id="Start"/>${task}<bpmn:endEvent id="End"/>${flow("Start", "Review")}${flow("Review", "End")}</bpmn:process></bpmn:definitions>`;
const grouped = (inside = "") => `<bpmn:userTask id="Review" camunda:candidateGroups="reviewers">${inside}</bpmn:userTask>`;
const outputTask = grouped(`<bpmn:ioSpecification><bpmn:dataOutput id="Out"/><bpmn:inputSet/><bpmn:outputSet><bpmn:dataOutputRefs>Out</bpmn:dataOutputRefs></bpmn:outputSet></bpmn:ioSpecification>
  <bpmn:dataOutputAssociation><bpmn:sourceRef>Out</bpmn:sourceRef><bpmn:targetRef>Result</bpmn:targetRef></bpmn:dataOutputAssociation>`);
const withOutput = model(outputTask, '<bpmn:property id="Result"/>');

/** Starts version 1 of `P`, claims its one task and answers its detail and its completion with no entries. */
async function claimed({ send }: SilenceableServer, initialVariables: readonly object[] = []) {
  const json = async (method: string, path: string, body?: object) => await send(method, path, body && JSON.stringify(body), "application/json");
  const started = await json("PUT", definitionVersionStartPath("P", 1, "start"), { initialVariables });
  assert.equal(started.status, 201, JSON.stringify(started.body));
  const { tasks } = decodeWorkTaskSnapshot((await json("GET", workTasksPath())).body);
  assert.equal(tasks.length, 1);
  const { id } = tasks[0]!.task;
  assert.equal((await json("PUT", workTaskClaimPath(id), { actionId: "claim-1", expectedGeneration: 0 })).status, 201);
  return {
    detail: decodePublicTaskDetail((await json("GET", workTaskPath(id))).body),
    complete: async (shown: object = {}) => await json("PUT", workTaskCompletionPath("complete-1"), { taskId: id, expectedClaimGeneration: 1, submittedValues: [], ...shown }),
    left: async () => decodeWorkTaskSnapshot((await json("GET", workTasksPath())).body).tasks.length,
    outcomes: async () => decodeWorkAuditPage((await json("GET", workAuditPath())).body).events.map(({ action }) => action.outcome),
  };
}

for (const profile of ["cibseven-2.2.0", "bpmn-2.0.2"]) {
  test(`${profile}: a person claims and completes a task without a form`, async () => {
    await withSilenceableServer(async (server) => {
      await server.deploy("p.bpmn", profile, model(grouped()));
      const { detail, complete, left, outcomes } = await claimed(server);
      assert.deepEqual([detail.form, detail.emptyCompletion], [null, undefined]);
      const answer = await complete();
      assert.deepEqual([answer.status, (answer.body as { state: string }).state], [200, "committed"]);
      assert.equal(((await complete()).body as { state: string }).state, "committed");
      assert.equal(await left(), 0);
      assert.deepEqual(await outcomes(), ["claimed", "reserved", "committed"]);
      assert.deepEqual(server.failures.reports, []);
    });
  });

  test(`${profile}: a task whose model expects a value says so before anyone completes it, and stays open`, async () => {
    await withSilenceableServer(async (server) => {
      await server.deploy("p.bpmn", profile, withOutput);
      const { detail, complete, left, outcomes } = await claimed(server);
      assert.deepEqual([detail.form, detail.emptyCompletion], [null, profile === "bpmn-2.0.2" ? { kind: "refused" } : { kind: "missing", names: ["Out"] }]);
      assert.equal((await complete()).status, 422);
      assert.equal(await left(), 1);
      assert.deepEqual(await outcomes(), ["claimed"]);
    });
  });
}

test("a task whose expected value the instance has already tells what it takes over and replaces, and is completed as told", async () => {
  await withSilenceableServer(async (server) => {
    await server.deploy("p.bpmn", "cibseven-2.2.0", withOutput);
    const known = (name: string, value: string) => ({ name, value: { kind: "string", value } });
    const { detail, complete, left } = await claimed(server, [known("Out", "old value"), known("Result", "entered by Anna")]);
    const { emptyCompletion } = detail;
    assert.ok(emptyCompletion?.kind === "takesOver");
    assert.deepEqual(emptyCompletion.values, [{ from: "Out", value: { kind: "string", value: "old value" }, to: "Result", replaced: { kind: "string", value: "entered by Anna" } }]);
    assert.deepEqual(emptyCompletion.copiedNowhere, []);
    assert.equal((await complete({ shownVersion: "another" })).status, 422);
    assert.equal(await left(), 1);
    assert.equal(((await complete({ shownVersion: emptyCompletion.version })).body as { state: string }).state, "committed");
    assert.equal(await left(), 0);
  });
});

test("a task of a called process whose model expects a value says that nobody can tell, is refused by the engine and stays open", async () => {
  await withSilenceableServer(async (server) => {
    const calling = model('<bpmn:callActivity id="Review" calledElement="Called"/>').replace("</bpmn:definitions>", `<bpmn:process id="Called" isExecutable="true"><bpmn:property id="Result"/>
      <bpmn:startEvent id="Begin"/>${outputTask.replace('"Review"', '"Check"')}<bpmn:endEvent id="Finish"/>${flow("Begin", "Check")}${flow("Check", "Finish")}</bpmn:process></bpmn:definitions>`);
    await server.deploy("p.bpmn", "cibseven-2.2.0", calling);
    const { detail, complete, left, outcomes } = await claimed(server);
    assert.deepEqual([detail.form, detail.emptyCompletion], [null, { kind: "notKnown" }]);
    const { status, body } = await complete();
    assert.equal(status, 200);
    assert.deepEqual((body as { engineResult: unknown }).engineResult, { kind: "semantic", outcome: "rejected", reason: "entriesExpected", names: ["Out"] });
    assert.equal(await left(), 1);
    assert.deepEqual(await outcomes(), ["claimed", "reserved", "rejected"]);
  });
});

test("a deployment names each task without a group, which operators alone see, claim and complete, with a form field too", async () => {
  await withSilenceableServer(async (server) => {
    const { send, actAs } = server;
    const noticesOf = async (task: string) => {
      const { status, body } = await send(...deploying("p.bpmn", "cibseven-2.2.0", model(task)));
      const result = decodeDefinitionDeployResult(body);
      assert.ok(status === 201 && result.status === "deployed", JSON.stringify(body));
      return result.notices;
    };
    const json = async (path: string, body: object) => await send("PUT", path, JSON.stringify(body), "application/json");
    const listed = async () => decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body);
    assert.deepEqual(await noticesOf(grouped()), []);
    for (const [assignee, codes] of [["ada", ["platform.taskNotClaimable"]], ["${person}", ["platform.taskWithoutGroup", "platform.taskPerhapsNotClaimable"]]] as const) {
      assert.deepEqual((await noticesOf(`<bpmn:userTask id="Review" camunda:assignee="${assignee}"/>`)).map(({ code }) => code), codes);
    }
    const field = '<bpmn:extensionElements><camunda:formData><camunda:formField id="approved" type="boolean"/></camunda:formData></bpmn:extensionElements>';
    for (const [index, inside] of ["", field].entries()) {
      assert.deepEqual(await noticesOf(`<bpmn:userTask id="Review">${inside}</bpmn:userTask>`), [{ code: "platform.taskWithoutGroup", element: "Review", detail: "candidateGroups" }]);
      const started = await json(definitionVersionStartPath("P", index + 4, `start-${String(index)}`), { initialVariables: [] });
      assert.equal(started.status, 201);
      const { processInstanceId } = (started.body as { instance: { processInstanceId: string } }).instance;
      const id = { processInstanceId, elementId: "Review", activation: 1 };
      const claim = async (actionId: string) => (await json(workTaskClaimPath(id), { actionId, expectedGeneration: 0 })).status;
      await actAs("reviewers");
      assert.deepEqual(await listed(), { tasks: [] });
      assert.deepEqual([await claim(`reviewer-${String(index)}`), (await send("GET", workTaskPath(id))).status], [404, 404]);
      await actAs("operators");
      const { tasks } = await listed();
      assert.deepEqual(tasks.map((task) => [task.task.id, candidateGroupOf(task.task), task.claimableByCurrentActor]), [[id, null, true]]);
      assert.equal(await claim(`operator-${String(index)}`), 201);
      const submittedValues = inside === "" ? [] : [{ key: "approved", value: { kind: "boolean", value: true } }];
      const completed = await json(workTaskCompletionPath(`complete-${String(index)}`), { taskId: id, expectedClaimGeneration: 1, submittedValues });
      assert.deepEqual([completed.status, (completed.body as { state: string }).state], [200, "committed"], JSON.stringify(completed.body));
      assert.deepEqual((await listed()).tasks, []);
    }
    assert.deepEqual(server.failures.reports, []);
  });
});

test("whoever leaves the operations group after the claim of a task without a group completes it no more, and an operator frees it for the others", async () => {
  await withSilenceableServer(async (server) => {
    const { send, actAs } = server;
    await server.deploy("p.bpmn", "cibseven-2.2.0", model('<bpmn:userTask id="Review"/>'));
    await actAs("operators");
    const json = async (path: string, body: object) => await send("PUT", path, JSON.stringify(body), "application/json");
    const { detail: { workTask: { task: { id } } }, complete } = await claimed(server);
    const listed = async () => decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks.map(({ claim }) => claim?.generation ?? null);
    await actAs("reviewers");
    const refused = await complete();
    assert.deepEqual([refused.status, await listed()], [404, []]);
    assert.equal(JSON.stringify(refused.body).includes("Review"), false, "the answer tells nothing of the task");
    await actAs("operators");
    assert.deepEqual(await listed(), [1], "the task is open and claimed as before");
    const { body } = await send("GET", claimedTasksPath());
    const [held] = decodeWorkTaskSnapshot(body).tasks;
    assert.equal((await json(freedClaimPath("free-1"), { taskId: id, heldBy: held!.claim!.actorId, generation: 1 })).status, 200);
    assert.equal((await json(workTaskClaimPath(id), { actionId: "claim-2", expectedGeneration: 2 })).status, 201);
    const completed = await json(workTaskCompletionPath("complete-2"), { taskId: id, expectedClaimGeneration: 3, submittedValues: [] });
    assert.deepEqual([completed.status, (completed.body as { state: string }).state, await listed()], [200, "committed", []]);
    assert.deepEqual(server.failures.reports, []);
  });
});
