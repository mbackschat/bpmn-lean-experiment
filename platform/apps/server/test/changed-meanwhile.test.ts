/** What becomes of a task's form while another step changes what it shows, over the composed server and the engine itself. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodePublicTaskDetail, decodeWorkTaskSnapshot, definitionVersionStartPath, workTaskClaimPath, workTaskCompletionPath, workTaskPath, workTasksPath } from "@bpmn-lean/platform-contracts";
import type { ExecutionState, PublicStructuredTaskFormV1, PublicWorkTaskId } from "@bpmn-lean/platform-contracts";

import { withSilenceableServer } from "./support/silenceable-server.ts";
import type { SilenceableServer } from "./support/silenceable-server.ts";

const processId = "Two_Reviews";
const steps = ["Approve", "Correct"] as const;
type Step = typeof steps[number];
const amountOf = (step: Step) => `${step}_amount`;

/** Two tasks open side by side, which show and write the same amount; rejecting hides it. */
const source = `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:bpmnLean="urn:bpmn-lean:bpmn:extensions:v1" xmlns:c7="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:test:two-reviews">
  <bpmn:process id="${processId}" isExecutable="true">
    <bpmn:property id="Amount"/>${steps.map((step) => `<bpmn:property id="${step}_item"/>`).join("")}
    <bpmn:startEvent id="Start"/>
    <bpmn:parallelGateway id="Both" gatewayDirection="Diverging"/>
    <bpmn:sequenceFlow id="To_Both" sourceRef="Start" targetRef="Both"/>${steps.map((step) => `
    <bpmn:userTask id="${step}" name="${step}" c7:candidateGroups="reviewers">
      <bpmn:documentation>Review the amount.</bpmn:documentation>
      <bpmn:ioSpecification id="${step}_io">
        <bpmn:dataOutput id="${amountOf(step)}"/><bpmn:dataOutput id="${step}_resolution"/>
        <bpmn:inputSet id="${step}_in"/>
        <bpmn:outputSet id="${step}_out"><bpmn:dataOutputRefs>${amountOf(step)}</bpmn:dataOutputRefs><bpmn:dataOutputRefs>${step}_resolution</bpmn:dataOutputRefs></bpmn:outputSet>
      </bpmn:ioSpecification>
      <bpmn:dataOutputAssociation id="${step}_writes"><bpmn:sourceRef>${amountOf(step)}</bpmn:sourceRef><bpmn:targetRef>Amount</bpmn:targetRef></bpmn:dataOutputAssociation>
      <bpmn:dataOutputAssociation id="${step}_resolves"><bpmn:sourceRef>${step}_resolution</bpmn:sourceRef><bpmn:targetRef>${step}_item</bpmn:targetRef></bpmn:dataOutputAssociation>
      <bpmn:rendering id="${step}_form"><bpmn:extensionElements><bpmnLean:structuredForm>${JSON.stringify({
        schemaVersion: "bpmn-lean-structured-human-work-source/v1", worklistPriority: 50,
        form: {
          schemaVersion: "bpmn-lean-structured-form/v1", resolutionVariable: `${step}_resolution`,
          fields: [{ key: amountOf(step), label: "Amount", helpText: null, defaultValue: null, visibleForActions: ["approve"], requiredForActions: [], kind: "integer", minimum: 0, maximum: 1_000_000 }],
          actions: [
            { id: "approve", label: "Approve", intent: "primary", resolutionValue: "approved" },
            { id: "reject", label: "Reject", intent: "destructive", resolutionValue: "rejected" },
          ],
        },
      })}</bpmnLean:structuredForm></bpmn:extensionElements></bpmn:rendering>
    </bpmn:userTask>
    <bpmn:sequenceFlow id="To_${step}" sourceRef="Both" targetRef="${step}"/>
    <bpmn:endEvent id="After_${step}"/>
    <bpmn:sequenceFlow id="From_${step}" sourceRef="${step}" targetRef="After_${step}"/>`).join("")}
  </bpmn:process>
</bpmn:definitions>`;

test("whoever approves an amount that another step changed meanwhile is stopped and shown the new one, touched or not", async () => {
  await withSilenceableServer(async (server) => {
    for (const [name, entered] of [["left-alone", 500], ["touched", 700]] as const) {
      const review = await reviewing(server, name);
      const opened = await review.open("Approve");
      assert.deepEqual(opened.fields[0]?.currentValue, { kind: "integer", value: 500 });
      assert.equal((await review.complete("Correct", "correct", "approve", 5_000, await review.open("Correct"))).status, 200);

      const stopped = await review.complete("Approve", "approve-1", "approve", entered, opened);
      assert.equal(stopped.status, 422, JSON.stringify(stopped.body));
      assert.deepEqual((stopped.body as Readonly<{ error: Readonly<{ issues: unknown }> }>).error.issues,
        [{ code: "currentValueChanged", target: { kind: "field", key: "Approve_amount" } }]);

      const shown = await review.open("Approve");
      assert.deepEqual(shown.fields[0]?.currentValue, { kind: "integer", value: 5_000 });
      assert.equal((await review.complete("Approve", "approve-2", "approve", 5_000, shown)).status, 200);
      assert.deepEqual(await review.stored(), { kind: "integer", value: 5_000 });
    }
  });
});

test("an amount that the chosen action hides stops nothing and stays as the other step stored it", async () => {
  await withSilenceableServer(async (server) => {
    const review = await reviewing(server, "hidden");
    const opened = await review.open("Approve");
    assert.equal((await review.complete("Correct", "correct", "approve", 5_000, await review.open("Correct"))).status, 200);
    assert.equal((await review.complete("Approve", "reject-1", "reject", undefined, opened)).status, 200);
    assert.deepEqual(await review.stored(), { kind: "integer", value: 5_000 });
  });
});

test("under cibseven-2.2.0 a value that the generated form cannot show is kept, removed or replaced", async () => {
  await withSilenceableServer(async ({ deploy, send }) => {
    for (const [name, submitted, after] of [
      ["kept", { kind: "kept" }, { kind: "string", value: "yes" }], ["removed", { kind: "null" }, { kind: "null" }], ["replaced", { kind: "boolean", value: true }, { kind: "boolean", value: true }],
    ] as const) {
      const key = `Generated_${name}`;
      const { version } = await deploy(`${name}.bpmn`, "cibseven-2.2.0", `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:test:generated">
        <bpmn:process id="${key}" isExecutable="true" camunda:historyTimeToLive="P1D">
          <bpmn:startEvent id="Start"/><bpmn:sequenceFlow id="To_Decide" sourceRef="Start" targetRef="Decide"/>
          <bpmn:userTask id="Decide" camunda:candidateGroups="reviewers"><bpmn:extensionElements><camunda:formData><camunda:formField id="approved" type="boolean"/></camunda:formData></bpmn:extensionElements></bpmn:userTask>
          <bpmn:sequenceFlow id="To_End" sourceRef="Decide" targetRef="End"/><bpmn:endEvent id="End"/>
        </bpmn:process></bpmn:definitions>`);
      const started = await send("PUT", definitionVersionStartPath(key, version, name),
        JSON.stringify({ initialVariables: [{ name: "approved", value: { kind: "string", value: "yes" } }] }));
      assert.equal(started.status, 201, JSON.stringify(started.body));
      const { processInstanceId } = (started.body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance;
      const taskId = decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks
        .find(({ task }) => task.id.processInstanceId === processInstanceId)?.task.id ?? assert.fail("the task is open");
      assert.equal((await send("PUT", workTaskClaimPath(taskId), JSON.stringify({ actionId: `${name}-claim`, expectedGeneration: 0 }))).status, 201);
      const { form } = decodePublicTaskDetail((await send("GET", workTaskPath(taskId))).body);
      assert.deepEqual(form?.fields[0], { key: "approved", type: "boolean", currentValue: { kind: "string", value: "yes" }, compatibility: "incompatible" });
      const completed = await send("PUT", workTaskCompletionPath(`${name}-complete`), JSON.stringify({
        taskId, expectedClaimGeneration: 1, submittedValues: [{ key: "approved", value: submitted }], shownVersions: form?.valueVersions }));
      assert.equal(completed.status, 200, JSON.stringify(completed.body));
      const { body } = await send("GET", `/api/v1/process-instances/${encodeURIComponent(processInstanceId)}/execution?afterRevision=0`);
      const { current } = body as Readonly<{ current: Readonly<{ state: ExecutionState }> }>;
      assert.equal(current.state.variables.find((variable) => variable.name === "approved")?.value.kind, after.kind);
      if ("value" in after) assert.deepEqual(current.state.variables.find((variable) => variable.name === "approved")?.value, after);
    }
  });
});

/** An instance whose amount is 500 and whose two tasks are claimed. */
async function reviewing({ deploy, send }: SilenceableServer, name: string) {
  const { version } = await deploy(`${name}.bpmn`, "bpmn-2.0.2", source.replace("urn:test:two-reviews", `urn:test:${name}`));
  const started = await send("PUT", definitionVersionStartPath(processId, version, name),
    JSON.stringify({ initialVariables: [{ name: "Amount", value: { kind: "integer", value: 500 } }] }));
  assert.equal(started.status, 201, JSON.stringify(started.body));
  const { processInstanceId } = (started.body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance;
  const { tasks } = decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body);
  const idOf = (step: Step): PublicWorkTaskId =>
    tasks.find(({ task }) => task.id.processInstanceId === processInstanceId && task.id.elementId === step)?.task.id ?? assert.fail(`${step} is open`);
  for (const step of steps) {
    const claimed = await send("PUT", workTaskClaimPath(idOf(step)), JSON.stringify({ actionId: `${name}-claim-${step}`, expectedGeneration: 0 }));
    assert.equal(claimed.status, 201, JSON.stringify(claimed.body));
  }
  return {
    open: async (step: Step): Promise<PublicStructuredTaskFormV1> => {
      const { form } = decodePublicTaskDetail((await send("GET", workTaskPath(idOf(step)))).body);
      assert.ok(form !== null && "schemaVersion" in form);
      return form;
    },
    complete: (step: Step, actionId: string, resolutionActionId: string, amount: number | undefined, form: PublicStructuredTaskFormV1) =>
      send("PUT", workTaskCompletionPath(`${name}-${actionId}`), JSON.stringify({
        schemaVersion: "bpmn-lean-structured-work-completion/v1", taskId: idOf(step), expectedClaimGeneration: 1, resolutionActionId,
        fields: amount === undefined ? {} : { [amountOf(step)]: amount }, shownVersions: form.valueVersions,
      })),
    stored: async () => {
      const { body } = await send("GET", `/api/v1/process-instances/${encodeURIComponent(processInstanceId)}/execution?afterRevision=0`);
      const { current } = body as Readonly<{ current: Readonly<{ state: ExecutionState }> }>;
      return current.state.variables.find(({ name }) => name === "Amount")?.value;
    },
  };
}
