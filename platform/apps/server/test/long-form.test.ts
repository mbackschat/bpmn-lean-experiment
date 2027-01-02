/** A form that shows many full stored texts is completed by a person who adds one word, over the composed server and the engine itself. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodePublicTaskDetail, decodeWorkTaskSnapshot, definitionVersionStartPath, workTaskClaimPath, workTaskCompletionPath, workTaskPath, workTasksPath } from "@bpmn-lean/platform-contracts";
import type { ExecutionState, PublicStructuredTaskFormV1, PublicWorkTaskId } from "@bpmn-lean/platform-contracts";

import { withSilenceableServer } from "./support/silenceable-server.ts";

const processId = "Long_Review";
const longest = 8_192;
const itemOf = (index: number) => `Text${String(index).padStart(2, "0")}`;

/** A User Task whose structured form shows `items`, each a text of up to the engine's longest. */
function formTask(id: string, items: readonly string[]): string {
  const outputs = [...items, `${id}_resolution`];
  return `<bpmn:userTask id="${id}" name="${id}" c7:candidateGroups="reviewers">
      <bpmn:documentation>Review the texts.</bpmn:documentation>
      <bpmn:ioSpecification id="${id}_io">${outputs.map((item) => `<bpmn:dataOutput id="${id}_${item}"/>`).join("")}<bpmn:inputSet id="${id}_in"/>
        <bpmn:outputSet id="${id}_out">${outputs.map((item) => `<bpmn:dataOutputRefs>${id}_${item}</bpmn:dataOutputRefs>`).join("")}</bpmn:outputSet></bpmn:ioSpecification>
      ${outputs.map((item) => `<bpmn:dataOutputAssociation id="${id}_${item}_writes"><bpmn:sourceRef>${id}_${item}</bpmn:sourceRef><bpmn:targetRef>${item}</bpmn:targetRef></bpmn:dataOutputAssociation>`).join("")}
      <bpmn:rendering id="${id}_form"><bpmn:extensionElements><bpmnLean:structuredForm>${JSON.stringify({
        schemaVersion: "bpmn-lean-structured-human-work-source/v1", worklistPriority: 50,
        form: {
          schemaVersion: "bpmn-lean-structured-form/v1", resolutionVariable: `${id}_${id}_resolution`,
          fields: items.map((item) => ({ key: `${id}_${item}`, label: item, helpText: null, defaultValue: null, visibleForActions: "all", requiredForActions: ["done"],
            kind: "text", multiline: true, minLength: 1, maxLength: longest })),
          actions: [{ id: "done", label: "Done", intent: "primary", resolutionValue: "done" }, { id: "back", label: "Back", intent: "neutral", resolutionValue: "back" }],
        },
      })}</bpmnLean:structuredForm></bpmn:extensionElements></bpmn:rendering>
    </bpmn:userTask>`;
}

/** Tasks that store seven full texts each, as many as one completion takes, and then a review of all of them with one new field. */
function sourceOf(stored: number): Readonly<{ source: string; fills: readonly (readonly string[])[] }> {
  const items = Array.from({ length: stored }, (_, index) => itemOf(index));
  const fills = Array.from({ length: Math.ceil(stored / 7) }, (_, index) => items.slice(index * 7, index * 7 + 7));
  const tasks = [...fills.map((filled, index) => [`Fill${String(index)}`, filled] as const), ["Review", [...items, "Agreed"]] as const];
  const steps = ["Start", ...tasks.map(([id]) => id), "End"];
  return { fills, source: `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:bpmnLean="urn:bpmn-lean:bpmn:extensions:v1" xmlns:c7="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:test:long-review">
  <bpmn:process id="${processId}" isExecutable="true">
    ${[...items, "Agreed", ...tasks.map(([id]) => `${id}_resolution`)].map((item) => `<bpmn:property id="${item}"/>`).join("")}
    <bpmn:startEvent id="Start"/>${tasks.map(([id, shown]) => formTask(id, shown)).join("")}<bpmn:endEvent id="End"/>
    ${steps.slice(1).map((to, index) => `<bpmn:sequenceFlow id="To_${to}" sourceRef="${steps[index]!}" targetRef="${to}"/>`).join("")}
  </bpmn:process>
</bpmn:definitions>` };
}

for (const stored of [8, 16, 31]) {
  test(`a person who adds one word to a form of ${String(stored)} full stored texts completes the task, and every text stays`, async () => {
    await withSilenceableServer(async ({ deploy, send }) => {
      const { source, fills } = sourceOf(stored);
      const { version } = await deploy("long.bpmn", "bpmn-2.0.2", source);
      const started = await send("PUT", definitionVersionStartPath(processId, version, "long"), JSON.stringify({ initialVariables: [] }));
      assert.equal(started.status, 201, JSON.stringify(started.body));
      const { processInstanceId } = (started.body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance;
      const complete = async (id: string, fieldsOf: (form: PublicStructuredTaskFormV1) => Readonly<Record<string, string>>) => {
        const taskId: PublicWorkTaskId = decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks
          .find(({ task }) => task.id.elementId === id)?.task.id ?? assert.fail(`${id} is open`);
        assert.equal((await send("PUT", workTaskClaimPath(taskId), JSON.stringify({ actionId: `claim-${id}`, expectedGeneration: 0 }))).status, 201);
        const { form } = decodePublicTaskDetail((await send("GET", workTaskPath(taskId))).body);
        assert.ok(form !== null && "schemaVersion" in form);
        const request = JSON.stringify({ schemaVersion: "bpmn-lean-structured-work-completion/v1", taskId, expectedClaimGeneration: 1,
          resolutionActionId: "done", fields: fieldsOf(form), shownVersions: form.valueVersions });
        const completed = await send("PUT", workTaskCompletionPath(`complete-${id}`), request);
        assert.equal(completed.status, 200, `${id}: ${JSON.stringify(completed.body)}`);
        assert.equal((completed.body as Readonly<{ state: string }>).state, "committed", `${id}: ${JSON.stringify(completed.body)}`);
        assert.deepEqual(await send("PUT", workTaskCompletionPath(`complete-${id}`), request), completed, "a repeat has the same answer");
      };
      const textOf = (item: string) => item.slice(-1).repeat(longest);
      for (const [index, items] of fills.entries()) {
        await complete(`Fill${String(index)}`, () => Object.fromEntries(items.map((item) => [`Fill${String(index)}_${item}`, textOf(item)])));
      }
      await complete("Review", (form) => {
        assert.equal(form.fields.filter(({ currentValue }) => currentValue.kind === "string").length, stored);
        return { Review_Agreed: "yes" };
      });
      const { body } = await send("GET", `/api/v1/process-instances/${encodeURIComponent(processInstanceId)}/execution?afterRevision=0`);
      const { current } = body as Readonly<{ current: Readonly<{ state: ExecutionState }> }>;
      const valueOf = (name: string) => current.state.variables.find((variable) => variable.name === name)?.value;
      assert.deepEqual(valueOf("Agreed"), { kind: "string", value: "yes" });
      for (const item of fills.flat()) assert.deepEqual(valueOf(item), { kind: "string", value: textOf(item) }, item);
    });
  });
}
