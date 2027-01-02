/** What a local server answers while it reads a history that takes longer than one request may last. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeWorkTaskSnapshot, definitionVersionStartPath, workTaskClaimPath, workTaskCompletionPath, workTasksPath } from "@bpmn-lean/platform-contracts";
import { defaultAnswerLimitMs } from "@bpmn-lean/platform-server";

import { withSilenceableServer } from "./support/silenceable-server.ts";

const processId = "Long_History";
/** Each completed task is one input more, and the slow engine gives one input a page. */
const tasks = Array.from({ length: 9 }, (_, index) => `Task_${String(index + 1)}`);
const nodes = ["Start", ...tasks, "End"];
const source = `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:test:long">
  <bpmn:process id="${processId}" isExecutable="true">
    <bpmn:startEvent id="Start"/>${tasks.map((id) => `<bpmn:userTask id="${id}" name="${id}" camunda:candidateGroups="reviewers">
      <bpmn:extensionElements><camunda:formData><camunda:formField id="approved" type="boolean"/></camunda:formData></bpmn:extensionElements>
    </bpmn:userTask>`).join("")}<bpmn:endEvent id="End"/>
    ${nodes.slice(1).map((id, index) => `<bpmn:sequenceFlow id="To_${id}" sourceRef="${nodes[index]!}" targetRef="${id}"/>`).join("")}
  </bpmn:process>
</bpmn:definitions>`;

test("a history that is merely long is not available yet, and each request goes on where the last one ended", async () => {
  await withSilenceableServer(async ({ engine, send, deploy }) => {
    await deploy("long.bpmn", "cibseven-2.2.0", source);
    const started = await send("PUT", definitionVersionStartPath(processId, 1, "first"), JSON.stringify({ initialVariables: [] }));
    assert.equal(started.status, 201, JSON.stringify(started.body));
    const { processInstanceId } = (started.body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance;
    for (const task of tasks) {
      const [open] = decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks;
      assert.equal(open?.task.id.elementId, task);
      assert.equal((await send("PUT", workTaskClaimPath(open.task.id), JSON.stringify({ actionId: `claim-${task}`, expectedGeneration: 0 }))).status, 201);
      const completed = await send("PUT", workTaskCompletionPath(`complete-${task}`), JSON.stringify({
        taskId: open.task.id, expectedClaimGeneration: 1, submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }] }));
      assert.ok(completed.status !== undefined && completed.status < 300, JSON.stringify(completed));
    }

    engine.readSlowly(2_500);
    const read = async (path: string) => {
      const [beganMs, before] = [engine.now(), engine.pagesRead()];
      const { status, body } = await send("GET", path);
      return { status, pages: engine.pagesRead() - before, tookMs: engine.now() - beganMs, body: JSON.stringify(body) };
    };
    // Ten pages each: the first request reads the executions, the second one only the occurrences, since the executions are stored to their end by then.
    for (const [path, code] of [
      [`/api/v1/process-instances/${processInstanceId}/execution?afterRevision=0`, "executionPublicationUnavailable"],
      [`/api/v1/definitions/${processId}/versions/1/flow-node-metrics`, "flowNodeMetricsUnavailable"],
    ] as const) {
      const first = await read(path);
      assert.deepEqual([first.status, first.pages, first.body.includes(code)], [503, 8, true], first.body);
      assert.ok(first.tookMs + engine.earlierPublicationWaitMs()! < defaultAnswerLimitMs, "one more part that is read back still fits");
      const { status, pages } = await read(path);
      assert.deepEqual([status, pages], [200, 2], path);
    }
  });
});

test("a local server lets the engine read one earlier part back within a call, which takes it 3 to 4 seconds", async () => {
  await withSilenceableServer(async ({ engine }) => {
    assert.equal(defaultAnswerLimitMs, 30_000);
    assert.equal(engine.earlierPublicationWaitMs(), 5_000);
  });
});
