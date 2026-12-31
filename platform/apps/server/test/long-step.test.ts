/** An instance whose first step publishes three pairs of batches, as a person meets it: read whole or page by page, exported, counted and after a restart. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";

import {
  decodeExecutionPublicationExport,
  decodeWorkTaskSnapshot,
  definitionVersionStartPath,
  executionPublicationExportPath,
  executionPublicationPath,
  flowNodeMetricsPath,
  processInstancesPath,
  workTaskClaimPath,
  workTaskCompletionPath,
  workTasksPath,
} from "@bpmn-lean/platform-contracts";
import type { CommittedTransitionBatch, ExecutionPublicationPage, FlowNodeMetricsSnapshot } from "@bpmn-lean/platform-contracts";

import { withSilenceableServer } from "./support/silenceable-server.ts";

const flow = (from: string, to: string) => `<bpmn:sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;
/** A long history is compared by digest, never whole. */
const digest = (batches: readonly CommittedTransitionBatch[]): string => createHash("sha256").update(JSON.stringify(batches)).digest("hex");
/** An order of 42 lines, each checked, priced and booked in the step that starts it. */
const order = `<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="Definitions" targetNamespace="urn:order"><bpmn:process id="Order" isExecutable="true">
  <bpmn:startEvent id="Start"/><bpmn:subProcess id="Lines">
    <bpmn:multiInstanceLoopCharacteristics isSequential="true"><bpmn:loopCardinality>42</bpmn:loopCardinality></bpmn:multiInstanceLoopCharacteristics>
    <bpmn:startEvent id="Line"/><bpmn:manualTask id="Check"/><bpmn:manualTask id="Price"/><bpmn:manualTask id="Book"/><bpmn:endEvent id="Booked"/>
    ${flow("Line", "Check")}${flow("Check", "Price")}${flow("Price", "Book")}${flow("Book", "Booked")}
  </bpmn:subProcess><bpmn:userTask id="Approve" camunda:candidateGroups="reviewers"/><bpmn:endEvent id="End"/>
  ${flow("Start", "Lines")}${flow("Lines", "Approve")}${flow("Approve", "End")}</bpmn:process></bpmn:definitions>`;

test("an order of 42 lines that starts in one step is read whole, whatever the pages, exported, counted and kept over a restart", async () => {
  await withSilenceableServer(async ({ deploy, engine, send, failures, restart }) => {
    await deploy("order.bpmn", "cibseven-2.2.0", order);
    const started = await send("PUT", definitionVersionStartPath("Order", 1, "start"), JSON.stringify({ initialVariables: [] }));
    assert.equal(started.status, 201, JSON.stringify(started.body));
    const { processInstanceId } = (started.body as { instance: { processInstanceId: string } }).instance;
    const metricsPath = flowNodeMetricsPath("Order", 1);
    // The engine gives one pair of batches a page, and the time of a request ends before the third: the server goes on from what it has.
    engine.readSlowly(12_000);
    const answers = async (path: string): Promise<readonly (number | undefined)[]> => {
      const statuses = [];
      while (statuses.at(-1) !== 200 && statuses.length < 5) statuses.push((await send("GET", path)).status);
      return statuses;
    };
    assert.deepEqual(await answers(executionPublicationPath({ processInstanceId, afterRevision: 0 })), [503, 200]);
    assert.deepEqual(await answers(metricsPath), [503, 503, 200], "each of these looks for further steps of the instance first");

    const page = async (afterRevision: number, limit?: number): Promise<ExecutionPublicationPage> => {
      const { status, body } = await send("GET", executionPublicationPath({ processInstanceId, afterRevision, ...(limit === undefined ? {} : { limit }) }));
      assert.equal(status, 200, JSON.stringify(body));
      return body as ExecutionPublicationPage;
    };
    const read = async (limit?: number) => {
      const batches: CommittedTransitionBatch[] = [];
      let [through, pages] = [0, 0];
      for (;;) {
        const { batches: more, current, headRevision, pageThroughRevision } = await page(through, limit);
        pages += 1;
        batches.push(...more);
        through = pageThroughRevision;
        assert.equal(current === null, through < headRevision, "the state is told with the last page alone");
        if (through === headRevision) return { batches, pages };
        assert.ok(pages < 10);
      }
    };
    const whole = await read();
    const [first, ...further] = whole.batches;
    assert.equal(further.length, 2);
    assert.ok(further.every(({ commandId, transitions: [step] }) => commandId === first!.commandId && step.role.kind !== "input"));
    const revisions = whole.batches.flatMap(({ transitions }) => transitions.map(({ revision }) => revision));
    assert.deepEqual(revisions, Array.from(revisions, (_, index) => index + 1), "each step once and in its order");
    const told = digest(whole.batches);
    const byOne = await read(1);
    assert.deepEqual([digest(byOne.batches), byOne.pages], [told, 3]);
    assert.equal(digest((await read(2)).batches), told);

    const exported = async () => {
      const { status, body } = await send("GET", executionPublicationExportPath(processInstanceId));
      assert.equal(status, 200);
      return decodeExecutionPublicationExport(body, { definition: (body as { definition: never }).definition, processInstanceId }).batches as readonly CommittedTransitionBatch[];
    };
    assert.equal(digest(await exported()), told);
    const counted = async () => {
      const { status, body } = await send("GET", metricsPath);
      assert.equal(status, 200, JSON.stringify(body));
      return Object.fromEntries((body as Readonly<{ snapshot: FlowNodeMetricsSnapshot }>).snapshot.flowNodes.map(({ elementId, frequency, completed }) => [elementId, [frequency, completed]]));
    };
    const { Check, Price, Book, Approve } = await counted();
    assert.deepEqual([Check, Price, Book, Approve], [[42, 42], [42, 42], [42, 42], [1, 0]]);
    const { status, body } = await send("GET", processInstancesPath());
    assert.equal(status, 200);
    assert.ok(JSON.stringify(body).includes(processInstanceId));

    await restart();
    assert.deepEqual([digest((await read()).batches), digest(await exported())], [told, told]);
    const taskId = decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks[0]?.task.id ?? assert.fail("the task is open");
    assert.equal((await send("PUT", workTaskClaimPath(taskId), JSON.stringify({ actionId: "claimed", expectedGeneration: 0 }))).status, 201);
    const approved = await send("PUT", workTaskCompletionPath("approved"), JSON.stringify({ taskId, expectedClaimGeneration: 1, submittedValues: [] }));
    assert.equal(approved.status, 200, JSON.stringify(approved.body));
    const { batches } = await read(1);
    assert.deepEqual([digest(batches.slice(0, 3)), batches.length], [told, 4]);
    assert.deepEqual((await counted()).Approve, [1, 1]);
    assert.deepEqual(failures.reports, []);
  });
});
