/**
 * The mark each step of a process chain leaves in the chain's memo: which activations are a step, and that the installed SDK runs
 * the interceptor that writes it. A replay Worker reads a history, which needs no server, and refuses an Event that no command made.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { JsonValue } from "../src/port.ts";
import { bundleOfRelease } from "./fixtures/other-release.ts";
import { programOf } from "./fixtures/programs.ts";

const { isStep } = await import(new URL("../dist/change-mark.js", import.meta.url).href) as typeof import("../src/change-mark.ts");
const { EngineWorker } = await import(new URL("../dist/engine-worker.js", import.meta.url).href) as typeof import("../src/engine-worker.ts");
const { replayHistory } = await import(new URL("../dist/worker.js", import.meta.url).href) as typeof import("../src/worker.ts");

const [query, update, timer, resolved, begin] = [{ queryWorkflow: {} }, { doUpdate: {} }, { fireTimer: {} }, { resolveActivity: {} }, { initializeWorkflow: {} }];
const [told, refused, accepted, completed] = [{ respondToQuery: {} }, { updateResponse: { rejected: {} } }, { updateResponse: { accepted: {} } }, { updateResponse: { completed: {} } }];
const activity = { scheduleActivity: {} };

const steps: readonly (readonly [string, Parameters<typeof isStep>[0], Parameters<typeof isStep>[1], boolean])[] = [
  ["a question", [query], [told], false],
  ["a refused Update", [update], [refused], false],
  ["several refused Updates", [update, update], [refused, refused], false],
  ["an accepted Update that waits", [update], [accepted], true],
  ["an accepted Update that is answered", [update], [accepted, completed], true],
  ["an accepted Update beside a refused one", [update, update], [refused, accepted], true],
  ["a Timer that brings no command", [timer], [], true],
  ["a Timer beside a refused Update", [timer, update], [refused], true],
  ["an Activity's result", [resolved], [], true],
  ["the start", [begin], [activity], true],
  ["the start beside a refused Update", [begin, update], [refused], true],
  ["the end of the Run", [resolved], [{ completeWorkflowExecution: {} }], false],
  ["the failure of the Run", [resolved], [{ failWorkflowExecution: {} }], false],
  ["the cancellation of the Run", [resolved], [{ cancelWorkflowExecution: {} }], false],
  ["the change to a new Run", [resolved], [{ continueAsNewWorkflowExecution: {} }], false],
];
for (const [name, jobs, commands, expected] of steps) {
  test(`${expected ? "a mark" : "no mark"}: ${name}`, () => { assert.equal(isStep(jobs, commands), expected); });
}

const inline = (body: string): Promise<JsonValue> => programOf(new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><definitions
  xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"><process id="P" isExecutable="true"><startEvent id="S"/>${body}<endEvent id="E"/>
  <sequenceFlow id="f" sourceRef="S" targetRef="A"/><sequenceFlow id="g" sourceRef="A" targetRef="E"/></process></definitions>`));

const payload = (value: unknown) => ({ metadata: { encoding: Buffer.from("json/plain").toString("base64") }, data: Buffer.from(JSON.stringify(value)).toString("base64") });
/** The history of a chain that waits for a person, whose first Workflow Task left `commands`, and to which a Signal of nobody came then. */
async function waiting(commands: readonly Readonly<Record<string, unknown>>[]) {
  const task = (scheduledEventId: number) => [
    { eventType: "EVENT_TYPE_WORKFLOW_TASK_SCHEDULED", workflowTaskScheduledEventAttributes: { taskQueue: { name: "q" }, startToCloseTimeout: "30s", attempt: 1 } },
    { eventType: "EVENT_TYPE_WORKFLOW_TASK_STARTED", workflowTaskStartedEventAttributes: { scheduledEventId: String(scheduledEventId) } },
    { eventType: "EVENT_TYPE_WORKFLOW_TASK_COMPLETED", workflowTaskCompletedEventAttributes: { scheduledEventId: String(scheduledEventId), startedEventId: String(scheduledEventId + 1) } },
  ];
  const start = { kind: "start", program: await inline('<userTask id="A"/>'), config: { scheduling: "durable" }, population: null, start: { kind: "start", commandId: "s", instanceId: "I", variables: [] } };
  return { events: [
    { eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_STARTED", workflowExecutionStartedEventAttributes: { workflowType: { name: "runProcess" },
      taskQueue: { name: "q" }, input: { payloads: [payload(start)] }, workflowTaskTimeout: "30s", originalExecutionRunId: "r", firstExecutionRunId: "r", attempt: 1 } },
    ...task(2), ...commands,
    { eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_SIGNALED", workflowExecutionSignaledEventAttributes: { signalName: "of nobody" } },
    ...task(6 + commands.length),
  ].map((event, index) => ({ ...event, eventId: String(index + 1), eventTime: "2026-12-31T12:00:00Z" })) };
}
const marked = { eventType: "EVENT_TYPE_WORKFLOW_PROPERTIES_MODIFIED",
  workflowPropertiesModifiedEventAttributes: { workflowTaskCompletedEventId: "4", upsertedMemo: { fields: { changeMark: payload(3) } } } };

test("the installed SDK has the first step of a process chain leave one mark", async () => {
  // Without a command for it the SDK refuses the Event as one the Workflow never made.
  await replayHistory(await waiting([marked]), "W");
  await assert.rejects(replayHistory(await waiting([marked, marked]), "W"), /No command scheduled for event HistoryEvent\(id: 6, WorkflowPropertiesModified\)/u);
});

test("the release that the fixtures ship fails at the instances it names, and at no other for its marks", async () => {
  const workflowBundle = await bundleOfRelease("unreplayable-workflows");
  const history = await waiting([marked]);
  await EngineWorker.runReplayHistory({ workflowBundle }, history, "an-instance-beside");
  await assert.rejects(EngineWorker.runReplayHistory({ workflowBundle }, history, "a-silent-instance"), /Nondeterminism/u);
});
