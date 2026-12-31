/**
 * That the SDK still builds a Workflow through the method the engine's Worker overrides (`engine-worker.ts`). The method is
 * protected and no part of the SDK's published interface, so the type checker is no guard of who calls it and when: here a
 * replay Worker of the installed SDK reads a history, which needs no server, and the admission's own process answers.
 */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { DefaultLogger, Worker, bundleWorkflowCode } from "@temporalio/worker";

import type { JsonValue } from "../src/port.ts";
import { programOf } from "./fixtures/programs.ts";

const { EngineWorker } = await import(new URL("../dist/engine-worker.js", import.meta.url).href) as typeof import("../src/engine-worker.ts");

const inline = (body: string): Promise<JsonValue> => programOf(new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><definitions
  xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"><process id="P" isExecutable="true"><startEvent id="S"/>${body}<endEvent id="E"/>
  <sequenceFlow id="f" sourceRef="S" targetRef="A"/><sequenceFlow id="g" sourceRef="A" targetRef="E"/></process></definitions>`));
const admitted = await inline('<userTask id="A"/>');
/** Admission refuses a Call nothing carries. */
const refused = await inline('<callActivity id="A" calledElement="Nowhere"/>');

const written = (value: unknown) => ({ metadata: { encoding: Buffer.from("json/plain").toString("base64") }, data: Buffer.from(JSON.stringify(value)).toString("base64") });
/** The history of a Run of `type` that took `args` and ended in its first Workflow Task. */
const closedRun = (type: string, args: readonly unknown[]) => ({ events: [
  { eventId: "1", eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_STARTED", workflowExecutionStartedEventAttributes: { workflowType: { name: type },
    taskQueue: { name: "q" }, input: { payloads: args.map(written) }, workflowTaskTimeout: "30s", originalExecutionRunId: "r", firstExecutionRunId: "r", attempt: 1 } },
  { eventId: "2", eventType: "EVENT_TYPE_WORKFLOW_TASK_SCHEDULED", workflowTaskScheduledEventAttributes: { taskQueue: { name: "q" }, startToCloseTimeout: "30s", attempt: 1 } },
  { eventId: "3", eventType: "EVENT_TYPE_WORKFLOW_TASK_STARTED", workflowTaskStartedEventAttributes: { scheduledEventId: "2" } },
  { eventId: "4", eventType: "EVENT_TYPE_WORKFLOW_TASK_COMPLETED", workflowTaskCompletedEventAttributes: { scheduledEventId: "2", startedEventId: "3" } },
  { eventId: "5", eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_COMPLETED", workflowExecutionCompletedEventAttributes: { workflowTaskCompletedEventId: "4" } },
].map((event) => ({ ...event, eventTime: "2026-12-28T12:00:00Z" })) });

const workflowBundle = await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("fixtures/verdict-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR") });

/** Replays a Run of `type` that was sent `sent`; its Workflow checks that it is given `beside` after the first argument, and fails the replay otherwise. */
const replayed = (type: string, sent: readonly [object, ...unknown[]], beside: readonly unknown[]): Promise<void> => {
  const [first, ...more] = sent;
  return EngineWorker.runReplayHistory({ workflowBundle }, closedRun(type, [{ ...first, expected: beside }, ...more]), "W");
};

test("the installed SDK gives a process Workflow the Run's argument and the verdict, and nothing else that was sent", async () => {
  assert.equal(typeof (Worker.prototype as unknown as Record<string, unknown>)["createWorkflow"], "function");
  const started = { kind: "start", program: admitted };
  await replayed("runProcess", [started], [{ refused: null }]);
  await replayed("runProcess", [started, { refused: "sent by a caller" }, 3], [{ refused: null }]);
  await replayed("runProcess", [{ kind: "start", program: refused }], [{ refused: "work.call.calledProcessMissing" }]);
  await assert.rejects(replayed("runProcess", [started], []), "the Workflow's own look decides");
});

test("any other Workflow keeps what it was sent", async () => {
  await replayed("other", [{ program: refused }, 2], [2]);
});
