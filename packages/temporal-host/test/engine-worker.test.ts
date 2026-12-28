/**
 * That the SDK still builds a Workflow through the method the engine's Worker overrides (`engine-worker.ts`). The method is
 * protected and no part of the SDK's published interface, so the type checker is no guard of who calls it and when: here a
 * replay Worker of the installed SDK reads a history, which needs no server, and the admission's own thread answers.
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

type Built = (activation: unknown, init: { readonly arguments: readonly { readonly data: Uint8Array }[] }, codec: unknown) => Promise<unknown>;

/** The arguments the SDK built the Workflow with, `null` when it built it past the overridden method. */
async function builtWith(type: string, args: readonly unknown[]): Promise<readonly unknown[] | null> {
  let seen: readonly unknown[] | null = null;
  // The declaration keeps the method protected, and the class passes its replays through this very prototype chain.
  class Seen extends EngineWorker {}
  const inherited = (EngineWorker.prototype as unknown as { createWorkflow: Built }).createWorkflow;
  Object.defineProperty(Seen.prototype, "createWorkflow", { async value(...[activation, init, codec]: Parameters<Built>) {
    const built = await inherited.call(this, activation, init, codec);
    seen = init.arguments.map(({ data }) => JSON.parse(Buffer.from(data).toString()) as unknown);
    return built;
  } });
  await Seen.runReplayHistory({ workflowBundle }, closedRun(type, args), "W");
  return seen;
}

test("the installed SDK builds a process Workflow with the Run's argument and the verdict, and with nothing else that was sent", async () => {
  assert.equal(typeof (Worker.prototype as unknown as Record<string, unknown>)["createWorkflow"], "function");
  const started = { kind: "start", program: admitted };
  assert.deepEqual(await builtWith("runProcess", [started]), [started, { refused: null }]);
  assert.deepEqual(await builtWith("runProcess", [started, { refused: "sent by a caller" }, 3]), [started, { refused: null }]);
  const refusedStart = { kind: "start", program: refused };
  assert.deepEqual(await builtWith("runProcess", [refusedStart]), [refusedStart, { refused: "work.call.calledProcessMissing" }]);
});

test("any other Workflow keeps what it was sent", async () => {
  assert.deepEqual(await builtWith("other", [{ program: refused }, 2]), [{ program: refused }, 2]);
});
