import assert from "node:assert/strict";
import test from "node:test";

import { QueryClient, QueryObserver } from "@tanstack/react-query";
import { WorkApiErrorCodes } from "@bpmn-lean/platform-contracts";
import type { PublicTaskDetail, WorkApiErrorCode } from "@bpmn-lean/platform-contracts";

import {
  createRetainedCompletionOperation,
  resolveCompletionError,
  resolveCompletionResult,
  submitRetainedCompletionOperation,
  taskDetailCurrentness,
} from "../src/work-completion-operation.ts";
import type {
  RetainedCompletionOperation,
  WorkCompletionResolution,
} from "../src/work-completion-operation.ts";
import { WorkApiClient } from "../src/work-tasks-api.ts";

const taskId = { processInstanceId: "process-1", elementId: "Review", activation: 1 } as const;
const detail = {
  workTask: { task: { id: taskId }, claim: { actorId: "demo-user", generation: 1 } },
  form: { fields: [{
    key: "approved",
    type: "boolean",
    currentValue: { kind: "absent" },
    compatibility: "compatible",
  }] },
} as unknown as PublicTaskDetail;

test("only a later reading of the task makes an outdated one current, though it says the same", async () => {
  const client = new QueryClient();
  const queryKey = ["work", "task", "task-1", 1];
  const readings = [Promise.resolve(detail), Promise.reject<PublicTaskDetail>(new Error("503")), Promise.resolve(structuredClone(detail))];
  readings.forEach((reading) => { reading.catch(() => undefined); });
  const observer = new QueryObserver(client, { queryKey, queryFn: () => readings.shift()!, retry: false });
  const stop = observer.subscribe(() => undefined);
  try {
    await observer.refetch({ cancelRefetch: false });
    const shown = () => ({ taskId: "task-1", readAt: observer.getCurrentResult().dataUpdatedAt });
    const currentness = (outdated: Parameters<typeof taskDetailCurrentness>[1]) =>
      taskDetailCurrentness(shown(), outdated, observer.getCurrentResult().isFetching);
    assert.equal(currentness(null), "current");
    const outdated = shown();
    while (Date.now() <= outdated.readAt) await new Promise((resolve) => { setTimeout(resolve, 1); });

    const failing = client.invalidateQueries({ queryKey });
    assert.equal(currentness(outdated), "checking");
    await failing;
    assert.equal(currentness(outdated), "unconfirmed");
    await observer.refetch();
    assert.equal(currentness(outdated), "current");
    assert.equal(taskDetailCurrentness({ ...outdated, taskId: "task-2" }, outdated, false), "current");
  } finally {
    stop();
    client.clear();
  }
});

const answers = {
  invalidRequest: { status: 400, firstSubmission: "notAccepted" },
  methodNotAllowed: { status: 405, firstSubmission: "notAccepted" },
  unsupportedMediaType: { status: 415, firstSubmission: "notAccepted" },
  payloadTooLarge: { status: 413, firstSubmission: "notAccepted" },
  forbidden: { status: 403, firstSubmission: "notAccepted" },
  notFound: { status: 404, firstSubmission: "notAccepted" },
  conflict: { status: 409, firstSubmission: "notAccepted" },
  formValueIncompatible: { status: 422, firstSubmission: "notAccepted" },
  formValidationFailed: { status: 422, firstSubmission: "validationFailed" },
  workSnapshotUnavailable: { status: 503, firstSubmission: "notAccepted" },
  internalFailure: { status: 500, firstSubmission: "transportFailed" },
} as const satisfies Record<WorkApiErrorCode, Readonly<{
  status: number;
  firstSubmission: "notAccepted" | "validationFailed" | "transportFailed";
}>>;

for (const code of WorkApiErrorCodes) {
  const { status, firstSubmission } = answers[code];

  test(`${status} ${code} ends a first submission as ${firstSubmission}`, async () => {
    const { settle } = answering(errorAnswer(status, code));
    const { operation, closeDetail, view } = await settle(begin());
    assert.equal(view.kind, firstSubmission);
    assert.equal(operation === null, firstSubmission !== "transportFailed");
    assert.equal(closeDetail, false);
    if (view.kind === "notAccepted") {
      assert.equal(view.submitAgain, code === "workSnapshotUnavailable");
    }
  });

  for (const [name, uncertain] of [
    ["a lost answer", "lost"],
    ["an indeterminate result", completion(202, "indeterminate")],
  ] as const) {
    test(`${status} ${code} keeps a repeat uncertain after ${name}`, async () => {
      const { settle, sent } = answering(uncertain, errorAnswer(status, code), completion(200, "committed"));
      const first = await settle(begin());
      const repeat = await settle(requireRetained(first));
      assert.equal(repeat.view.kind, "transportFailed");
      const last = await settle(requireRetained(repeat));
      assert.equal(last.operation, null);
      assert.equal(last.closeDetail, true);
      assert.deepEqual(sent, [sent[0], sent[0], sent[0]]);
    });
  }
}

for (const [name, answer] of [
  ["whose status disagrees with its code", errorAnswer(500, "conflict")],
  ["whose code disagrees with its status", errorAnswer(409, "internalFailure")],
  ["that does not decode", { status: 409, body: "Conflict" }],
] as const) {
  test(`an answer ${name} leaves a first submission uncertain`, async () => {
    const { settle } = answering(answer);
    const { operation, view } = await settle(begin());
    assert.equal(view.kind, "transportFailed");
    assert.notEqual(operation, null);
  });
}

test("a second submission while the first is on its way shares its answer", async () => {
  const { settle, sent } = answering(errorAnswer(409, "conflict"), completion(202, "indeterminate"));
  const operation = begin();
  const [first, second] = await Promise.all([settle(operation), settle(operation)]);
  assert.deepEqual([first.view.kind, second.view.kind], ["notAccepted", "notAccepted"]);
  assert.equal(sent.length, 1);
});

type Answer = "lost" | Readonly<{ status: number; body: unknown }>;

function begin(): RetainedCompletionOperation {
  return createRetainedCompletionOperation(detail, { kind: "boolean", value: true }, () => "completion-1");
}

function requireRetained(resolution: WorkCompletionResolution): RetainedCompletionOperation {
  assert.ok(resolution.operation !== null, "the operation was released");
  return resolution.operation;
}

function completion(status: number, state: "committed" | "indeterminate"): Answer {
  return { status, body: { state, actionId: "completion-1", taskId } };
}

function errorAnswer(status: number, code: WorkApiErrorCode): Answer {
  return { status, body: { error: {
    code,
    message: `server reason for ${code}`,
    ...(code === "formValidationFailed"
      ? { issues: [{ code: "requiredFieldMissing", target: { kind: "field", key: "approved" } }] }
      : {}),
  } } };
}

function answering(...script: readonly Answer[]) {
  const pending = [...script];
  const sent: string[] = [];
  const api = new WorkApiClient("http://localhost", async (input, init) => {
    sent.push(`${String(input)} ${String(init?.body)}`);
    const answer = pending.shift();
    assert.ok(answer !== undefined, "no answer left");
    if (answer === "lost") throw new TypeError("connection lost");
    return new Response(JSON.stringify(answer.body), {
      status: answer.status,
      headers: { "content-type": "application/json" },
    });
  });
  const settle = (operation: RetainedCompletionOperation): Promise<WorkCompletionResolution> =>
    submitRetainedCompletionOperation(api, operation).then(
      (result) => resolveCompletionResult(operation, result),
      (error: unknown) => resolveCompletionError(operation, error),
    );
  return { settle, sent };
}
