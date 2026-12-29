import assert from "node:assert/strict";
import test from "node:test";

import { WorkApiErrorCodes } from "@bpmn-lean/platform-contracts";
import type { PublicTaskDetail, WorkApiErrorCode } from "@bpmn-lean/platform-contracts";

import {
  createRetainedCompletionOperation,
  outdatesTaskDetail,
  resolveCompletionError,
  resolveCompletionResult,
  submitRetainedCompletionOperation,
} from "../src/work-completion-operation.ts";
import type {
  RetainedCompletionOperation,
  WorkCompletionResolution,
} from "../src/work-completion-operation.ts";
import { rejectedCompletionMessage } from "../src/work-completion-refusal.ts";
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
  listCeilingExceeded: { status: 503, firstSubmission: "notAccepted" },
  internalFailure: { status: 500, firstSubmission: "transportFailed" },
} as const satisfies Record<WorkApiErrorCode, Readonly<{
  status: number;
  firstSubmission: "notAccepted" | "validationFailed" | "transportFailed";
}>>;

test("each refusal of the engine tells the person what became of the task and what to do, and never the engine's word for it", () => {
  const told = (engineResult: object) =>
    rejectedCompletionMessage({ state: "rejected", actionId: "a", taskId, engineResult } as Parameters<typeof rejectedCompletionMessage>[0]);
  const semantic = (outcome: string, reason?: string) => told({ kind: "semantic", outcome, ...(reason === undefined ? {} : { reason }) });
  const messages = [
    [semantic("rejected", "taskNotOpen"), /^This task is no longer open: .* Nothing you entered was taken\. Go back to the tasks/u],
    [semantic("rejected", "valueTooLarge"), /too long for the engine to store.*Shorten the longest texts/u],
    [semantic("unsupported", "instanceTooLarge"), /more data at once than the engine can take.*Shorter texts can help/u],
    [semantic("unsupported", "tooManyTimers"), /more Timers at once than the engine can keep/u],
    [semantic("rolledBack"), /a later step cannot go on with these entries.*Check your entries/u],
    [semantic("semanticFailure"), /a later step cannot go on with these entries.*Check your entries/u],
    [semantic("unsupported"), /something that the engine cannot carry out.*maintains the process model/u],
    [semantic("rejected"), /^The engine refused the completion\. Nothing was changed\./u],
  ] as const;
  for (const [message, expected] of messages) {
    assert.match(message, expected);
    assert.doesNotMatch(message, /semantic|rolledBack|unsupported|host\.|undefined/u);
  }
  assert.equal(new Set(messages.map(([message]) => message)).size, 7, "only a rolled back and a failed step read alike");
});

for (const code of WorkApiErrorCodes) {
  const { status, firstSubmission } = answers[code];

  test(`${status} ${code} ends a first submission as ${firstSubmission}`, async () => {
    const { settle } = answering(errorAnswer(status, code));
    const resolution = await settle(begin());
    const { operation, closeDetail, view } = resolution;
    assert.equal(view.kind, firstSubmission);
    assert.equal(operation === null, firstSubmission !== "transportFailed");
    assert.equal(outdatesTaskDetail(resolution), firstSubmission !== "transportFailed");
    assert.equal(closeDetail, false);
    if (view.kind === "notAccepted") {
      assert.equal(view.submitAgain, code === "workSnapshotUnavailable" || code === "listCeilingExceeded" || code === "payloadTooLarge");
      assert.equal(view.message.includes("shorten the longest texts"), code === "payloadTooLarge");
      assert.equal(view.message.includes("try again in a moment"), code === "workSnapshotUnavailable");
      assert.equal(view.message.includes(`server reason for ${code}`), code === "listCeilingExceeded");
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
      assert.equal(outdatesTaskDetail(repeat), false);
      const last = await settle(requireRetained(repeat));
      assert.equal(last.operation, null);
      assert.equal(last.closeDetail, true);
      assert.equal(outdatesTaskDetail(last), false);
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
