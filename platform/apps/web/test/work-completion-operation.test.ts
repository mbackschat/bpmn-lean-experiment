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
import { WorkApiClient, WorkApiError } from "../src/work-tasks-api.ts";

const taskId = { processInstanceId: "process-1", elementId: "Review", activation: 1 } as const;
const detail = {
  workTask: { task: { id: taskId }, claim: { actorId: "demo-user", generation: 1 } },
  form: { fields: [{
    key: "approved",
    type: "boolean",
    currentValue: { kind: "absent" },
    compatibility: "compatible",
  }], valueVersions: ["RBNvo1WzZ4oRRq0W9-hkng"] },
} as unknown as PublicTaskDetail;

const answers = {
  invalidRequest: { status: 400, firstSubmission: "notAccepted" },
  methodNotAllowed: { status: 405, firstSubmission: "notAccepted" },
  unsupportedMediaType: { status: 415, firstSubmission: "notAccepted" },
  payloadTooLarge: { status: 413, firstSubmission: "notAccepted" },
  forbidden: { status: 403, firstSubmission: "notAccepted" },
  notFound: { status: 404, firstSubmission: "notAccepted" },
  instanceDeleted: { status: 410, firstSubmission: "notAccepted" },
  conflict: { status: 409, firstSubmission: "notAccepted" },
  completionUnderway: { status: 409, firstSubmission: "notAccepted" },
  formValueIncompatible: { status: 422, firstSubmission: "notAccepted" },
  formValidationFailed: { status: 422, firstSubmission: "validationFailed" },
  workSnapshotUnavailable: { status: 503, firstSubmission: "notAccepted" },
  operatorNeeded: { status: 503, firstSubmission: "transportFailed" },
  internalFailure: { status: 500, firstSubmission: "transportFailed" },
} as const satisfies Record<WorkApiErrorCode, Readonly<{
  status: number;
  firstSubmission: "notAccepted" | "validationFailed" | "transportFailed";
}>>;

test("whoever no longer holds the task is told why that can be, and that their entries are still there", () => {
  const operation = createRetainedCompletionOperation(detail, { kind: "boolean", value: true }, () => "completion-1");
  for (const [status, code] of [[404, "notFound"], [409, "conflict"]] as const) {
    const { view } = resolveCompletionError(operation, new WorkApiError(status, code, "private"));
    assert.deepEqual(view, { kind: "notAccepted", submitAgain: false,
      message: "Completion was not accepted because the task claim is no longer current. The task may be done, or an operator may have freed it. What you entered is still on this page." });
  }
});

test("whoever completes a task again while an earlier completion is on its way is told of that one, and not that they lost the task", () => {
  const entered = createRetainedCompletionOperation(detail, { kind: "boolean", value: true }, () => "completion-2");
  const underway = new WorkApiError(409, "completionUnderway", "private");
  const { operation, view } = resolveCompletionError(entered, underway);
  assert.ok(operation === null && view.kind === "notAccepted" && view.submitAgain, "the form stays usable with its entries");
  assert.match(view.message, /^An earlier completion of this task is on its way, .*Nothing of this one was sent, and what you entered is still on this page\. .*leaves the list.*Action history/u);
  assert.doesNotMatch(view.message, /no longer current|private/u);
  const repeated = resolveCompletionError({ ...entered, submittedBefore: true }, underway);
  assert.deepEqual([repeated.operation?.actionId, repeated.view.kind], ["completion-2", "transportFailed"], "a repeat may itself be the earlier one");
});

test("each refusal of the engine tells the person what became of the task and what to do, and never the engine's word for it", () => {
  const told = (engineResult: object) =>
    rejectedCompletionMessage({ state: "rejected", actionId: "7f3a", taskId, engineResult } as Parameters<typeof rejectedCompletionMessage>[0]);
  const semantic = (outcome: string, reason?: string) => told({ kind: "semantic", outcome, ...(reason === undefined ? {} : { reason }) });
  assert.match(told({ kind: "processClosed" }), /^This task is over: its Process instance ended, was cancelled or was stopped\. Your completion was not taken\..*ask an operator if the work is still needed/u);
  const messages = [
    [semantic("rejected", "taskNotOpen"), /^This task is no longer open: .* Nothing you entered was taken\. Copy what you want to keep, then go back to the tasks/u],
    [semantic("rejected", "valueTooLarge"), /too long for the engine to store.*Shorten the longest texts/u],
    [semantic("unsupported", "resultNotStorable"), /a later step computes something from the instance's data that the engine cannot compute or store.*Shorter texts or smaller numbers can help/u],
    [semantic("unsupported", "tooMuchData"), /more data at once than the engine can take.*Shorter texts can help/u],
    [semantic("rejected", "tooMuchForScript"), /leads to a Script that names more text than the engine hands to a script \(64 KiB\).*Shorter texts can help.*this, globalThis, eval, Function, constructor or \\u counts as naming every variable, also in a comment/u],
    [semantic("unsupported", "tooManySteps"), /more steps at once than the engine can take, as in a loop that does not end, or would pass long business keys to many called Processes.*Check your entries.*shorten a business key/u],
    [semantic("unsupported", "tooManyTimers"), /more Timers at once than the engine can keep/u],
    [semantic("unsupported", "keyMissing"), /and that value is missing\. Nothing was changed, and the task stays open\. If the task asks for the value, enter it/u],
    [semantic("unsupported", "keyEmpty"), /and that value is empty\./u],
    [semantic("unsupported", "keyNotText"), /and that value is not a text, but for example a number\./u],
    [semantic("rolledBack"), /because an output of the task itself or a later step failed.*Check your entries, since the failure may depend on them/u],
    [semantic("semanticFailure"), /because an output of the task itself or a later step failed.*Check your entries, since the failure may depend on them/u],
    [semantic("unsupported"), /something that the engine cannot carry out/u],
    [semantic("rejected"), /^The engine refused the completion\. Nothing was changed\./u],
    [semantic("rolledBack", "endsWithOutputs"), /would end at a step that has output parameters.*Check your entries first: where the Process chooses its way by them, others may lead past that step\. If they are right as they are, completing the task again gives the same\. An operator can then only cancel the Process instance/u],
  ] as const;
  for (const [message, expected] of messages) {
    assert.match(message, expected);
    assert.doesNotMatch(message, /semantic|rolledBack|unsupported|host\.|undefined/u);
    assert.equal(message.includes("tell whoever"), message.includes("Name action 7f3a to them"), "whoever is told needs what the log names it by");
  }
  assert.equal(new Set(messages.map(([message]) => message)).size, 14, "only a rolled back and a failed step read alike");
  assert.doesNotMatch(semantic("unsupported", "tooManySteps"), /horter texts/u, "of the texts only a business key counts there");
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
      assert.equal(view.submitAgain, ["workSnapshotUnavailable", "payloadTooLarge", "completionUnderway"].includes(code));
      assert.equal(view.message.includes("shorten your longest texts"), code === "payloadTooLarge");
      assert.equal(view.message.includes("Once it can be read again, complete it again."), code === "workSnapshotUnavailable");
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
      assert.deepEqual(repeat.view, { kind: "transportFailed" });
      assert.equal(outdatesTaskDetail(repeat), false);
      const last = await settle(requireRetained(repeat));
      assert.equal(last.operation, null);
      assert.equal(last.closeDetail, true);
      assert.equal(outdatesTaskDetail(last), false);
      assert.deepEqual(sent, [sent[0], sent[0], sent[0]]);
    });
  }
}

test("whoever completes a task that cannot be read is told that their entries stay, and the same press then completes it", async () => {
  const { settle, sent } = answering(errorAnswer(503, "workSnapshotUnavailable"), completion(200, "committed"));
  const { operation, view } = await settle(begin());
  assert.equal(operation, null, "nothing of the first press is left that had to be resolved first");
  assert.deepEqual(view, { kind: "notAccepted", submitAgain: true,
    message: "Completion was not accepted because this task cannot be read at the moment. Nothing was sent, and what you entered is still on this page. Once it can be read again, complete it again." });
  assert.equal((await settle(begin())).closeDetail, true);
  assert.deepEqual(sent, [sent[0], sent[0]]);

  const empty = createRetainedCompletionOperation({ ...detail, form: null }, { kind: "none" }, () => "completion-1");
  const unread = resolveCompletionError(empty, new WorkApiError(503, "workSnapshotUnavailable", "private")).view;
  assert.ok(unread.kind === "notAccepted");
  assert.match(unread.message, /Nothing was sent\. Once it can be read again, complete it again\.$/u);
});

test("entries of a form that no request can carry are told by how many characters they are too long", async () => {
  const { settle } = answering(errorAnswer(413, "payloadTooLarge"));
  const form = { schemaVersion: "bpmn-lean-structured-task-form/v1", valueVersions: [] };
  const fields = Object.fromEntries(Array.from({ length: 17 }, (_, index) => [`text${String(index)}`, "a".repeat(8_192)]));
  const { view } = await settle(createRetainedCompletionOperation({ ...detail, form } as unknown as PublicTaskDetail, { resolutionActionId: "done", fields }, () => "action"));
  assert.ok(view.kind === "notAccepted");
  assert.match(view.message, /too long altogether, by about 73,9[0-9][0-9] characters\. Nothing was sent: shorten your longest texts/u);
});

const stopped = { status: 422, body: { error: { code: "formValidationFailed", message: "changed", issues: [{ code: "currentValueChanged", target: { kind: "field", key: "approved" } }] } } } as const;

test("a repeat of a submission that never arrived is released where a value was changed meanwhile, and says that the first one may still come", async () => {
  const { settle, sent } = answering("lost", "lost", stopped);
  const first = await settle(begin());
  const released = await settle(requireRetained(await settle(requireRetained(first))));
  assert.deepEqual([released.operation, released.closeDetail, released.earlierMayComplete], [null, false, true]);
  assert.ok(released.view.kind === "validationFailed" && released.view.issues[0]?.code === "currentValueChanged");
  assert.equal(outdatesTaskDetail(released), true, "the values of the form are read again");
  assert.deepEqual(sent, [sent[0], sent[0], sent[0]]);
});

test("a first submission that is stopped leaves nothing on its way", async () => {
  const { settle } = answering(stopped);
  const resolution = await settle(begin());
  assert.deepEqual([resolution.operation, resolution.earlierMayComplete], [null, undefined]);
});

test("a repeat is kept where the server held the action, or where a value is wrong as well", async () => {
  const mixed = { status: 422, body: { error: { ...stopped.body.error, issues: [...stopped.body.error.issues, { code: "requiredFieldMissing", target: { kind: "field", key: "approved" } }] } } };
  for (const [uncertain, answer] of [[completion(202, "indeterminate"), stopped], ["lost", mixed]] as const) {
    const { settle } = answering(uncertain, "lost", answer);
    const repeat = await settle(requireRetained(await settle(begin())));
    const kept = await settle(requireRetained(repeat));
    assert.equal(kept.view.kind, "transportFailed");
    assert.notEqual(kept.operation, null);
  }
});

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

test("a completion tells which values its form showed", async () => {
  const { settle, sent } = answering(completion(200, "committed"));
  await settle(begin());
  assert.match(sent[0]!, /"shownVersions":\["RBNvo1WzZ4oRRq0W9-hkng"\]/u);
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
