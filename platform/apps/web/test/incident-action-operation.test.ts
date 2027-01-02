import assert from "node:assert/strict";
import test from "node:test";

import {
  IncidentActionApiErrorCodes,
} from "@bpmn-lean/platform-contracts";
import type {
  IncidentActionApiErrorCode,
  IncidentActionRequest,
  IncidentActionResult,
  PublicIncident,
} from "@bpmn-lean/platform-contracts";

import {
  IncidentActionOperation,
  IncidentActionView,
  auditedIncidentOutcomeLabel,
  rejectedIncidentActionMessage,
  endedIncidentActionNotices,
  incidentActionView,
  openIncidentActionMessage,
  refusedIncidentActionMessage,
  retainedIncidentActionLabel,
  rootProcessOverMessage,
  unknownIncidentActionMessage,
} from "../src/incident-action-operation.ts";
import { IncidentOperationsApiClient, IncidentOperationsApiError } from "../src/incident-operations-api.ts";
import { loadPart } from "./page-part.ts";

const { incidentHistoryRow } = await loadPart<Pick<typeof import("../src/action-history-stream.tsx"), "incidentHistoryRow">>("action-history-stream.tsx");

test("an action on a step whose instance was over tells how it ended, and of one that stopped without an end that it stopped", () => {
  assert.equal(rootProcessOverMessage("completed"), "Rejected, no longer current. The root Process is completed.");
  assert.equal(rootProcessOverMessage(null), "Rejected, no longer current. The root Process has stopped.");
});

const incidentId = {
  effectId: {
    processInstanceId: "process-1",
    elementId: "ServiceTask_Fail",
    activation: 1,
  },
  generation: 1,
} as const;

const cancel = {
  kind: "cancelIncidentProcess",
  processInstanceId: "process-1",
  incidentId,
} as const satisfies IncidentActionRequest;

test("retains one exact confirmed Cancel action across transport failure and indeterminate retry", async () => {
  const requests: Array<Readonly<{ actionId: string; body: string }>> = [];
  let call = 0;
  const operation = new IncidentActionOperation({
    async submitAction(actionId, request) {
      requests.push({ actionId, body: JSON.stringify(request) });
      call += 1;
      if (call === 1) throw new TypeError("network unavailable");
      return {
        state: "indeterminate",
        actionId,
        interaction: structuredClone(request),
      };
    },
  });

  operation.begin("cancel-action-1", cancel);
  await assert.rejects(operation.submit(), /network unavailable/u);
  assert.equal(operation.hasRetainedAction, true);
  assert.deepEqual(await operation.submit(), {
    state: "indeterminate",
    actionId: "cancel-action-1",
    interaction: cancel,
  });
  assert.equal(operation.hasRetainedAction, true);
  assert.deepEqual(requests, [
    { actionId: "cancel-action-1", body: JSON.stringify(cancel) },
    { actionId: "cancel-action-1", body: JSON.stringify(cancel) },
  ]);
});

test("clears only terminal actions and never presents processClosed rejection as current or successful", async () => {
  const rejected = {
    state: "rejected",
    actionId: "cancel-action-1",
    interaction: cancel,
    engineResult: { kind: "processClosed", status: "cancelled" },
  } as const satisfies IncidentActionResult;
  const operation = new IncidentActionOperation({
    async submitAction() {
      return rejected;
    },
  });

  operation.begin(rejected.actionId, cancel);
  assert.deepEqual(await operation.submit(), rejected);
  assert.equal(operation.hasRetainedAction, false);
  assert.equal(incidentActionView(rejected, true), IncidentActionView.RejectedNoLongerCurrent);
});

test("whoever cancelled by an incident that was over is told that nothing was cancelled and what cancels the instance", () => {
  const way = "Cancel Process on the page of the instance cancels it.";
  assert.equal(rejectedIncidentActionMessage("cancelIncidentProcess", { kind: "semantic", outcome: "rejected" }),
    `Cancel Process cancelled nothing. This failure of the step had ended in another way by then, as by a Retry, and the Process instance runs on. ${way}`);
  assert.equal(rejectedIncidentActionMessage("cancelIncidentProcess", { kind: "semantic", outcome: "unsupported" }), "Cancel Process rejected with unsupported.");
  assert.equal(rejectedIncidentActionMessage("retryIncident", { kind: "semantic", outcome: "rejected" }), "Retry rejected with rejected.");
  const inHistory = `It cancelled nothing, mostly because the step's failure had ended in another way by then, as by a Retry. If the instance still runs, ${way}`;
  assert.equal(auditedIncidentOutcomeLabel({ actionKind: "cancelIncidentProcess", outcome: "rejected" }), `rejected. ${inHistory}`);
  const event = { actionKind: "cancelIncidentProcess", outcome: "rejected" } as unknown as Parameters<typeof incidentHistoryRow>[0];
  assert.equal(incidentHistoryRow(event).outcome, `Not applied. ${inHistory}`);
});

test("an action whose outcome nobody can tell any more ends as neither rejected nor successful, and leaves room for another", async () => {
  const unknown = { state: "outcomeUnknown", actionId: "repair-2", interaction: { kind: "retryIncident", incidentId: { ...incidentId, generation: 2 } } } as const;
  const operation = new IncidentActionOperation({ submitAction: async () => unknown });
  operation.begin(unknown.actionId, unknown.interaction);
  assert.deepEqual(await operation.submit(), unknown);
  assert.equal(operation.hasRetainedAction, false);
  assert.deepEqual([true, false].map((published) => incidentActionView(unknown, published)),
    [IncidentActionView.OutcomeUnknown, IncidentActionView.OutcomeUnknownNoLongerCurrent]);
  assert.equal(
    unknownIncidentActionMessage(unknown),
    "The outcome of Retry action repair-2 on generation 2 is unknown. The engine's answer was lost and is no longer held, so the action may have taken effect. Look at the step's current state.",
  );
  assert.equal(
    auditedIncidentOutcomeLabel({ actionKind: "retryIncident", outcome: "outcomeUnknown" }),
    "outcomeUnknown. The engine's answer was lost and is no longer held, so the action may have taken effect. Look at the step's current state.",
  );
  assert.equal(auditedIncidentOutcomeLabel({ actionKind: "retryIncident", outcome: "rejected" }), "rejected");
});

test("names exact resubmission from the retained interaction rather than semantic Retry availability", () => {
  assert.equal(retainedIncidentActionLabel("retryIncident"), "Submit Retry again");
  assert.equal(
    retainedIncidentActionLabel("cancelIncidentProcess"),
    "Submit Cancel Process again",
  );
});

const answers = {
  invalidRequest: { status: 400, firstSubmission: "refused" },
  methodNotAllowed: { status: 405, firstSubmission: "refused" },
  unsupportedMediaType: { status: 415, firstSubmission: "refused" },
  payloadTooLarge: { status: 413, firstSubmission: "refused" },
  conflict: { status: 409, firstSubmission: "refused" },
  cancelUnderway: { status: 409, firstSubmission: "refused" },
  forbidden: { status: 403, firstSubmission: "refused" },
  notFound: { status: 404, firstSubmission: "refused" },
  instanceDeleted: { status: 410, firstSubmission: "refused" },
  incidentSnapshotUnavailable: { status: 503, firstSubmission: "refused" },
  internalFailure: { status: 500, firstSubmission: "uncertain" },
} as const satisfies Record<
  IncidentActionApiErrorCode,
  Readonly<{ status: number; firstSubmission: "refused" | "uncertain" }>
>;

for (const code of IncidentActionApiErrorCodes) {
  const { status, firstSubmission } = answers[code];

  test(`${status} ${code} leaves a first submission ${firstSubmission}`, async () => {
    const { operation } = answering(errorAnswer(status, code));
    operation.begin("action-1", cancel);
    if (firstSubmission === "refused") {
      assert.deepEqual(await operation.submit(), {
        state: "refused",
        actionId: "action-1",
        interaction: cancel,
        code,
        reason: serverReason(code),
      });
      assert.equal(operation.hasRetainedAction, false);
    } else {
      await assert.rejects(operation.submit(), { message: serverReason(code) });
      assert.equal(operation.hasRetainedAction, true);
    }
  });

  test(`${status} ${code} leaves a repeat uncertain after a lost answer`, async () => {
    const { operation, sent } = answering("lost", errorAnswer(status, code), committed("action-1"));
    operation.begin("action-1", cancel);
    await assert.rejects(operation.submit(), /connection lost/u);
    await assert.rejects(operation.submit(), { message: serverReason(code) });
    assert.equal(operation.hasRetainedAction, true);
    assert.equal((await operation.submit()).state, "committed");
    assert.equal(operation.hasRetainedAction, false);
    assert.deepEqual(sent, Array(3).fill({ actionId: "action-1", body: JSON.stringify(cancel) }));
  });
}

test("409 conflict leaves a repeat uncertain after an indeterminate result", async () => {
  const { operation } = answering(
    { status: 202, body: { state: "indeterminate", actionId: "action-1", interaction: cancel } },
    errorAnswer(409, "conflict"),
  );
  operation.begin("action-1", cancel);
  assert.equal((await operation.submit()).state, "indeterminate");
  await assert.rejects(operation.submit(), { message: serverReason("conflict") });
  assert.equal(operation.hasRetainedAction, true);
});

for (const [name, answer] of [
  ["whose status disagrees with its code", errorAnswer(500, "conflict")],
  ["with a code of another route", errorAnswer(503, "workSnapshotUnavailable")],
  ["that does not decode", { status: 409, body: "Conflict" }],
  ["that belongs to another action", committed("action-2")],
] as const) {
  test(`an answer ${name} leaves a first submission uncertain`, async () => {
    const { operation } = answering(answer);
    operation.begin("action-1", cancel);
    await assert.rejects(operation.submit(), { name: "IncidentOperationsProtocolError" });
    assert.equal(operation.hasRetainedAction, true);
  });
}

test("an action begun after a refusal is a first submission of its own", async () => {
  const { operation, sent } = answering(errorAnswer(409, "conflict"), errorAnswer(409, "conflict"));
  for (const actionId of ["action-1", "action-2"]) {
    operation.begin(actionId, cancel);
    assert.equal((await operation.submit()).state, "refused");
  }
  assert.deepEqual(sent.map(({ actionId }) => actionId), ["action-1", "action-2"]);
});

test("a second submission while the first is on its way shares its answer", async () => {
  const { operation, sent } = answering(
    errorAnswer(409, "conflict"),
    { status: 202, body: { state: "indeterminate", actionId: "action-1", interaction: cancel } },
  );
  operation.begin("action-1", cancel);
  const [first, second] = await Promise.all([operation.submit(), operation.submit()]);
  assert.deepEqual([first.state, second.state], ["refused", "refused"]);
  assert.equal(sent.length, 1);
  assert.equal(operation.hasRetainedAction, false);
});

test("an ended action is told before the incident has been read afresh", async () => {
  const incident = { incident: { id: incidentId } } as unknown as PublicIncident;
  const { promise, resolve } = Promise.withResolvers<PublicIncident>();
  let reads = 0;
  const notices = endedIncidentActionNotices(
    "Retry was refused.",
    () => { reads += 1; return promise; },
  );
  assert.deepEqual((await notices.next()).value, {
    message: "Retry was refused. Checking whether this incident is still current.",
    currentness: "checking",
  });
  assert.equal(reads, 0);
  const read = notices.next();
  resolve(incident);
  assert.deepEqual((await read).value, {
    message: "Retry was refused. This incident is still current.",
    currentness: "current",
    incident,
  });
  assert.equal((await notices.next()).done, true);

  const unread = endedIncidentActionNotices("Retry was refused.", async () => { throw new Error("gone"); });
  await unread.next();
  assert.deepEqual((await unread.next()).value, {
    message: "Retry was refused. The current incident could not be confirmed. gone",
    currentness: "unavailable",
  });
});

test("an action whose generation is over is told so, and that a later failure is an incident of its own", async () => {
  const notices = endedIncidentActionNotices("Retry rejected with rejected.", async () => {
    throw new IncidentOperationsApiError(404, "notFound", "The current incident was not found.");
  });
  await notices.next();
  assert.deepEqual((await notices.next()).value, {
    message: "Retry rejected with rejected. This incident is no longer current. If the step failed again, that failure is a new incident with a higher generation.",
    currentness: "over",
  });
  assert.equal((await notices.next()).done, true);
});

test("a refusal says that nothing was sent, why, and what the operator can do", () => {
  const message = (code: IncidentActionApiErrorCode) => refusedIncidentActionMessage({
    state: "refused",
    actionId: "action-1",
    interaction: cancel,
    code,
    reason: "The server's reason.",
  });
  assert.equal(
    message("conflict"),
    "Cancel Process was refused, and this submission sent nothing to the Process. The server's reason. The incident may have changed: check its current details before you choose an action again.",
  );
  assert.equal(
    message("cancelUnderway"),
    "Cancel Process was refused, and this submission sent nothing to the Process. The server's reason. The Audit tab shows how the cancellation stands. Once it has its end, and the instance still runs, you can give the action again.",
  );
  assert.equal(
    message("forbidden"),
    "Cancel Process was refused, and this submission sent nothing to the Process. The server's reason. Ask someone who may operate this incident.",
  );
  assert.equal(
    message("incidentSnapshotUnavailable"),
    "Cancel Process was refused, and this submission sent nothing to the Process. The server's reason.",
  );
  assert.equal(
    message("invalidRequest"),
    "Cancel Process was refused, and this submission sent nothing to the Process. The server's reason. Reload the page before you choose an action again.",
  );
});

type Answer = "lost" | Readonly<{ status: number; body: unknown }>;

function errorAnswer(status: number, code: string): Answer {
  return { status, body: { error: { code, message: serverReason(code) } } };
}

function serverReason(code: string): string {
  return `server reason for ${code}`;
}

function committed(actionId: string): Answer {
  return { status: 200, body: { state: "committed", actionId, interaction: cancel } };
}

function answering(...script: readonly Answer[]) {
  const pending = [...script];
  const sent: Array<Readonly<{ actionId: string; body: string }>> = [];
  const operation = new IncidentActionOperation(
    new IncidentOperationsApiClient("http://localhost", async (input, init) => {
      const path = new URL(String(input)).pathname;
      sent.push({
        actionId: decodeURIComponent(path.slice(path.lastIndexOf("/") + 1)),
        body: String(init?.body),
      });
      const answer = pending.shift();
      assert.ok(answer !== undefined, "no answer left");
      if (answer === "lost") throw new TypeError("connection lost");
      return new Response(JSON.stringify(answer.body), {
        status: answer.status,
        headers: { "content-type": "application/json" },
      });
    }),
  );
  return { operation, sent };
}

test("whoever waits for an undecided action learns that the platform sends it, what may go first, and that a cancellation does not wait for it", () => {
  const sent = "The action is recorded, and if nothing stands in its way, the platform goes on sending it by itself, at the latest after a start at which the engine answers.";
  const beside = "Other Retries and permissions for this Process instance may go first. Cancel Process on the page of the instance does not wait for it.";
  assert.equal(openIncidentActionMessage("retryIncident"), `Retry outcome is indeterminate. ${sent} ${beside} Submit the exact action again to ask how it stands.`);
  assert.equal(openIncidentActionMessage("cancelIncidentProcess"), `Cancel Process outcome is indeterminate. ${sent} Submit the exact action again to ask how it stands.`);
});
