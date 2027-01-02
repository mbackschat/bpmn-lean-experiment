/** The cancellation of an instance on its page: when it is offered, what is told of each answer, and how the audits name it. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type {
  CurrentCommittedExecution,
  IncidentActionResult,
  IncidentAuditEvent,
} from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import {
  IncidentActionOperation,
  auditedIncidentActionLabel,
  auditedIncidentOutcomeLabel,
  auditedSubjectLabel,
} from "../src/incident-action-operation.ts";
import { IncidentOperationsApiError } from "../src/incident-operations-api.ts";
import { awaitedEndRereadDelay, isCancellable, noticeBeside, submitCancellation } from "../src/instance-cancellation.ts";
import type { InstanceCancellationNotice } from "../src/instance-cancellation.ts";
import type { InstanceCancellation } from "../src/use-instance-cancellation.ts";

const interaction = { kind: "cancelInstance", processInstanceId: "order-1" } as const;
const answered = (rest: object) => ({ actionId: "cancel", interaction, ...rest }) as IncidentActionResult;
const executionOf = (status: string, stopped?: string) =>
  ({ revision: 3, state: { status }, ...(stopped === undefined ? {} : { stopped }) }) as unknown as CurrentCommittedExecution;
const running = executionOf("running");
const page = await loadPage();

test("a cancellation is offered while the instance runs, and not once it has ended, stopped or been released", () => {
  assert.match(offered(running), />Cancel Process<\/button>/u);
  for (const over of [...["completed", "cancelled", "failed", "terminated"].map((status) => executionOf(status)),
    executionOf("running", "stoppedByEngine"), executionOf("running", "endedOutsideEngine"), executionOf("running", "stoppedUnknown"), { ...running, released: true } as const]) {
    assert.equal(isCancellable(over), false);
    assert.equal(offered(over), "");
  }
});

test("the way to send the instance a Message stands while it may wait for one, and goes with its end", () => {
  const way = (current: CurrentCommittedExecution | null, over: Partial<InstanceCancellation> = {}, released = false) =>
    renderToStaticMarkup(createElement(page.SendMessageToInstance, { cancellation: cancellationOf(over), current, released, onSendMessage: () => undefined }));
  for (const current of [running, null]) assert.match(way(current), />Send a Message<\/button>$/u);
  assert.equal(way(executionOf("completed")), "");
  assert.equal(way(running, { notice: { message: "Told.", tone: "status", resubmit: false, end: "known" } }), "");
  assert.equal(way(running, {}, true), "");
});

test("an instance whose page cannot be read is cancelled all the same, and the person is told that its state is not known", () => {
  assert.match(offered(null), /^<button(?![^>]* disabled=)[^>]*>Cancel Process<\/button>$/u);
  assert.match(noteOf(null), /^<p[^>]*>Whether this instance still runs is not known here\. You can cancel it all the same: if it is over already, nothing changes and you are told so\.<\/p>$/u);
  assert.equal(noteOf(running), "");
});

test("an instance known to be over offers no cancellation though its page cannot be read, and nothing says that it could be cancelled", () => {
  const notice = { message: "Told.", tone: "status", resubmit: false, end: "known" } as const;
  assert.equal(offered(null, { notice }), "");
  assert.equal(noteOf(null, { notice }), "");
  for (const current of [null, running]) {
    assert.equal(offered(current, {}, true), "", "an operator released it, so the platform follows it no more");
    assert.equal(noteOf(current, {}, true), "");
  }
  assert.equal(noteOf(null, { notice: { ...notice, resubmit: true, end: "open" } }), "", "the open cancellation already says that the end is not known");
});

test("a known end offers no second cancellation though the page still shows an older status, and an uncertain one closes the button", () => {
  const notice = { message: "Told.", tone: "status", resubmit: false, end: "open" } as const;
  assert.equal(offered(running, { notice: { ...notice, end: "known" } }), "");
  assert.match(offered(running, { notice }), /<button(?![^>]* disabled=)[^>]*>Cancel Process</u);
  for (const closed of [{ notice: { ...notice, resubmit: true } }, { notice, busy: true }]) {
    assert.match(offered(running, closed), /<button[^>]* disabled=""[^>]*>Cancel Process</u);
  }
  assert.match(told({ notice: { ...notice, resubmit: true } }), /role="status"[^>]*>Told\.<\/p>.*>Ask again how the cancellation stands<\/button>/u);
  assert.match(told({ notice: { ...notice, tone: "error" } }), /role="alert"/u);
  assert.doesNotMatch(told({ notice }), /<button/u);
});

test("each answer is told for what it proves", async () => {
  const closed = (status: string) => async () => answered({ state: "rejected", engineResult: { kind: "processClosed", status } });
  const refusal = (status: number, code: IncidentOperationsApiError["code"]) => async () => { throw new IncidentOperationsApiError(status, code, "The incident text of the server."); };
  const ends: readonly (readonly [answer: () => Promise<IncidentActionResult>, tone: InstanceCancellationNotice["tone"], end: InstanceCancellationNotice["end"], message: string])[] = [
    [async () => answered({ state: "committed" }), "success", "known", "The instance is cancelled."],
    [closed("cancelled"), "status", "known", "The instance was already cancelled by another request."],
    ...["completed", "failed", "terminated"].map((status) =>
      [closed(status), "status", "known", `The instance had already ended: ${status}.`] as const),
    [async () => answered({ state: "rejected", engineResult: { kind: "processStopped" } }), "status", "known", "The instance had already stopped."],
    [refusal(409, "conflict"), "status", "known", "The instance is over."],
    [refusal(410, "instanceDeleted"), "status", "known", "The instance is over."],
    [refusal(404, "notFound"), "error", "none",
      "Nothing was cancelled: this platform does not know the instance. Its database may have been put back to an older state since this page was opened. Search for the instance again."],
    [refusal(403, "forbidden"), "error", "none",
      "The cancellation was refused, and this submission sent nothing to the Process. You may not cancel this instance. Ask someone who may operate it."],
    [refusal(400, "invalidRequest"), "error", "none",
      "The cancellation was refused, and this submission sent nothing to the Process. Reload the page before you cancel again."],
    [async () => answered({ state: "rejected", engineResult: { kind: "tooManyOpenSteps" } }), "error", "none",
      "Too many steps are open to end the instance at once. Nothing was changed. Complete some of them, then cancel again."],
    [async () => answered({ state: "rejected", engineResult: { kind: "semantic", outcome: "rejected" } }), "error", "none",
      "The engine refused to cancel the instance. Nothing was changed."],
    [async () => answered({ state: "outcomeUnknown" }), "status", "open",
      "The outcome of Cancel Process action cancel on instance order-1 is unknown. The engine's answer was lost and is no longer held, so the action may have taken effect. Look at the instance's current status."],
  ];
  for (const [answer, tone, end, message] of ends) {
    const operation = new IncidentActionOperation({ submitAction: answer });
    operation.begin("cancel", interaction);
    const told = await submitCancellation(operation);
    assert.deepEqual(told, { message, tone, resubmit: false, end });
    assert.doesNotMatch(told.message, /incident/iu);
    assert.equal(operation.hasRetainedAction, false, message);
  }
});

test("a cancellation whose first answer was lost and that the platform does not know when asked again is not told as on its way", async () => {
  const answers = [new TypeError("network unavailable"), new IncidentOperationsApiError(404, "notFound", "The platform knows no such Process instance.")];
  const operation = new IncidentActionOperation({ submitAction: async () => { throw answers.shift(); } });
  operation.begin("cancel", interaction);
  assert.equal((await submitCancellation(operation)).resubmit, true);
  assert.deepEqual(await submitCancellation(operation), {
    message: "This platform no longer knows the instance or this cancellation, and sends nothing any more. The cancellation may have been sent before. Search for the instance again.",
    tone: "error", resubmit: false, end: "known",
  });
});

test("a cancellation that is asked for again after the instance was deleted tells its end and is not offered once more", async () => {
  const answers = [new TypeError("network unavailable"), new IncidentOperationsApiError(410, "instanceDeleted", "private")];
  const operation = new IncidentActionOperation({ submitAction: async () => { throw answers.shift(); } });
  operation.begin("cancel", interaction);
  await submitCancellation(operation);
  assert.deepEqual(await submitCancellation(operation), { message: "The instance is over.", tone: "status", resubmit: false, end: "known" });
});

test("an uncertain cancellation says that the platform sends it by itself and it cannot be withdrawn, and is submitted again as the same", async () => {
  const sent: string[] = [];
  const answers = [
    () => { throw new TypeError("network unavailable"); },
    () => { throw new IncidentOperationsApiError(500, "internalFailure", "The incident request could not be completed."); },
    () => answered({ state: "indeterminate" }),
    () => answered({ state: "committed" }),
  ];
  const operation = new IncidentActionOperation({ submitAction: async (actionId, request) => {
    sent.push(`${actionId} ${JSON.stringify(request)}`);
    return answers.shift()!();
  } });
  operation.begin("cancel", interaction);
  const later = "so the instance may still end later, also when it has been repaired by then. The cancellation cannot be withdrawn. Ask again to see how it stands: it never cancels twice.";
  for (const known of [
    "No usable answer arrived. If the cancellation was recorded and nothing stands in its way, the platform goes on sending it by itself,",
    "The server answered without an outcome. If the cancellation was recorded and nothing stands in its way, the platform goes on sending it by itself,",
    "The cancellation is recorded, and if nothing stands in its way, the platform goes on sending it by itself, at the latest after its next start at which the engine answers,",
  ]) {
    assert.deepEqual(await submitCancellation(operation),
      { message: `It is not known yet whether the instance is cancelled. ${known} ${later}`, tone: "status", resubmit: true, end: "open" });
  }
  assert.equal((await submitCancellation(operation)).tone, "success");
  assert.deepEqual([sent.length, new Set(sent).size], [4, 1]);
});

test("an end that is known or still open is read again ever less often while no status shows it, and an open question goes once one does", () => {
  const told = { message: "Told.", tone: "status", resubmit: false, end: "known" } as const;
  const open = { ...told, resubmit: true, end: "open" } as const;
  for (const notice of [told, open, { ...open, resubmit: false }]) {
    for (const current of [running, null]) {
      assert.deepEqual([0, 1, 2, 5, 6, 60].map((rereads) => awaitedEndRereadDelay(notice, current, rereads)), [1_000, 2_000, 4_000, 32_000, 60_000, 60_000]);
    }
    for (const current of [executionOf("cancelled"), executionOf("running", "stoppedByEngine")]) assert.equal(awaitedEndRereadDelay(notice, current, 0), null);
  }
  for (const notice of [null, { ...told, end: "none" } as const]) assert.equal(awaitedEndRereadDelay(notice, running, 0), null);

  for (const current of [null, running]) assert.equal(noticeBeside(open, current), open);
  for (const current of [executionOf("cancelled"), executionOf("running", "endedOutsideEngine")]) {
    assert.equal(noticeBeside(open, current), null);
    assert.equal(noticeBeside(told, current), told);
  }
});

test("the audits name a cancelled instance as their subject and no step", () => {
  const event = {
    eventId: "event", actorId: "operator", recordedAt: "2026-12-28T00:00:00.000Z", hostingProcessInstanceId: "order-1",
    actionId: "cancel", actionKind: "cancelInstance", outcome: "outcomeUnknown",
  } as const satisfies IncidentAuditEvent;
  assert.equal(auditedSubjectLabel(event), "The whole instance");
  assert.equal(auditedIncidentActionLabel(event.actionKind), "Cancel Process");
  assert.match(auditedIncidentOutcomeLabel(event), /Look at the instance's current status\.$/u);
});

function cancellationOf(over: Partial<InstanceCancellation>): InstanceCancellation {
  const nothing = () => undefined;
  return { notice: null, busy: false, cancel: nothing, resubmit: nothing, ...over };
}

function offered(current: CurrentCommittedExecution | null, over: Partial<InstanceCancellation> = {}, released = false): string {
  return renderToStaticMarkup(createElement(page.CancelInstance, { cancellation: cancellationOf(over), current, isActive: true, processInstanceId: "order-1", onDialogLost: () => undefined, released }));
}

function noteOf(current: CurrentCommittedExecution | null, over: Partial<InstanceCancellation> = {}, released = false): string {
  return renderToStaticMarkup(createElement(page.UnknownStateNote, { cancellation: cancellationOf(over), current, released }));
}

function told(over: Partial<InstanceCancellation>): string {
  return renderToStaticMarkup(createElement(page.CancellationNotice, { cancellation: cancellationOf(over), onNoticeLost: () => undefined }));
}

type Page = Readonly<{
  SendMessageToInstance: ComponentType<Readonly<{ cancellation: InstanceCancellation; current: CurrentCommittedExecution | null; released: boolean; onSendMessage: () => void }>>;
  CancelInstance: ComponentType<Readonly<{ cancellation: InstanceCancellation; current: CurrentCommittedExecution | null; isActive: boolean; processInstanceId: string; onDialogLost: () => void; released: boolean }>>;
  UnknownStateNote: ComponentType<Readonly<{ cancellation: InstanceCancellation; current: CurrentCommittedExecution | null; released: boolean }>>;
  CancellationNotice: ComponentType<Readonly<{ cancellation: InstanceCancellation; onNoticeLost: () => void }>>;
}>;

/** Builds the page without the tabs, whose diagram and links need a browser. */
async function loadPage(): Promise<Page> {
  const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
  const tabs = /process-instance-execution-(?:diagram|history)|process-operator-history|process-description-link|mue-preview-alpha-progress/u;
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/process-instance-execution-detail.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) || tabs.test(id) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected instance page build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The instance page test bundle is missing.");
  let runnable = chunk.code.replaceAll(/import \{ ([\w, ]+) \} from ['"]([^'"]+)['"];/gu, (statement, names: string, source: string) =>
    tabs.test(source) ? names.split(", ").map((name) => `const ${name} = () => null;`).join(" ") : statement);
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Page;
}
