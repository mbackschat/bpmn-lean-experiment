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
import { behindRereadDelay, isCancellable, noticeBeside, submitCancellation } from "../src/instance-cancellation.ts";
import type { InstanceCancellationNotice } from "../src/instance-cancellation.ts";
import type { InstanceCancellation } from "../src/use-instance-cancellation.ts";

const interaction = { kind: "cancelInstance", processInstanceId: "order-1" } as const;
const answered = (rest: object) => ({ actionId: "cancel", interaction, ...rest }) as IncidentActionResult;
const executionOf = (status: string, stopped?: string) =>
  ({ revision: 3, state: { status }, ...(stopped === undefined ? {} : { stopped }) }) as unknown as CurrentCommittedExecution;
const running = executionOf("running");
const page = await loadPage();

test("a cancellation is offered while the instance runs, and not once it has ended or stopped", () => {
  assert.match(offered(running), />Cancel Process<\/button>/u);
  for (const over of [...["completed", "cancelled", "failed", "terminated"].map((status) => executionOf(status)),
    executionOf("running", "stoppedByEngine"), executionOf("running", "endedOutsideEngine"), executionOf("running", "stoppedUnknown")]) {
    assert.equal(isCancellable(over), false);
    assert.equal(offered(over), "");
  }
});

test("without a status the button is hidden where it stood, so that an open dialog and the way back to the button remain", () => {
  assert.match(offered(null), /^<span hidden=""><button[^>]*>Cancel Process<\/button><\/span>$/u);
  assert.doesNotMatch(offered(running), /hidden/u);
  assert.equal(offered(null, { notice: { message: "Told.", tone: "status", resubmit: false, over: true } }), "");
});

test("a known end offers no second cancellation though the page still shows an older status, and an uncertain one closes the button", () => {
  const notice = { message: "Told.", tone: "status", resubmit: false, over: false } as const;
  assert.equal(offered(running, { notice: { ...notice, over: true } }), "");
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
  const ends: readonly (readonly [answer: () => Promise<IncidentActionResult>, tone: InstanceCancellationNotice["tone"], over: boolean, message: string])[] = [
    [async () => answered({ state: "committed" }), "success", true, "The instance is cancelled."],
    [closed("cancelled"), "status", true, "The instance was already cancelled by another request."],
    ...["completed", "failed", "terminated"].map((status) =>
      [closed(status), "status", true, `The instance had already ended: ${status}.`] as const),
    [async () => answered({ state: "rejected", engineResult: { kind: "processStopped" } }), "status", true, "The instance had already stopped."],
    [refusal(409, "conflict"), "status", true, "The instance had already ended."],
    [refusal(403, "forbidden"), "error", false,
      "The cancellation was refused, and this submission sent nothing to the Process. You may not cancel this instance. Ask someone who may operate it."],
    [refusal(400, "invalidRequest"), "error", false,
      "The cancellation was refused, and this submission sent nothing to the Process. Reload the page before you cancel again."],
    [async () => answered({ state: "rejected", engineResult: { kind: "tooManyOpenSteps" } }), "error", false,
      "Too many steps are open to end the instance at once. Nothing was changed. Complete some of them, then cancel again."],
    [async () => answered({ state: "rejected", engineResult: { kind: "semantic", outcome: "rejected" } }), "error", false,
      "The engine refused to cancel the instance. Nothing was changed."],
    [async () => answered({ state: "outcomeUnknown" }), "status", false,
      "The outcome of Cancel Process action cancel on instance order-1 is unknown. The engine's answer was lost and is no longer held, so the action may have taken effect. Look at the instance's current status."],
  ];
  for (const [answer, tone, over, message] of ends) {
    const operation = new IncidentActionOperation({ submitAction: answer });
    operation.begin("cancel", interaction);
    const told = await submitCancellation(operation);
    assert.deepEqual(told, { message, tone, resubmit: false, over });
    assert.doesNotMatch(told.message, /incident/iu);
    assert.equal(operation.hasRetainedAction, false, message);
  }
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
    "No usable answer arrived. If the cancellation was recorded, the platform goes on sending it by itself,",
    "The server answered without an outcome. If the cancellation was recorded, the platform goes on sending it by itself,",
    "The cancellation is recorded, and the platform goes on sending it by itself, at the latest after its next start,",
  ]) {
    assert.deepEqual(await submitCancellation(operation),
      { message: `It is not known yet whether the instance is cancelled. ${known} ${later}`, tone: "status", resubmit: true, over: false });
  }
  assert.equal((await submitCancellation(operation)).tone, "success");
  assert.deepEqual([sent.length, new Set(sent).size], [4, 1]);
});

test("a known end is read again ever less often while the status still says running, and an open question goes once the status shows an end", () => {
  const told = { message: "Told.", tone: "status", resubmit: false, over: true } as const;
  assert.deepEqual([0, 1, 2, 5, 6, 60].map((rereads) => behindRereadDelay(told, running, rereads)), [1_000, 2_000, 4_000, 32_000, 60_000, 60_000]);
  for (const current of [null, executionOf("cancelled"), executionOf("running", "stoppedByEngine")]) assert.equal(behindRereadDelay(told, current, 0), null);
  for (const notice of [null, { ...told, over: false }]) assert.equal(behindRereadDelay(notice, running, 0), null);

  const open = { ...told, over: false, resubmit: true };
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

function offered(current: CurrentCommittedExecution | null, over: Partial<InstanceCancellation> = {}): string {
  return renderToStaticMarkup(createElement(page.CancelInstance, { cancellation: cancellationOf(over), current }));
}

function told(over: Partial<InstanceCancellation>): string {
  return renderToStaticMarkup(createElement(page.CancellationNotice, { cancellation: cancellationOf(over) }));
}

type Page = Readonly<{
  CancelInstance: ComponentType<Readonly<{ cancellation: InstanceCancellation; current: CurrentCommittedExecution | null }>>;
  CancellationNotice: ComponentType<Readonly<{ cancellation: InstanceCancellation }>>;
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
  let runnable = chunk.code.replaceAll(/import \{ (\w+) \} from ['"]([^'"]+)['"];/gu, (statement, name: string, source: string) =>
    tabs.test(source) ? `const ${name} = () => null;` : statement);
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Page;
}
