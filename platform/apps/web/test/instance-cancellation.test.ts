/** The cancellation of an instance on its page: when it is offered, what is told of each answer, and how the audits name it. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type {
  CurrentCommittedExecution,
  ExecutionPublicationExport,
  IncidentActionResult,
  IncidentAuditEvent,
  PublicProcessInstanceIdentity,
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
import { cancellationNotices, isCancellable } from "../src/instance-cancellation.ts";
import type { InstanceCancellationNotice } from "../src/instance-cancellation.ts";
import type { ProcessExecutionDetailLoadState, ProcessExecutionDetailSelection } from "../src/process-instance-execution-detail.tsx";
import type { ProcessExecutionApi } from "../src/process-execution-api.ts";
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
  assert.match(told({ notice: { ...notice, resubmit: true } }), /role="status"[^>]*>Told\.<\/p>.*>Submit Cancel Process again<\/button>/u);
  assert.match(told({ notice: { ...notice, tone: "error" } }), /role="alert"/u);
  assert.doesNotMatch(told({ notice }), /<button/u);
});

test("each answer is told for what it proves", async () => {
  const closed = (status: string) => async () => answered({ state: "rejected", engineResult: { kind: "processClosed", status } });
  const refusal = (status: number, code: IncidentOperationsApiError["code"]) => async () => { throw new IncidentOperationsApiError(status, code, "The server's reason."); };
  const ends: readonly (readonly [answer: () => Promise<IncidentActionResult>, read: CurrentCommittedExecution | null, tone: InstanceCancellationNotice["tone"], over: boolean, message: string])[] = [
    [async () => answered({ state: "committed" }), running, "success", true, "The instance is cancelled."],
    [closed("cancelled"), executionOf("cancelled"), "status", true, "The instance was already cancelled by another request."],
    ...["completed", "failed", "terminated"].map((status) =>
      [closed(status), null, "status", true, `The instance had already ended: ${status}.`] as const),
    [refusal(409, "conflict"), executionOf("completed"), "status", true, "The instance had already ended: completed."],
    [refusal(409, "conflict"), executionOf("running", "stoppedByEngine"), "status", true, "The instance had already ended: Stopped by the engine, last status running."],
    [refusal(409, "conflict"), running, "status", true, "The instance had already ended."],
    [refusal(409, "conflict"), null, "status", true, "The instance had already ended."],
    [refusal(403, "forbidden"), running, "error", false, "The cancellation was refused, and this submission sent nothing to the Process. The server's reason."],
    [async () => answered({ state: "rejected", engineResult: { kind: "tooManyOpenSteps" } }), running, "error", false,
      "Too many steps are open to end the instance at once. Nothing was changed. Complete some of them, then cancel again."],
    [async () => answered({ state: "rejected", engineResult: { kind: "semantic", outcome: "rejected" } }), running, "error", false,
      "The engine refused to cancel the instance. Nothing was changed."],
    [async () => answered({ state: "outcomeUnknown" }), executionOf("cancelled"), "status", false,
      "The outcome of Cancel Process action cancel on instance order-1 is unknown. The engine's answer was lost and is no longer held, so the action may have taken effect. Look at the instance's current status. It is now cancelled."],
    [async () => answered({ state: "outcomeUnknown" }), null, "status", false,
      "The outcome of Cancel Process action cancel on instance order-1 is unknown. The engine's answer was lost and is no longer held, so the action may have taken effect. Look at the instance's current status. Its status could not be read again."],
  ];
  for (const [answer, read, tone, over, message] of ends) {
    const operation = new IncidentActionOperation({ submitAction: answer });
    operation.begin("cancel", interaction);
    const [pending, ended, ...more] = await collected(cancellationNotices(operation, async () => read));
    assert.deepEqual(pending, { message: "Cancelling the instance…", tone: "status", resubmit: false, over: false });
    assert.deepEqual(ended, { message, tone, resubmit: false, over });
    assert.deepEqual(more, []);
    assert.equal(operation.hasRetainedAction, false, message);
  }
});

test("a cancellation whose end stays uncertain is submitted again under its own action ID, and reads no status before it ended", async () => {
  const sent: string[] = [];
  const answers = [
    () => { throw new TypeError("network unavailable"); },
    () => { throw new IncidentOperationsApiError(409, "conflict", "The action conflicts."); },
    () => answered({ state: "indeterminate" }),
    () => answered({ state: "committed" }),
  ];
  const operation = new IncidentActionOperation({ submitAction: async (actionId, request) => {
    sent.push(`${actionId} ${JSON.stringify(request)}`);
    return answers.shift()!();
  } });
  operation.begin("cancel", interaction);
  let reads = 0;
  const course = async () => (await collected(cancellationNotices(operation, async () => { reads += 1; return running; }))).at(-1)!;
  for (const message of [
    "It is not known yet whether the instance is cancelled. network unavailable Submit it again: it is never cancelled twice.",
    "It is not known yet whether the instance is cancelled. The action conflicts. Submit it again: it is never cancelled twice.",
    "It is not known yet whether the instance is cancelled. Submit it again: it is never cancelled twice.",
  ]) assert.deepEqual([await course(), reads], [{ message, tone: "status", resubmit: true, over: false }, 0]);
  assert.equal((await course()).tone, "success");
  assert.deepEqual([sent.length, new Set(sent).size, reads], [4, 1, 1]);
});

const instance = { processInstanceId: "order-1" } as PublicProcessInstanceIdentity;
const publicationOf = (status: string, revision: number) =>
  ({ current: { revision, state: { status } } }) as unknown as ExecutionPublicationExport;
const shownRunning = { kind: "current", instance, publication: publicationOf("running", 3) } as ProcessExecutionDetailLoadState;

test("the instance is read again though a poll supersedes the reading, and not at all once the page is left", async () => {
  const loader = new page.ProcessExecutionDetailLoader();
  const published: ProcessExecutionDetailSelection[] = [];
  const publish = (state: ProcessExecutionDetailSelection): void => { published.push(state); };
  let reads = 0;
  const apiOf = (onRead: (read: number) => void): ProcessExecutionApi => ({
    getComplete: async () => { reads += 1; onRead(reads); return publicationOf("cancelled", 4); },
    getExport: async () => assert.fail("no export is asked for"),
    invalidate: () => undefined,
  });
  const api: ProcessExecutionApi = apiOf((read) => {
    if (read === 1) void loader.refresh(shownRunning as Extract<ProcessExecutionDetailLoadState, { kind: "current" }>, api, () => undefined);
  });
  assert.equal((await loader.readAgain(shownRunning, api, publish))?.state.status, "cancelled");
  assert.deepEqual([reads, published.length], [3, 1]);

  const unavailable = { kind: "failed", message: "Unavailable.", requested: instance, asked: true, again: { failures: 1, seenRevision: 0 } } as const;
  published.length = 0;
  assert.equal((await loader.readAgain(unavailable, apiOf(() => undefined), publish))?.state.status, "cancelled");
  assert.deepEqual(published.map((state) => state?.kind), ["current"]);

  reads = 0;
  published.length = 0;
  const leaving = apiOf(() => { loader.invalidate(leaving); });
  assert.equal(await loader.readAgain(shownRunning, leaving, publish), null);
  assert.deepEqual([reads, published], [1, []]);
});

test("an instance that cannot be read again is told as unread, once", async () => {
  const loader = new page.ProcessExecutionDetailLoader();
  const published: ProcessExecutionDetailSelection[] = [];
  const api = { getComplete: async () => { throw new Error("unavailable"); }, invalidate: () => undefined } as unknown as ProcessExecutionApi;
  assert.equal(await loader.readAgain(shownRunning, api, (state) => { published.push(state); }), null);
  assert.deepEqual(published.map((state) => state?.kind), ["failed"]);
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

async function collected(course: AsyncIterable<InstanceCancellationNotice>): Promise<readonly InstanceCancellationNotice[]> {
  const all: InstanceCancellationNotice[] = [];
  for await (const notice of course) all.push(notice);
  return all;
}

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
  ProcessExecutionDetailLoader: typeof import("../src/process-instance-execution-detail.tsx").ProcessExecutionDetailLoader;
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
