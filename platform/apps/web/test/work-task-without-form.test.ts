/** What a person sees and sends for a task that has no form. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { PublicFormValue, PublicTakenOverValue, PublicTaskDetail, PublicWorkTask, WorkCompletionResult } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { NotAdmittedError } from "../src/page-person.ts";
import { TaskDetailCurrentness } from "../src/task-detail-reading.ts";
import { createRetainedCompletionOperation, resolveCompletionError, resolveCompletionResult, WorkCompletionViewKind } from "../src/work-completion-operation.ts";
import type { WorkCompletionView } from "../src/work-completion-operation.ts";
import { rejectedCompletionMessage } from "../src/work-completion-refusal.ts";
import { WorkApiError } from "../src/work-tasks-api.ts";
import type { WorkTaskFormProps } from "../src/work-task-detail-workspace.tsx";

const { WorkTaskForm } = await load<{ WorkTaskForm: ComponentType<WorkTaskFormProps> }>("work-task-detail-workspace.tsx");
const { claimUnlessHopeless } = await load<Pick<typeof import("../src/work-task-without-form.tsx"), "claimUnlessHopeless">>("work-task-without-form.tsx");
const { UnsupportedTasks } = await load<Readonly<{ UnsupportedTasks: ComponentType<{ entries: readonly unknown[] }> }>>("unsupported-entries.tsx");
const { UnsupportedIncidents } = await load<Readonly<{ UnsupportedIncidents: ComponentType<{ entries: readonly unknown[] }> }>>("unsupported-incidents.tsx");

const taskId = { processInstanceId: "process-1", elementId: "Review", activation: 1 } as const;
const claimed = { workTask: { task: { id: taskId }, claim: { actorId: "demo-user", generation: 3 } }, form: null } as unknown as PublicTaskDetail;
const unclaimed = { ...claimed, workTask: { ...claimed.workTask, claim: null } };
const idle: WorkCompletionView = { kind: WorkCompletionViewKind.Idle };

function render(detail: PublicTaskDetail, completionView = idle, currentness: TaskDetailCurrentness = TaskDetailCurrentness.Current): string {
  return renderToStaticMarkup(createElement(WorkTaskForm, {
    detail, completionView, currentness, onComplete: () => undefined, onReadAgain: () => undefined,
  }));
}

test("a claimed task without a form says that it asks for no entries and can be completed", () => {
  const html = render(claimed);
  assert.match(html, /This task asks for no entries\./u);
  assert.match(html, />Complete task</u);
  assert.match(render(unclaimed), /Nobody holds this task now/u);
  assert.doesNotMatch(render(unclaimed), />Complete task</u);
});

test("it cannot be completed twice or while it is outdated", () => {
  assert.match(render(claimed, { kind: WorkCompletionViewKind.Submitting }), /<button(?=[^>]*data-pending)[^>]*>.*Complete task/u);
  for (const kind of [WorkCompletionViewKind.TransportFailed, WorkCompletionViewKind.Indeterminate] as const) {
    assert.doesNotMatch(render(claimed, { kind }), />Complete task</u);
  }
  assert.doesNotMatch(render(claimed, { kind: WorkCompletionViewKind.NotAccepted, message: "", submitAgain: false }), />Complete task</u);
  assert.match(render(claimed, { kind: WorkCompletionViewKind.NotAccepted, message: "", submitAgain: true }), />Complete task</u);
  const outdated = render(claimed, idle, TaskDetailCurrentness.Unconfirmed);
  assert.match(outdated, />Read the task again</u);
  assert.doesNotMatch(outdated, />Complete task</u);
});

test("a task whose model expects entries says before the claim that nobody can complete it here, and whom to tell", () => {
  for (const detail of [claimed, unclaimed]) {
    const html = render({ ...detail, emptyCompletion: { kind: "refused" } });
    assert.match(html, /The process model expects a value from this task and names no form for it, so nobody can complete it here\. Tell whoever maintains the process model/u);
    assert.doesNotMatch(html, />Complete task<|asks for no entries|Claim this task/u);
    assert.equal(/Release the task/u.test(html), detail === claimed);
  }
});

const text = (value: string) => ({ kind: "string", value }) as const;
const takingOver = (...values: PublicTakenOverValue[]): PublicTaskDetail =>
  ({ ...claimed, emptyCompletion: { kind: "takesOver", values, computed: [], copiedNowhere: [], version: "v1" } });

test("a completion that takes over a value names it, the variable it goes to and what it replaces there", () => {
  const taken = { from: "Out", value: text("old value"), to: "Result" };
  const html = (replaced: PublicFormValue) => render(takingOver({ ...taken, replaced }));
  assert.match(html(text("entered by Anna")), /Result gets the value of Out, “old value”\. This replaces what Result holds now, “entered by Anna”\./u);
  assert.match(html({ kind: "absent" }), /<li>Result gets the value of Out, “old value”\.<\/li>/u);
  assert.match(html(text("old value")), /That is what Result holds already\./u);
  assert.match(html({ kind: "unsupported" }), /Whatever Result holds now is replaced, and this page cannot show it\./u);
  assert.match(html({ kind: "absent" }), />Complete task</u);
  const long = render(takingOver({ ...taken, value: text(`${"a".repeat(300)}b`), replaced: { kind: "stringList", value: ["x", "y"] } }));
  assert.match(long, /…” \(301 characters\)\. This replaces what Result holds now, “x” and “y”\./u);
});

test("a value that the model expects and copies nowhere is named, and nothing is said to get it", () => {
  const html = (values: readonly PublicTakenOverValue[], ...copiedNowhere: string[]) =>
    render({ ...claimed, emptyCompletion: { kind: "takesOver", values, computed: [], copiedNowhere, version: "v1" } });
  const alone = html([], "Out");
  assert.match(alone, /<p>This task asks for no entries\.<\/p><p>The process model expects a value for Out, which the Process instance holds already\. Completing the task copies it nowhere, because the model writes something else in its place\. You need not do anything about it\.<\/p>/u);
  assert.doesNotMatch(alone, /gets the value|takes over|If a value is not right|<ul>/u);
  assert.match(alone, />Complete task</u);
  const beside = html([{ from: "Note", value: text("n"), to: "Result", replaced: { kind: "absent" } }], "Out", "Memo");
  assert.match(beside, /<li>Result gets the value of Note, “n”\.<\/li>/u);
  assert.match(beside, /The process model also expects values for Out and Memo, which the Process instance holds already\. Completing the task copies them nowhere, because the model writes something else in their place\./u);
});

test("a value that the model computes from an entry is told as computed, and never that the entry goes nowhere", () => {
  const html = (...computed: string[]) => render({ ...claimed, emptyCompletion: { kind: "takesOver", values: [], computed, copiedNowhere: [], version: "v1" } });
  assert.match(html("Far"), /<p>The process model computes what Far holds once the task is completed, and that replaces whatever it holds now\.<\/p>/u);
  assert.match(html("Far", "Near"), /computes what Far and Near hold once the task is completed, and that replaces whatever they hold now\./u);
  assert.doesNotMatch(html("Far"), /nowhere|takes over|gets the value/u);
});

test("where nobody can tell what the model expects, the page says so and not that the task asks for no entries", () => {
  const html = render({ ...claimed, emptyCompletion: { kind: "notKnown" } });
  assert.match(html, /cannot tell whether the process model expects a value from it, or whether completing it replaces a value/u);
  assert.doesNotMatch(html, /asks for no entries/u);
  assert.match(html, />Complete task</u);
});

test("a completion sends which values the person was shown, and one refused because they changed can be sent again", () => {
  const operation = createRetainedCompletionOperation(takingOver({ from: "Out", value: text("a"), to: "Result", replaced: { kind: "absent" } }), { kind: "none" }, () => "action-1");
  assert.deepEqual(operation.request, { taskId, expectedClaimGeneration: 3, submittedValues: [], shownVersion: "v1" });
  const { view } = resolveCompletionError(operation, new WorkApiError(422, "formValueIncompatible", "changed"));
  assert.ok(view.kind === WorkCompletionViewKind.NotAccepted && view.submitAgain);
  assert.match(view.message, /nothing was sent: what it asks for or takes over has changed/u);
});

test("a task that waits for another step says what is missing and that it may still come, and offers no completion before", () => {
  for (const detail of [claimed, unclaimed]) {
    const html = render({ ...detail, emptyCompletion: { kind: "missing", names: ["Out", "Note"] } });
    assert.match(html, /cannot be completed at the moment\..*does not hold it yet: Out and Note\. Another step of the instance may still store it\./u);
    assert.doesNotMatch(html, />Complete task<|asks for no entries|nobody can complete/u);
    assert.equal(/release the task/iu.test(html), detail === claimed);
  }
});

test("a repeat of a lost completion without entries is released where what it takes over has changed, and may still come first", () => {
  const operation = createRetainedCompletionOperation(takingOver({ from: "Out", value: text("a"), to: "Result", replaced: { kind: "absent" } }), { kind: "none" }, () => "action-1");
  const changed = new WorkApiError(422, "formValueIncompatible", "changed");
  const repeated = { ...operation, submittedBefore: true };
  const released = resolveCompletionError(repeated, changed);
  assert.deepEqual([released.operation, released.closeDetail, released.earlierMayComplete], [null, false, true]);
  assert.ok(released.view.kind === WorkCompletionViewKind.NotAccepted && released.view.submitAgain);
  assert.match(released.view.message, /has changed/u);
  assert.doesNotMatch(released.view.message, /nothing was sent/u, "the first submission was sent");
  assert.equal(resolveCompletionError({ ...repeated, isHeld: true }, changed).operation?.actionId, "action-1");
  const withForm = { ...repeated, request: { taskId, expectedClaimGeneration: 3, submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }] } } as const;
  assert.equal(resolveCompletionError(withForm, changed).view.kind, WorkCompletionViewKind.TransportFailed);
});

test("a task that nobody can complete here is not claimed, and any other is", async () => {
  const claims: unknown[] = [];
  const told = new Set<string>();
  const claiming = async (emptyCompletion: PublicTaskDetail["emptyCompletion"], task: object = {}) => await claimUnlessHopeless({
    getTask: async () => ({ ...unclaimed, ...(emptyCompletion === undefined ? {} : { emptyCompletion }) }) as PublicTaskDetail,
    claim: async (id, request) => { claims.push(request); return { taskId: id, claim: { actorId: "demo-user", generation: 1 } }; },
  }, { ...unclaimed.workTask, hostingInstance: { processInstanceId: "process-1" }, claimGeneration: 0, ...task } as PublicWorkTask, "claim-1", told);
  await assert.rejects(claiming({ kind: "refused" }), /^Error: Review was not claimed\. The process model expects a value from this task and names no form for it/u);
  assert.deepEqual(claims, []);
  const waiting = { kind: "missing", names: ["Out"] } as const;
  await assert.rejects(claiming(waiting), /^Error: Review is not claimed yet\. .*at the moment.*Out\. .*choose Claim again/u);
  assert.deepEqual(claims, []);
  await claiming(waiting);
  await claiming(undefined);
  await claiming({ kind: "notKnown" });
  await claiming({ kind: "refused" }, { catalogPresentation: { worklistPriority: 50 } });
  assert.deepEqual(claims, Array.from({ length: 4 }, () => ({ actionId: "claim-1", expectedGeneration: 0 })));
});

test("whoever claims a task that cannot be read is told so after one question, and the next press claims without that question", async () => {
  const asked: string[] = [];
  const told = new Set<string>();
  const claiming = async () => await claimUnlessHopeless({
    getTask: async () => { asked.push("read"); throw new WorkApiError(503, "workSnapshotUnavailable", "This task cannot be read at the moment. Nothing was changed."); },
    claim: async (id) => { asked.push("claim"); return { taskId: id, claim: { actorId: "demo-user", generation: 1 } }; },
  }, { ...unclaimed.workTask, hostingInstance: { processInstanceId: "process-1" }, claimGeneration: 0 } as PublicWorkTask, "claim-1", told);
  await assert.rejects(claiming(), /^Error: Review is not claimed yet\. This task cannot be read at the moment\. Nothing was changed\. To claim it without reading it, choose Claim again\.$/u);
  assert.deepEqual(asked, ["read"]);
  await claiming();
  assert.deepEqual(asked, ["read", "claim"]);
  await assert.rejects(claiming(), /choose Claim again\.$/u, "given back, the task is looked at again before the next claim");
  assert.deepEqual(asked, ["read", "claim", "read"]);
});

test("a second press is offered only where it can help, and not for a task that is gone or a person who is signed out", async () => {
  const claiming = async (error: Error, told: Set<string>) => await claimUnlessHopeless({
    getTask: async () => { throw error; }, claim: async () => assert.fail("no claim without having said so"),
  }, { ...unclaimed.workTask, hostingInstance: { processInstanceId: "process-1" }, claimGeneration: 0 } as PublicWorkTask, "claim-1", told);
  for (const error of [new WorkApiError(404, "notFound", "The Work task was not found."), new NotAdmittedError("You are signed out.")]) {
    const told = new Set<string>();
    for (let press = 0; press < 2; press += 1) await assert.rejects(claiming(error, told), (thrown) => thrown instanceof Error && thrown.message === `Review is not claimed yet. ${error.message}`);
    assert.equal(told.size, 0);
  }
  await assert.rejects(claiming(new TypeError("Failed to fetch"), new Set()), /choose Claim again\.$/u);
});

test("its completion sends an empty list, and only for a task without a form", () => {
  const { request } = createRetainedCompletionOperation(claimed, { kind: "none" }, () => "action-1");
  assert.deepEqual(request, { taskId, expectedClaimGeneration: 3, submittedValues: [] });
  const form = { fields: [{ key: "approved", type: "boolean", currentValue: { kind: "absent" }, compatibility: "compatible" }] };
  assert.throws(() => createRetainedCompletionOperation({ ...claimed, form } as unknown as PublicTaskDetail, { kind: "none" }, () => "action-1"), /without a form/u);
});

test("a refusal never asks a person who entered nothing for other entries, and names the action to whoever is told", () => {
  const operation = createRetainedCompletionOperation(claimed, { kind: "none" }, () => "7f3a");
  const messageOf = (engineResult: object) => {
    const { view } = resolveCompletionResult(operation, { state: "rejected", actionId: "7f3a", taskId, engineResult } as WorkCompletionResult);
    assert.ok(view.kind === WorkCompletionViewKind.Rejected);
    return rejectedCompletionMessage(view.result, view.withoutEntries);
  };
  const semantic = (outcome: string, reason?: string) => messageOf({ kind: "semantic", outcome, ...(reason === undefined ? {} : { reason }) });
  const messages = [
    ...Object.values(CompletionRefusalReason).map((reason) => semantic("rejected", reason)),
    ...["rolledBack", "semanticFailure", "unsupported", "rejected"].map((outcome) => semantic(outcome)),
    messageOf({ kind: "notTaken" }), messageOf({ kind: "notTaken", waitsForService: true }), messageOf({ kind: "processClosed" }),
  ];
  for (const message of messages) {
    assert.doesNotMatch(message, /entries|you entered|horter|horten|undefined/u);
    assert.equal(/tell whoever/iu.test(message), message.includes("Name action 7f3a to them"));
  }
  assert.match(semantic("rejected", "entriesExpected"), /^The engine expects a value at this point that this page has no field for\. Nothing was changed, and the task stays open\..* can cancel the Process instance .*\. Release the task, .* and tell whoever maintains the process model\. Name action/u);
  assert.match(messageOf({ kind: "semantic", outcome: "rolledBack", reason: "entriesExpected", names: ["Out", "Other"] }), /^The engine expects a value for Out and Other at this point that this page has no field for\. /u);
  assert.match(semantic("rolledBack", "endsWithOutputs"), /Completing it here again gives the same\. An operator can only cancel the Process instance.*Release the task, .* and tell whoever maintains the process model that the Process must not end at such a step/u);
  assert.match(semantic("rejected", "taskNotOpen"), /^This task is no longer open/u);
  assert.match(semantic("rolledBack"), /because an output of the task itself or a later step failed/u);
  assert.match(messageOf({ kind: "processClosed" }), /Your completion was not taken\. Ask an operator if the work is still needed\.$/u);
});

test("an open task with a form key says why it is not here and what can be done with it", () => {
  const hostingInstance = { processInstanceId: "process-1", definition: { processId: "Review_Process" } };
  const entries = [{ hostingInstance, entry: { processInstanceId: "process-1", elementId: "Review", reason: "formKey" } }];
  const html = renderToStaticMarkup(createElement(UnsupportedTasks, { entries }));
  assert.match(html, /It uses a form key, so its form and the entries it needs belong to another application/u);
  assert.match(html, /The platform has no way to claim or complete them, for a person or for a program\./u);
  assert.match(html, /wait until the Process leaves the step by itself, where its model lets it, as by a Timer\. Otherwise only cancelling the Process instance is left, under Operations, Process instances/u);
  assert.match(html, /ends for good what it still had to do, with every instance it called.*not taken back.*begins from the start/u);
  assert.match(html, /until the process model is changed, every further instance that comes to the step waits there as well: tell whoever maintains it what stands under Reason\./iu);
  const incidents = renderToStaticMarkup(createElement(UnsupportedIncidents, { entries: [{ hostingInstance, entry: { processInstanceId: "called-1", elementId: "Send", reason: "timer" } }] }));
  assert.match(incidents, /no action here for one of them alone\. You can cancel the Process instance under Operations.*<code>Send<\/code> in called instance <code>called-1<\/code>.*A Timer failed/u);
  assert.doesNotMatch(incidents, /claim|complete/u);
});

test("a task for one person that an earlier release could not show is not said to have a wrong name, and nothing is to be done about it", () => {
  const notice = { hostingInstance: { processInstanceId: "process-1", definition: { processId: "Review_Process" } }, entry: { processInstanceId: "process-1", elementId: "Review", reason: "assignee" } };
  const told = (entry: object) => renderToStaticMarkup(createElement(UnsupportedTasks, { entries: [entry] }));
  assert.match(told({ ...notice, beforeUpdate: true }), /It is for one person, and the platform has not read it since the update\. It does so by itself: change no model and cancel nothing for it/u);
  assert.doesNotMatch(told({ ...notice, beforeUpdate: true }), /is not supported/u);
  assert.match(told(notice), /The name of the person it is for is not supported/u);
});

async function load<Module>(source: string): Promise<Readonly<Module>> {
  const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-ui-kit", "@bpmn-lean/platform-contracts"];
  const built = await build({
    configFile: false, logLevel: "silent",
    build: {
      minify: false, write: false, target: "esnext", ssr: fileURLToPath(new URL(`../src/${source}`, import.meta.url)),
      rollupOptions: { external: (id) => dependencies.includes(id) || id.includes("definition-diagram") },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected task page build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk" && entry.isEntry);
  if (chunk === undefined || chunk.type !== "chunk") throw new Error("The task page's test bundle is missing.");
  let runnable = chunk.code.replace(/import \{ DefinitionDiagram \} from ['"][^'"]+['"];/u, "const DefinitionDiagram = () => null;");
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Readonly<Module>;
}

test("a task of a called version that the platform does not have names it and tells what to do before completing it", () => {
  const calledProcess = { processId: "Check", version: 3, sourceSha256: "c".repeat(64) };
  const of = (detail: PublicTaskDetail) => ({
    ...detail, workTask: { ...detail.workTask, task: { ...detail.workTask.task, calledProcess } }, emptyCompletion: { kind: "calledVersionUnknown" },
  }) as PublicTaskDetail;
  const text = render(of(claimed)).replaceAll(/<!-- -->|<\/?code>/gu, "");
  assert.match(text, /This task belongs to version 3 of Check, and this platform does not have the file of that version\. The file may hold a form for the task, which this page cannot show\./u);
  assert.match(text, /have an operator add the file again under Definitions/u);
  assert.doesNotMatch(text, /asks for no entries/u);
});
