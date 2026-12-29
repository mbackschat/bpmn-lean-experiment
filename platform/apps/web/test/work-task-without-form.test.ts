/** What a person sees and sends for a task that has no form. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { CompletionRefusalReason } from "@bpmn-lean/platform-contracts";
import type { PublicTaskDetail, WorkCompletionResult } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { TaskDetailCurrentness } from "../src/task-detail-reading.ts";
import { createRetainedCompletionOperation, resolveCompletionResult, WorkCompletionViewKind } from "../src/work-completion-operation.ts";
import type { WorkCompletionView } from "../src/work-completion-operation.ts";
import { rejectedCompletionMessage } from "../src/work-completion-refusal.ts";
import type { WorkTaskFormProps } from "../src/work-task-detail-workspace.tsx";

const { WorkTaskForm } = await load<{ WorkTaskForm: ComponentType<WorkTaskFormProps> }>("work-task-detail-workspace.tsx");
const { UnsupportedTasks, UnsupportedIncidents } = await load<Record<"UnsupportedTasks" | "UnsupportedIncidents", ComponentType<{ entries: readonly unknown[] }>>>("unsupported-entries.tsx");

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
  assert.match(render(unclaimed), /Claim this task before completing it\./u);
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
    const html = render({ ...detail, expectsEntries: true });
    assert.match(html, /The process model expects a value from this task and names no form for it, so nobody can complete it here\. Tell whoever maintains the process model/u);
    assert.doesNotMatch(html, />Complete task<|asks for no entries|Claim this task/u);
  }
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
    messageOf({ kind: "notTaken" }), messageOf({ kind: "processClosed" }),
  ];
  for (const message of messages) {
    assert.doesNotMatch(message, /entries|you entered|horter|horten|undefined/u);
    assert.equal(/tell whoever/iu.test(message), message.includes("Name action 7f3a to them"));
  }
  assert.match(semantic("rejected", "entriesExpected"), /^The process model expects a value at this point that this page has no field for\. Nothing was changed, and the task stays open\. Tell whoever maintains the process model/u);
  assert.match(semantic("rejected", "taskNotOpen"), /^This task is no longer open/u);
  assert.match(semantic("rolledBack"), /because a later step failed/u);
});

test("an open task with a form key says why it is not here and what can be done with it", () => {
  const hostingInstance = { processInstanceId: "process-1", definition: { processId: "Review_Process" } };
  const entries = [{ hostingInstance, entry: { processInstanceId: "process-1", elementId: "Review", reason: "formKey" } }];
  const html = renderToStaticMarkup(createElement(UnsupportedTasks, { entries }));
  assert.match(html, /It uses a form key, so its form and the entries it needs belong to another application/u);
  assert.match(html, /Nobody can claim or complete them here\. A program that knows the task can complete it, or you can cancel its Process instance under Operations, Process instances\./u);
  assert.doesNotMatch(renderToStaticMarkup(createElement(UnsupportedIncidents, { entries: [] })), /claim|cancel/u);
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
