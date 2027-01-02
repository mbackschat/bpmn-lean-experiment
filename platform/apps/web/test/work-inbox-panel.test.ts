import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { onlineManager, QueryClientProvider } from "@tanstack/react-query";
import { createElement, isValidElement } from "react";
import type { ComponentType, ReactElement, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { prerender } from "react-dom/static";
import { build } from "vite";

import type {
  PublicFormField,
  PublicFormValue,
  PublicTaskDetail,
  PublicWorkTask,
  WorkCompletionRequest,
  WorkCompletionResult,
} from "@bpmn-lean/platform-contracts";

import type { OpenWorkTaskProps } from "../src/open-work-task.tsx";
import { createRetainedCompletionOperation, resolveCompletionResult, submitRetainedCompletionOperation, WorkCompletionViewKind } from "../src/work-completion-operation.ts";
import type { WorkCompletionView } from "../src/work-completion-operation.ts";
import type { WorkInboxPanelProps } from "../src/work-inbox-panel.tsx";
import { createQueryClient } from "../src/query-client.ts";
import { TaskDetailCurrentness } from "../src/task-detail-reading.ts";
import type { WorkTaskDetailWorkspaceProps, WorkTaskFormProps } from "../src/work-task-detail-workspace.tsx";
import type { WorkTaskPageProps } from "../src/work-task-page.tsx";
import { workTaskRowId } from "../src/work-task-row.ts";
import { WorkApiError } from "../src/work-tasks-api.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";

const stylesSource = await readFile(
  new URL("../src/work-inbox.module.css", import.meta.url),
  "utf8",
);
const workTaskFrameSource = await readFile(
  new URL("../src/work-task-frame.tsx", import.meta.url),
  "utf8",
);
const workInboxSource = await readFile(
  new URL("../src/work-inbox-panel.tsx", import.meta.url),
  "utf8",
);
const dependencies = [
  "react/jsx-runtime",
  "react",
  "@tanstack/react-query",
  "@bpmn-lean/platform-ui-kit",
  "bpmn-js/lib/NavigatedViewer.js",
] as const;
const { WorkInboxPanel } = await loadBuiltModule("work-inbox-panel.tsx") as Readonly<{ WorkInboxPanel: ComponentType<WorkInboxPanelProps> }>;
const { OpenWorkTask } = await loadBuiltModule("open-work-task.tsx") as Readonly<{ OpenWorkTask: ComponentType<OpenWorkTaskProps> }>;
const detailModule = await loadBuiltModule("work-task-detail-workspace.tsx") as Readonly<{
  WorkTaskDetailWorkspace: ComponentType<WorkTaskDetailWorkspaceProps>;
  WorkTaskForm: (props: WorkTaskFormProps) => ReactElement<{ children: readonly ReactElement[] }>;
  initialFormValue: (field: PublicFormField) => PublicFormValue;
  selectedBooleanFormValue: (value: FormDataEntryValue | null) => boolean;
}>;
const { WorkTaskPage } = await loadBuiltModule("work-task-page.tsx") as Readonly<{
  WorkTaskPage: ComponentType<WorkTaskPageProps>;
}>;
const {
  WorkTaskDetailWorkspace,
  WorkTaskForm,
  initialFormValue,
  selectedBooleanFormValue,
} = detailModule;

async function loadBuiltModule(sourceName: string): Promise<unknown> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL(`../src/${sourceName}`, import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: {
        external: (id) => dependencies.includes(id as typeof dependencies[number]) ||
          id.includes("definition-diagram") || id.includes("bpmn-viewer") ||
          id.includes("bpmn-js-factory"),
        output: { inlineDynamicImports: true },
      },
    },
  });
  if (Array.isArray(built) || !("output" in built)) {
    throw new Error(`Unexpected ${sourceName} build result.`);
  }
  const chunk = built.output.find((entry) => entry.type === "chunk" && entry.isEntry);
  if (chunk === undefined || chunk.type !== "chunk") {
    throw new Error(`${sourceName} test bundle is missing.`);
  }
  let runnable = chunk.code.replace(
    /import \{ BpmnDiagramMarkerKind \} from ['"][^'"]+['"];/u,
    'const BpmnDiagramMarkerKind = { Selected: "selected" };',
  );
  for (const dependency of dependencies) {
    runnable = runnable.replaceAll(
      `'${dependency}'`,
      JSON.stringify(import.meta.resolve(dependency)),
    );
    runnable = runnable.replaceAll(
      `"${dependency}"`,
      JSON.stringify(import.meta.resolve(dependency)),
    );
  }
  return import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`);
}

const task: PublicWorkTask = {
  task: {
    id: { processInstanceId: "called-1", elementId: "Review", activation: 1 },
    name: "Review request",
    state: "active",
    metadata: {
      assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
      form: { fields: [{ key: "approved", type: "boolean" }] },
    },
  },
  hostingInstance: {
    processInstanceId: "host-1",
    definition: {
      processId: "Review_Process",
      version: 1,
      source: {
        kind: "bpmnSource",
        id: "review.bpmn",
        sha256: "a".repeat(64),
        byteLength: 42,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      semanticProfile: "metadata-profile",
      sourceOverlay: null,
      startCapabilities: { messageStarts: [], timerStarts: [] },
    },
  },
  claimGeneration: 0,
  claim: null,
  claimableByCurrentActor: true,
};

test("renders one global task inbox through TanStack Query and native table semantics", () => {
  const client = createQueryClient();
  client.setQueryData(["work", "tasks"], { tasks: [task] });
  const html = renderToStaticMarkup(createElement(QueryClientProvider, {
    client,
    children: createElement(WorkInboxPanel, {
      api: inertApi(),
      createActionId: () => "action-1",
    }),
  }));

  assert.match(html, />Tasks</u);
  assert.match(html, /<table[^>]*aria-label="Current tasks"/u);
  assert.match(html, /Review request/u);
  assert.match(html, /Review_Process/u);
  assert.match(html, /reviewers/u);
  assert.match(html, />Claim</u);
  assert.doesNotMatch(html, /workflow|run id|task queue|event history/iu);
});

test("a task for which the model names no group says so in the group's place", () => {
  const { metadata: _, ...bare } = task.task;
  const client = createQueryClient();
  client.setQueryData(["work", "tasks"], { tasks: [{ ...task, task: bare }] });
  const markup = renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(WorkInboxPanel, { api: inertApi(), createActionId: () => "action-1" }) }));
  assert.match(markup, />The model names no group</u);
  assert.doesNotMatch(markup, /Unavailable/u);
});

test("names in each row the instance its task belongs to, and the called one the task is in where that is another", () => {
  const client = createQueryClient();
  const own = { ...task, task: { ...task.task, id: { ...task.task.id, processInstanceId: "host-2" } }, hostingInstance: { ...task.hostingInstance, processInstanceId: "host-2" } };
  const ofFile = { ...task, task: { ...task.task, id: { ...task.task.id, elementId: "Other" }, calledProcess: { processId: "Credit", version: 1, sourceSha256: "c".repeat(64) } } };
  client.setQueryData(["work", "tasks"], { tasks: [task, own, ofFile] });
  const html = renderToStaticMarkup(createElement(QueryClientProvider, {
    client,
    children: createElement(WorkInboxPanel, { api: inertApi(), createActionId: () => "action-1" }),
  }));
  const cells = [...html.matchAll(/data-label="Process instance"[^>]*>(.*?)<\/td>/gu)].map(([, cell]) => cell!.replaceAll(/<[^>]*>/gu, ""));
  assert.deepEqual(cells, ["host-1 in called instance called-1", "host-2", "host-1 in called instance called-1 of process Credit"]);
});

test("shows the business keys as lines of their own below the instances, which stay named", () => {
  const client = createQueryClient();
  const keyed = { ...task, businessKeys: { thisProcess: { processId: "Check credit", businessKey: "K-88" }, originalProcess: { processId: "Order", businessKey: "4711" } } };
  client.setQueryData(["work", "tasks"], { tasks: [keyed] });
  const html = renderToStaticMarkup(createElement(QueryClientProvider, {
    client,
    children: createElement(WorkInboxPanel, { api: inertApi(), createActionId: () => "action-1" }),
  }));
  const cell = /data-label="Process instance"[^>]*>(.*?)<\/td>/u.exec(html)?.[1];
  assert.deepEqual(cell?.split(/<[^>]*>/u).filter((text) => text !== ""),
    ["host-1", " in called instance ", "called-1", "This process · Check credit · K-88", "Original process · Order · 4711"]);
});

test("reflows the task row without horizontal scrolling", () => {
  const client = createQueryClient();
  client.setQueryData(["work", "tasks"], { tasks: [task] });
  const html = renderToStaticMarkup(createElement(QueryClientProvider, {
    client,
    children: createElement(WorkInboxPanel, {
      api: inertApi(),
      createActionId: () => "action-1",
    }),
  }));

  for (const label of ["Task", "Process", "Process instance", "Priority", "Candidate group", "Claim", "Action"]) {
    assert.match(html, new RegExp(`data-label="${label}"`, "u"));
  }
  assert.doesNotMatch(stylesSource, /:global\(/u);
  assert.doesNotMatch(stylesSource, /overflow-x:\s*(?:auto|scroll)/u);
});

test("renders a selected task as a full content workspace without the inbox table", () => {
  const detail = claimedBooleanDetail();
  const html = renderToStaticMarkup(createElement(WorkTaskDetailWorkspace, {
    completionView: { kind: WorkCompletionViewKind.Idle },
    detail,
    currentness: TaskDetailCurrentness.Current,
    onComplete: () => undefined,
    onReadAgain: () => undefined,
    task: detail.workTask,
  }));

  assert.match(html, /Review request/u);
  assert.match(html, /aria-label="Task detail views"[^>]*role="tablist"/u);
  assert.match(html, /aria-selected="true"[^>]*role="tab"[^>]*>Form</u);
  assert.match(html, /role="tab"[^>]*>Details</u);
  assert.match(html, /Complete task/u);
  assert.doesNotMatch(html, /<table/u);
});

test("keeps completion unavailable until the current actor owns the claim", () => {
  const detail: PublicTaskDetail = {
    ...claimedBooleanDetail(),
    workTask: task,
  };
  const html = renderToStaticMarkup(createElement(WorkTaskDetailWorkspace, {
    completionView: { kind: WorkCompletionViewKind.Idle },
    detail,
    currentness: TaskDetailCurrentness.Current,
    onComplete: () => undefined,
    onReadAgain: () => undefined,
    task,
  }));

  assert.match(html, /role="status".*Nobody holds this task now: it was given back, or an operator freed it\. What you entered is still on this page/u);
  assert.match(html, /approved/u, "the form stays, and with it what was entered");
  assert.doesNotMatch(html, /Complete task/u);
  assert.throws(
    () => createRetainedCompletionOperation(
      detail,
      { kind: "boolean", value: true },
      () => "must-not-mint",
    ),
    /current actor must claim the task before completion/u,
  );
});

test("keeps the selected task inside the named Tasks workspace region", () => {
  assert.match(workTaskFrameSource, /<section className=\{styles\.panel\} aria-label="Tasks">/u);
  assert.match(workInboxSource, /around=\{\(state\) => <WorkTaskFrame /u);
});

test("renders Boolean as an explicit true-false choice and string as text without coercion", () => {
  const booleanField = {
    key: "approved",
    type: "boolean",
    currentValue: { kind: "boolean", value: false },
    compatibility: "compatible",
  } as const satisfies PublicFormField;
  const booleanDetail: PublicTaskDetail = {
    workTask: { ...task, claim: { actorId: "demo-user", generation: 1 } },
    form: { fields: [booleanField], valueVersions: ["1"] },
  };
  const stringField = {
    key: "decision",
    type: "string",
    currentValue: { kind: "string", value: "false" },
    compatibility: "compatible",
  } as const satisfies PublicFormField;
  const stringDetail: PublicTaskDetail = {
    ...booleanDetail,
    form: { fields: [stringField], valueVersions: ["1"] },
  };

  const booleanHtml = renderToStaticMarkup(createElement(WorkTaskForm, {
    detail: booleanDetail,
    completionView: { kind: WorkCompletionViewKind.Idle },
    onComplete: async () => undefined,
    currentness: TaskDetailCurrentness.Current,
    onReadAgain: () => undefined,
  }));
  const stringHtml = renderToStaticMarkup(createElement(WorkTaskForm, {
    detail: stringDetail,
    completionView: { kind: WorkCompletionViewKind.Idle },
    onComplete: async () => undefined,
    currentness: TaskDetailCurrentness.Current,
    onReadAgain: () => undefined,
  }));

  assert.equal(booleanHtml.match(/type="radio"/gu)?.length, 2);
  const falseInput = booleanHtml.match(/<input(?=[^>]*value="false")(?=[^>]*checked)[^>]*>/u);
  assert.notEqual(falseInput, null);
  assert.match(booleanHtml, />False</u);
  assert.match(booleanHtml, />True</u);
  assert.match(stringHtml, /name="decision"/u);
  assert.match(stringHtml, /value="false"/u);
  assert.match(stringHtml, /Room for 8,187 more characters, fewer/u);
  assert.deepEqual(initialFormValue(booleanField), {
    kind: "boolean",
    value: false,
  });
  assert.deepEqual(initialFormValue(stringField), {
    kind: "string",
    value: "false",
  });
});

/** The open generated form over the one field `field`, with everything a person can do to it. */
function generatedForm(field: PublicFormField, version = "1") {
  const detailOf = (shown: PublicFormField, valueVersion: string): PublicTaskDetail => ({
    workTask: { ...task, claim: { actorId: "demo-user", generation: 1 } }, form: { fields: [shown], valueVersions: [valueVersion] },
  });
  let detail = detailOf(field, version);
  const sent: unknown[] = [];
  const page = pageOf(() => {
    const drawn = WorkTaskForm({ detail, completionView: { kind: WorkCompletionViewKind.Idle }, onComplete: (value) => { sent.push(value); },
      currentness: TaskDetailCurrentness.Current, onReadAgain: () => undefined });
    const { props, type } = drawn.props.children[1] as ReactElement<object, (props: object) => ReactElement<FormElementProps>>;
    return type(props);
  });
  const props = (isMeant: (props: FormElementProps) => boolean) => elementsOf(page.result).find(isMeant) ?? assert.fail("no such control is shown");
  return {
    sent,
    get html() { return renderToStaticMarkup(page.result); },
    read: (shown: PublicFormField, valueVersion: string) => {
      detail = detailOf(shown, valueVersion);
      page.draw();
      // What an effect of the first drawing changed.
      page.draw();
    },
    enter: (value: unknown) => { props(({ name, onChange }) => name === field.key && onChange !== undefined).onChange!(value); page.draw(); },
    /** Chooses *Remove the stored value*, or with `undefined` to keep it after all. */
    decide: (value: null | undefined) => { props(({ reason }) => reason !== undefined).onChange!(value); page.draw(); },
    /** Submits with what the browser holds in the field, which this page does not draw. */
    press: () => {
      const { value } = props(({ name }) => name === field.key);
      const held = globalThis.FormData;
      globalThis.FormData = class extends held { constructor() { super(); if (value !== null) this.set(field.key, String(value)); } } as typeof FormData;
      try { page.result.props.onSubmit!({ preventDefault: () => undefined, currentTarget: undefined }); } finally { globalThis.FormData = held; }
      page.draw();
    },
  };
}

type FormElementProps = Readonly<{ children?: ReactNode; name?: string; onChange?: (value: unknown) => void; onSubmit?: (event: object) => void; reason?: string; value?: unknown }>;

function elementsOf(node: ReactNode): readonly FormElementProps[] {
  if (Array.isArray(node)) return node.flatMap(elementsOf);
  return isValidElement<FormElementProps>(node) ? [node.props, ...elementsOf(node.props.children)] : [];
}

const decision = (value: string) => ({ key: "decision", type: "string", currentValue: { kind: "string", value }, compatibility: "compatible" }) as const satisfies PublicFormField;

test("the generated form follows a value that another step changed, tells both and is submitted by a second press", () => {
  const page = generatedForm(decision("low"));
  page.read(decision("high"), "2");
  assert.match(page.html, /value="high"/u);
  assert.match(page.html, /When you opened it: “low”\. Stored now: “high”\./u);
  page.press();
  assert.equal(page.sent.length, 0);
  assert.match(page.html, /role="alert">decision was changed while you had this form open/u);
  page.press();
  assert.deepEqual(page.sent, [{ kind: "string", value: "high" }]);
});

test("the generated form names what an own entry replaces, and stops once more for each change before the second press", () => {
  const page = generatedForm(decision("low"));
  assert.ok(page.html.includes("If something this action asks you to decide on or replace has changed, we show you before you proceed."));
  page.enter("mine");
  page.read(decision("high"), "2");
  assert.match(page.html, /Submitting replaces “high” with “mine”\.[^]*>Keep “high”</u);
  page.press();
  page.read(decision("higher"), "3");
  page.press();
  assert.equal(page.sent.length, 0);
  page.press();
  assert.deepEqual(page.sent, [{ kind: "string", value: "mine" }]);
});

test("the generated form asks what becomes of a value that it can show neither before nor after its change", () => {
  const hidden = { key: "decision", type: "string", currentValue: { kind: "unsupported" }, compatibility: "incompatible" } as const satisfies PublicFormField;
  for (const [choose, submitted] of [
    [(page: ReturnType<typeof generatedForm>) => { page.decide(undefined); }, { kind: "kept" }],
    [(page: ReturnType<typeof generatedForm>) => { page.decide(null); }, { kind: "null" }],
    [(page: ReturnType<typeof generatedForm>) => { page.enter("mine"); }, { kind: "string", value: "mine" }],
  ] as const) {
    const page = generatedForm(hidden);
    page.read(hidden, "2");
    assert.match(page.html, /neither the value it opened with nor the one stored now[^]*>Keep what is stored now<[^]*>Remove the stored value</u);
    page.press();
    page.press();
    assert.equal(page.sent.length, 0, "a second press is no comparison");
    assert.match(page.html, /role="alert">[^<]*Choose at the field what becomes of the one stored now/u);
    choose(page);
    page.press();
    assert.deepEqual(page.sent, [submitted]);
  }
});

test("a text that is entered in the generated form and then erased is submitted like one that stayed blank", () => {
  const blank = { ...decision(""), currentValue: { kind: "absent" } } as const;
  const [untouched, erased] = [generatedForm(blank), generatedForm(blank)];
  erased.enter("typed");
  erased.enter("");
  for (const page of [untouched, erased]) page.press();
  assert.deepEqual(erased.sent, untouched.sent);
  assert.deepEqual(erased.sent, [{ kind: "string", value: "" }]);
});

test("requires a Boolean choice without defaulting absent or null to false", () => {
  for (const currentValue of [{ kind: "absent" }, { kind: "null" }] as const) {
    const detail: PublicTaskDetail = {
      workTask: { ...task, claim: { actorId: "demo-user", generation: 1 } },
      form: { fields: [{
        key: "approved",
        type: "boolean",
        currentValue,
        compatibility: "compatible",
      }], valueVersions: ["1"] },
    };
    const html = renderToStaticMarkup(createElement(WorkTaskForm, {
      detail,
      completionView: { kind: WorkCompletionViewKind.Idle },
      onComplete: async () => undefined,
      currentness: TaskDetailCurrentness.Current,
      onReadAgain: () => undefined,
    }));
    assert.equal(html.match(/type="radio"/gu)?.length, 2);
    assert.doesNotMatch(html, /checked/u);
    const radioInputs = html.match(/<input[^>]*type="radio"[^>]*>/gu) ?? [];
    assert.equal(radioInputs.length, 2);
    assert.equal(radioInputs.every((input) => input.includes("required")), true);
  }
});

test("a stored value that the generated field cannot show is told beside it and stays, is replaced or is removed", () => {
  for (const [type, currentValue, told, entry] of [
    ["string", { kind: "boolean", value: false }, "False, which is not a text.", "yes"],
    ["boolean", { kind: "string", value: "false" }, "“false”, which is neither true nor false.", true],
    ["string", { kind: "unsupported" }, "a value that a form cannot show.", "yes"],
  ] as const) {
    const page = generatedForm({ key: "approved", type, currentValue, compatibility: "incompatible" } as PublicFormField);
    assert.ok(page.html.includes(`Stored here: ${told} If you enter nothing, it stays.`), page.html);
    assert.doesNotMatch(page.html, /checked|value="(?:false|False)"[^>]*type="text"/u);
    page.press();
    page.decide(null);
    assert.match(page.html, /It is removed if you submit\.[^]*Keep the stored value/u);
    page.press();
    page.decide(undefined);
    page.press();
    page.enter(entry);
    page.press();
    assert.deepEqual(page.sent, [{ kind: "kept" }, { kind: "null" }, { kind: "kept" }, { kind: type, value: entry }]);
  }
});

test("decodes only an explicit Boolean form choice", () => {
  assert.equal(selectedBooleanFormValue("true"), true);
  assert.equal(selectedBooleanFormValue("false"), false);
  assert.throws(() => selectedBooleanFormValue(null), /Choose true or false/u);
  assert.throws(() => selectedBooleanFormValue("on"), /Choose true or false/u);
});

test("uses the complete hosting and semantic occurrence as table row identity", () => {
  assert.equal(
    workTaskRowId(task),
    JSON.stringify(["host-1", "called-1", "Review", 1]),
  );
});

test("omits the inbox table when the current actor snapshot is empty", () => {
  const client = createQueryClient();
  client.setQueryData(["work", "tasks"], { tasks: [] });
  const html = renderToStaticMarkup(createElement(QueryClientProvider, {
    client,
    children: createElement(WorkInboxPanel, { api: inertApi() }),
  }));

  assert.match(html, /No current tasks\./u);
  assert.doesNotMatch(html, /<table/u);
});

test("an inbox whose only open task cannot be shown says so with step and reason, never that it is empty", () => {
  const client = createQueryClient();
  const unsupported = { hostingInstance: task.hostingInstance, entry: { processInstanceId: "called-1", elementId: "Approve", reason: "candidateUsers" } };
  client.setQueryData(["work", "tasks"], { tasks: [], unsupportedTasks: [unsupported, unsupported] });
  const html = renderToStaticMarkup(createElement(QueryClientProvider, {
    client,
    children: createElement(WorkInboxPanel, { api: inertApi() }),
  }));

  assert.doesNotMatch(html, /No current tasks/u);
  assert.match(html, /Open tasks that cannot be shown here/u);
  assert.match(html, /Review_Process.*host-1.*Approve.*in called instance.*called-1.*It names candidate users/su);
  assert.equal(html.match(/It names candidate users/gu)?.length, 2);
});

test("an incomplete inbox says so beside its tasks, and never that it is empty; it names instances only when it is told them", () => {
  const sinceEpochMs = Date.UTC(2026, 11, 27, 12);
  const causes = [{ cause: "unanswered", processInstances: 1, sinceEpochMs }, { cause: "unreadable", processInstances: 2, sinceEpochMs }];
  const render = (snapshot: object) => {
    const client = createQueryClient();
    client.setQueryData(["work", "tasks"], snapshot);
    return renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(WorkInboxPanel, { api: inertApi() }) }));
  };
  const empty = render({ tasks: [], unread: { causes } });
  assert.match(empty, /This list is incomplete/u);
  assert.match(empty, /1 Process instance does not answer, since .*2026-12-27T12:00:00\.000Z/su);
  assert.match(empty, /The state of 2 Process instances cannot be read/u);
  assert.doesNotMatch(empty, /No current tasks|<table/u);

  const instances = [{ hostingInstance: task.hostingInstance, cause: "unanswered", sinceEpochMs }];
  const operations = render({ tasks: [task], unread: { causes, instances } });
  assert.match(operations, /Process instances that could not be read.*host-1.*It does not answer/su);
  assert.ok(operations.indexOf("This list is incomplete") < operations.indexOf("Current tasks"), "the note stands above the tasks");
  assert.doesNotMatch(operations, /are named/u);
  assert.ok(render({ tasks: [], unread: { causes, instances, omittedInstances: 2 } }).replaceAll("<!-- -->", "")
    .includes("1 of 3 are named: those that could not be read for the longest time."));
  for (const [unnamed, told] of [[1, "The platform cannot read its record of 1 of them, so it cannot be named here."], [2, "The platform cannot read its records of 2 of them, so they cannot be named here."]]) {
    const html = render({ tasks: [], unread: { causes, unnamed } });
    assert.ok(html.replaceAll("<!-- -->", "").includes(String(told)));
    assert.doesNotMatch(html, /damaged/u, "the page cannot tell damage from a mistake in the program");
  }
});

test("instances whose reading is to come are told in a line behind the tasks, without alarm, table or time", () => {
  const sinceEpochMs = Date.UTC(2026, 11, 28, 12);
  const render = (snapshot: object) => {
    const client = createQueryClient();
    client.setQueryData(["work", "tasks"], snapshot);
    return renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(WorkInboxPanel, { api: inertApi() }) })).replaceAll("<!-- -->", "");
  };
  const yet = (processInstances: number) => ({ cause: "notReadYet", processInstances, sinceEpochMs });
  const checking = "Checking 1 Process instance for new tasks.";
  const empty = render({ tasks: [], unread: { causes: [yet(1)] } });
  assert.ok(empty.includes(checking));
  assert.doesNotMatch(empty, /No current tasks|incomplete|not been read|role="(?:status|alert)"|<time/u);
  const operations = render({ tasks: [task], unread: { causes: [yet(2)] } });
  assert.ok(operations.indexOf("Current tasks") < operations.indexOf("Updating 2 Process instances. Some entries may have changed."), "the tasks stay in their place when the line comes and goes");
  assert.doesNotMatch(operations, /incomplete|could not be read/u);
  const both = render({ tasks: [task], unread: {
    causes: [yet(1), { cause: "unanswered", processInstances: 1, sinceEpochMs }], instances: [{ hostingInstance: task.hostingInstance, cause: "unanswered", sinceEpochMs }],
  } });
  assert.match(both, /This list is incomplete[\s\S]*1 Process instance does not answer/u);
  assert.ok(both.includes("Updating 1 Process instance. Some entries may have changed."));
  const completed = { causes: [{ cause: "taskCompleted", processInstances: 1, sinceEpochMs }] };
  assert.doesNotMatch(render({ tasks: [task], unread: completed }), /Updating|Checking|incomplete/u, "the line does not come and go with everybody's work");
  const last = render({ tasks: [], unread: completed });
  assert.ok(last.includes(checking), "whoever completed the last task learns that the next one may follow");
  assert.doesNotMatch(last, /No current tasks|incomplete/u);
  const marked = render({ tasks: [{ ...task, mayBeOver: true }, { ...task, task: { ...task.task, id: { ...task.task.id, activation: 2 } } }], unread: completed });
  const line = "This task may no longer be open. The platform checks that when you select";
  assert.equal(marked.split(line).length, 2, "the task beside the completed one says it of itself alone");
  const [unclaimed, claimed] = [null, { actorId: "reviewer", generation: 1 }].map((claim) => render({ tasks: [{ ...task, claim, mayBeOver: true }], unread: completed }));
  assert.ok(unclaimed!.includes(`${line} Claim.`) && />Claim<\/button>/u.test(unclaimed!), "it names the button that the row has");
  assert.ok(claimed!.includes(`${line} Edit task.`) && />Edit task<\/button>/u.test(claimed!));
});

test("the inbox looks again five seconds after each answer while it is seen, and tells a list that cannot be read once, with its tasks in place", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: Date.UTC(2026, 11, 28, 12) });
  const browser = visibleBrowser(t);
  let [reads, isAway] = [0, false];
  const api = { ...inertApi(), listTasks: async () => {
    reads += 1;
    if (isAway) throw new Error("The current Work snapshot is unavailable.");
    return { tasks: [task] };
  } };
  const client = createQueryClient();
  const page = pageOf(() => (WorkInboxPanel as (props: WorkInboxPanelProps) => ReactElement)({ api }), (inner) => createElement(QueryClientProvider, { client, children: inner }));
  const pass = async (ms: number) => { t.mock.timers.tick(ms); await page.settle(); t.mock.timers.tick(0); await page.settle(); };
  const html = () => browser.markup(page.result).replaceAll("<!-- -->", "");
  await pass(0);
  assert.equal(reads, 1);
  await pass(5_000);
  assert.equal(reads, 2);
  browser.look(false);
  await pass(60_000);
  assert.equal(reads, 2, "nobody sees it");
  browser.look(true);
  await pass(0);
  assert.equal(reads, 3, "whoever comes back sees what is so now");
  isAway = true;
  // A browser that takes itself for offline still asks, since else nobody would learn that the list is old.
  onlineManager.setOnline(false);
  await pass(5_000);
  assert.doesNotMatch(html(), /could not be read again|role="alert"/u, "one failure passes unnoticed");
  await pass(5_000);
  const line = /This list could not be read again since <time dateTime="2026-12-28T12:01:05\.000Z">/iu;
  for (let again = 0; again < 2; again += 1) {
    assert.match(html(), line);
    assert.match(html(), /Review request/u);
    assert.doesNotMatch(html(), /role="alert"/u);
    await pass(5_000);
  }
  isAway = false;
  onlineManager.setOnline(true);
  await pass(5_000);
  assert.doesNotMatch(html(), /could not be read again/u);
  page.leave();
});

test("tasks that are minutes old are told so while the list is read, and as not read again from the first failure", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: Date.UTC(2026, 11, 28, 12) });
  const browser = visibleBrowser(t);
  let next: Promise<void> | null = null;
  let isAway = false;
  const api = { ...inertApi(), listTasks: async () => {
    await next;
    if (isAway) throw new Error("The current Work snapshot is unavailable.");
    return { tasks: [task] };
  } };
  const client = createQueryClient();
  const draw = () => pageOf(() => (WorkInboxPanel as (props: WorkInboxPanelProps) => ReactElement)({ api }), (inner) => createElement(QueryClientProvider, { client, children: inner }));
  let page = draw();
  const pass = async (ms: number) => { t.mock.timers.tick(ms); await page.settle(); t.mock.timers.tick(0); await page.settle(); };
  const html = () => browser.markup(page.result).replaceAll("<!-- -->", "");
  await pass(0);
  const old = /_note_[^"]*" role="status">This list is from <time[^>]*>[^<]*<\/time>\. It is being read again…<\/p>/iu;
  assert.doesNotMatch(html(), old);
  // Whoever comes back from another page of the application begins the reading in another way than from another tab of the browser.
  for (const fromAnotherPage of [false, true]) {
    if (fromAnotherPage) page.leave();
    else browser.look(false);
    t.mock.timers.tick(4 * 60_000);
    const answer = Promise.withResolvers<void>();
    [next, isAway] = [answer.promise, true];
    if (fromAnotherPage) page = draw();
    else browser.look(true);
    await pass(0);
    assert.match(html(), old);
    assert.doesNotMatch(html(), /could not be read again/u);
    answer.resolve();
    await pass(0);
    assert.doesNotMatch(html(), old);
    assert.match(html(), /This list could not be read again since/u);
    [next, isAway] = [null, false];
    await pass(5_000);
    assert.doesNotMatch(html(), /could not be read again/u);
  }
  page.leave();
});

test("a list that the person asked for and did not get is told at once, and one that never came by its reason", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: Date.UTC(2026, 11, 28, 12) });
  const browser = visibleBrowser(t);
  for (const known of [true, false]) {
    const client = createQueryClient();
    if (known) client.setQueryData(["work", "tasks"], { tasks: [task] });
    const api = { ...inertApi(), listTasks: async () => { throw new Error("The current Work snapshot is unavailable."); } };
    const page = pageOf(() => (WorkInboxPanel as (props: WorkInboxPanelProps) => ReactElement)({ api }), (inner) => createElement(QueryClientProvider, { client, children: inner }));
    const settle = async () => { for (let turn = 0; turn < 3; turn += 1) { t.mock.timers.tick(0); await page.settle(); } };
    await settle();
    const html = () => browser.markup(page.result);
    if (known) {
      assert.doesNotMatch(html(), /could not be read again|role="alert"/u);
      const refresh = elementsOf(page.result).find(({ children }) => children === "Refresh") as Readonly<{ onPress: () => void }> | undefined;
      refresh!.onPress();
      await settle();
      assert.match(html(), /could not be read again since/u);
    } else {
      assert.match(html(), /role="alert"[^>]*>The current Work snapshot is unavailable\./u);
    }
    page.leave();
  }
});

test("an inbox whose platform lost records says how many above its tasks, and does not call itself empty", () => {
  const render = (snapshot: object) => {
    const client = createQueryClient();
    client.setQueryData(["work", "tasks"], snapshot);
    return renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(WorkInboxPanel, { api: inertApi() }) })).replaceAll("<!-- -->", "");
  };
  const line = "The platform lost its record of 1 Process instance and cannot tell which. Its tasks may be missing here. Operators find on the Incidents page what can be done.";
  const empty = render({ tasks: [], lostRecords: 1 });
  assert.ok(empty.includes(line));
  assert.doesNotMatch(empty, /No current tasks/u);
  const html = render({ tasks: [task], lostRecords: 1 });
  assert.ok(html.indexOf(line) < html.indexOf("Current tasks"));
});

test("an inbox that lacks instances without a record says so above its tasks, sends nobody to a page, and does not call itself empty", () => {
  const render = (snapshot: object) => {
    const client = createQueryClient();
    client.setQueryData(["work", "tasks"], snapshot);
    return renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(WorkInboxPanel, { api: inertApi() }) }));
  };
  const line = "The platform found Process instances in the engine that it has not taken up. Their tasks may be missing here. Operators find more about them on the Incidents page.";
  const empty = render({ tasks: [], unrecordedInstances: true });
  assert.ok(empty.includes(line));
  assert.doesNotMatch(empty, /No current tasks|role="alert"|<a /u);
  const some = render({ tasks: [task], unrecordedInstances: true });
  assert.ok(some.indexOf(line) < some.indexOf("Current tasks") && some.includes(line));
  assert.ok(!render({ tasks: [task] }).includes("not taken up"));
});

test("falls back to the collection heading when the selected task disappears", () => {
  assert.match(
    workInboxSource,
    /taskButtonRefs\.current\.get\(taskId\) \?\? null;[\s\S]*taskButton \?\? collectionHeadingRef\.current/u,
  );
});

test("retains one immutable action and byte-equivalent request after transport failure", async () => {
  const detail = claimedBooleanDetail();
  let minted = 0;
  const operation = createRetainedCompletionOperation(
    detail,
    { kind: "boolean", value: true },
    () => `completion-${++minted}`,
  );
  const calls: Readonly<{ actionId: string; requestJson: string }>[] = [];
  const api = {
    complete: async (actionId: string, request: WorkCompletionRequest) => {
      calls.push({ actionId, requestJson: JSON.stringify(request) });
      if (calls.length === 1) throw new Error("response lost after capture");
      return committedResult(actionId);
    },
  };

  await assert.rejects(
    submitRetainedCompletionOperation(api, operation),
    /response lost after capture/u,
  );
  assert.deepEqual(
    await submitRetainedCompletionOperation(api, operation),
    committedResult(operation.actionId),
  );
  assert.equal(minted, 1);
  assert.deepEqual(calls, [calls[0], calls[0]]);
  assert.equal(Object.isFrozen(operation), true);
  assert.equal(Object.isFrozen(operation.request), true);
  assert.equal("submittedValues" in operation.request, true);
  if ("submittedValues" in operation.request) {
    assert.equal(Object.isFrozen(operation.request.submittedValues), true);
  }
});

test("keeps indeterminate detail controlled and retries the exact retained operation", async () => {
  const detail = claimedBooleanDetail();
  const operation = createRetainedCompletionOperation(
    detail,
    { kind: "boolean", value: true },
    () => "completion-indeterminate",
  );
  const indeterminate = {
    state: "indeterminate",
    actionId: operation.actionId,
    taskId: task.task.id,
  } as const satisfies WorkCompletionResult;
  const resolution = resolveCompletionResult(operation, indeterminate);
  const calls: string[] = [];
  const api = {
    complete: async (actionId: string, request: WorkCompletionRequest) => {
      calls.push(`${actionId}:${JSON.stringify(request)}`);
      return calls.length === 1 ? indeterminate : committedResult(actionId);
    },
  };

  assert.deepEqual(resolution.operation, { ...operation, submittedBefore: true, isHeld: true });
  assert.equal(resolution.closeDetail, false);
  assert.equal(resolution.view.kind, WorkCompletionViewKind.Indeterminate);
  await submitRetainedCompletionOperation(api, operation);
  await submitRetainedCompletionOperation(api, resolution.operation!);
  assert.deepEqual(calls, [calls[0], calls[0]]);

  const html = renderPage(resolution.view, detail);
  assert.match(html, />The completion was sent, and it is not known yet whether the engine took it\. The platform goes on by itself, at the latest after its next start at which the engine answers\. Ask again how it stands: nothing is done twice\.</u);
  assert.match(html, />Ask again</u);
  assert.doesNotMatch(html, /indeterminate|Retry/u);
  assert.match(html, /approved/u);
});

test("clears a committed operation and closes detail while rendering rejection honestly", async () => {
  const detail = claimedBooleanDetail();
  const operation = createRetainedCompletionOperation(
    detail,
    { kind: "boolean", value: true },
    () => "completion-terminal",
  );
  const committed = resolveCompletionResult(
    operation,
    committedResult(operation.actionId),
  );
  assert.equal(committed.operation, null);
  assert.equal(committed.closeDetail, true);

  for (const engineResult of [
    { kind: "semantic", outcome: "rolledBack" },
    { kind: "processClosed" },
  ] as const) {
    const rejectedResult = {
      state: "rejected",
      actionId: operation.actionId,
      taskId: task.task.id,
      engineResult,
    } as const satisfies WorkCompletionResult;
    const rejected = resolveCompletionResult(operation, rejectedResult);
    assert.equal(rejected.operation, null);
    assert.equal(rejected.closeDetail, false);
    const html = renderPage(rejected.view, detail);
    assert.match(html, /Your completion was not taken|The task was not completed/u);
    assert.doesNotMatch(html, /Completion committed/u);
  }
});

test("tells the user that an instance which waits for a service took nothing, and when the task can be completed", async () => {
  const detail = claimedBooleanDetail();
  const operation = createRetainedCompletionOperation(detail, { kind: "boolean", value: true }, () => "completion-waits");
  const { operation: retained, closeDetail, view } = resolveCompletionResult(operation, {
    state: "rejected", actionId: operation.actionId, taskId: task.task.id, engineResult: { kind: "notTaken", waitsForService: true },
  });
  assert.deepEqual([retained, closeDetail], [null, false]);
  const html = renderPage(view, detail);
  assert.match(html, /This instance waits for a service and has done very much meanwhile\. Nothing was changed\. You can complete the task once all its services have answered\. If that takes long, tell an operator\./u);
  assert.match(html, />Complete task</u);
  assert.doesNotMatch(html, /busy|rejected/u);
});

test("tells the user plainly that a busy instance took nothing and lets the task be completed again", async () => {
  const detail = claimedBooleanDetail();
  const operation = createRetainedCompletionOperation(detail, { kind: "boolean", value: true }, () => "completion-busy");
  const { operation: retained, closeDetail, view } = resolveCompletionResult(operation, {
    state: "rejected",
    actionId: operation.actionId,
    taskId: task.task.id,
    engineResult: { kind: "notTaken" },
  });
  assert.equal(retained, null);
  assert.equal(closeDetail, false);
  const html = renderPage(view, detail);
  assert.match(html, /The Process instance is busy and did not take the completion\. Nothing was changed; you can complete the task again\. If this goes on, tell an operator\./u);
  assert.doesNotMatch(html, /service/u);
  assert.match(html, />Complete task</u);
  assert.doesNotMatch(html, /rejected/u);
});

const claimed = claimedBooleanDetail();
const refreshedDetails: Readonly<Record<string, PublicTaskDetail | null>> = {
  "as it was": claimed,
  unclaimed: { ...claimed, workTask: task },
  "claimed by another": { ...claimed, workTask: { ...task, claim: { actorId: "another-user", generation: 2 } } },
  "without its form": { ...claimed, form: null },
  "with an incompatible field": { ...claimed, form: { fields: [{
    key: "approved", type: "boolean", currentValue: { kind: "string", value: "yes" }, compatibility: "incompatible",
  }], valueVersions: ["2"] } },
  gone: null,
};
const completionViews: Readonly<Record<WorkCompletionView["kind"], WorkCompletionView>> = {
  idle: { kind: "idle" },
  submitting: { kind: "submitting" },
  transportFailed: { kind: "transportFailed" },
  indeterminate: { kind: "indeterminate" },
  notAccepted: { kind: "notAccepted", message: "Not accepted.", submitAgain: true },
  validationFailed: { kind: "validationFailed", issues: [] },
  rejected: { kind: "rejected", result: {
    state: "rejected", actionId: "action-1", taskId: task.task.id, engineResult: { kind: "processClosed" },
  } },
};

test("a closed way back always comes with what resolves the completion, whatever the task's details say", () => {
  assert.deepEqual(Object.keys(completionViews).sort(), Object.values(WorkCompletionViewKind).sort());
  for (const [kind, view] of Object.entries(completionViews)) {
    for (const [name, detail] of Object.entries(refreshedDetails)) {
      const html = renderPage(view, detail);
      const back = /<button[^>]*>← Back to tasks<\/button>/u.exec(html)?.[0];
      assert.ok(back !== undefined, `${kind}, ${name}`);
      const retry = /<button[^>]*>(?:Retry completion|Ask again)<\/button>/u.exec(html)?.[0];
      const resolves = (retry !== undefined && !/ disabled=/u.test(retry)) || html.includes("The completion is being submitted.");
      assert.equal(/ disabled=/u.test(back), resolves, `${kind}, ${name}`);
    }
  }
  assert.match(renderPage(completionViews.indeterminate, null), />Ask again</u);
  assert.match(renderPage(completionViews.transportFailed, null), />Retry completion</u);
  assert.match(renderPage(completionViews.transportFailed, null), />Completion delivery is unknown\. Retry the exact completion request\.</u);
  assert.match(renderPage(completionViews.notAccepted, refreshedDetails.unclaimed!), /Not accepted\./u);
});

test("a page whose first submission may still come says so beside every later outcome", () => {
  const page = (view: WorkCompletionView, earlierMayComplete: boolean) => renderToStaticMarkup(createElement(WorkTaskPage, {
    completionView: view, earlierMayComplete, onBack: () => undefined, onRetry: () => undefined, children: null,
  }));
  for (const view of Object.values(completionViews)) {
    assert.match(page(view, true), /it may still do so, as you sent it then/u);
    assert.doesNotMatch(page(view, false), /first submission/u);
  }
});

test("a form that an ended completion outdated cannot be submitted before the task is read again", () => {
  for (const view of [completionViews.idle, completionViews.notAccepted, completionViews.rejected]) {
    const checking = renderPage(view, claimed, TaskDetailCurrentness.Checking);
    assert.match(checking, /The task is being read again/u);
    assert.doesNotMatch(checking, />Complete task</u);
    assert.equal(checking.match(/<input[^>]*type="radio"[^>]*disabled=""/gu)?.length, 2);
    const unconfirmed = renderPage(view, claimed, TaskDetailCurrentness.Unconfirmed);
    assert.match(unconfirmed, />Read the task again</u);
    assert.doesNotMatch(unconfirmed, />Complete task</u);
    assert.match(renderPage(view, claimed), />Complete task</u);
  }
});

test("a link opens its task by its own identity, whatever the list holds", async (t) => {
  t.mock.method(globalThis, "fetch", async () => new Response("{}"));
  const link = workTaskRowId(task);
  const render = async (reading: PublicTaskDetail | null, search: string = link) => {
    const client = createQueryClient();
    client.setQueryData(["work", "tasks"], { tasks: [] });
    if (reading !== null) client.setQueryData(["work", "linked-task", search], reading);
    return await drawnWhole(createElement(QueryClientProvider, {
      client,
      children: createElement(WorkInboxPanel, {
        api: inertApi(),
        navigation: { search: { task: search }, navigate: () => undefined, retainSelection: () => undefined },
      }),
    }));
  };
  assert.match(await render(null), /Loading this task/u);
  assert.match(await render(null, "no-task"), /This task is unavailable/u);
  const free = await render({ workTask: { ...task, claim: null }, form: null });
  assert.match(free, /Nobody has claimed [^<]*\. Claim it to open it\./u);
  assert.match(free, />Claim</u);
  assert.match(await render({ workTask: { ...task, claim: { actorId: "demo-user", generation: 1 } }, form: null }), /Loading task detail/u);
  assert.match(await render({ workTask: { ...task, hostingInstance: { ...task.hostingInstance, processInstanceId: "another" } }, form: null }), /This task is unavailable/u);
  for (const page of [await render(null), await render(null, "no-task"), free]) assert.match(page, /← Back to tasks/u);
});

test("a task that is opened while its page cannot be loaded keeps the way back to the list, and another try stands in the same place", (t) => {
  const { markup } = visibleBrowser(t);
  t.mock.method(globalThis, "fetch", async () => { throw new TypeError("fetch failed"); });
  const client = createQueryClient();
  client.setQueryData(["work", "tasks"], { tasks: [{ ...task, claim: { actorId: "demo-user", generation: 1 } }] });
  const navigated: object[] = [];
  const page = pageOf(() => (WorkInboxPanel as (props: WorkInboxPanelProps) => ReactElement<Readonly<{ around: (state: ReactNode) => ReactElement<Readonly<{ onBack: () => void }>> }>>)({
    api: inertApi(), navigation: { search: { task: workTaskRowId(task), find: "review" }, navigate: (search) => { navigated.push(search); }, retainSelection: () => undefined },
  }), (children) => createElement(QueryClientProvider, { client, children }));
  const told = page.result.props.around("This part of the page could not be loaded.");
  assert.match(markup(told), /← Back to tasks<\/button>This part of the page could not be loaded\./u);
  told.props.onBack();
  assert.deepEqual(navigated, [{ find: "review" }]);
  const loading = markup(createElement(QueryClientProvider, { client, children: page.result }));
  assert.match(loading, /← Back to tasks.*Loading this task…/u);
  page.leave();
  client.clear();
});

test("a task that could not be read at all offers to read it again, in the list's place and under a link", async () => {
  const detail = claimedBooleanDetail();
  const unread = new WorkApiError(503, "workSnapshotUnavailable", "This task cannot be read at the moment.");
  const gone = new WorkApiError(404, "notFound", "The Work task was not found.");
  for (const [listed, cause] of [[detail.workTask, unread], [null, unread], [detail.workTask, gone], [null, gone]] as const) {
    const client = createQueryClient();
    let readings = 0;
    const page = pageOf(() => (OpenWorkTask as (props: OpenWorkTaskProps) => ReactElement<WorkTaskPageProps>)({
      api: { getTask: async () => { readings += 1; if (readings === 1) throw cause; return detail; }, complete: async () => assert.fail("nothing is sent") },
      createActionId: () => "completion", rowId: workTaskRowId(detail.workTask), listed, claimError: null, isClaiming: false, earlierMayComplete: false,
      onEarlierMayComplete: () => undefined, onClaim: () => undefined, onBack: () => undefined, onCompleted: () => undefined,
    }), (children) => createElement(QueryClientProvider, { client, children }));
    const settle = async (): Promise<void> => {
      do {
        await new Promise((resolve) => setTimeout(resolve, 5));
        await page.settle();
      } while (client.isFetching() > 0);
      page.draw();
    };
    await settle();
    assert.equal(readings, 1);
    const again = elements(page.result).find((props) => props["onReadAgain"] !== undefined || props["children"] === "Read again");
    if (cause === gone) {
      assert.equal(again, undefined, "a task that is gone is gone however often it is read");
      page.leave();
      client.clear();
      continue;
    }
    assert.ok(again !== undefined, "nothing reads it again");
    (again["onReadAgain"] as (() => void) | undefined ?? again["onPress"] as () => void)();
    await settle();
    assert.ok(readings > 1);
    assert.ok(elements(page.result).some((props) => "onComplete" in props), "the form is shown");
    assert.ok(!elements(page.result).some((props) => props["children"] === "Read again"));
    page.leave();
    client.clear();
  }
});

test("an open completion closes the way back and goes again as it was sent, and one that is taken closes the page", async (t) => {
  visibleBrowser(t);
  const detail = claimedBooleanDetail();
  const client = createQueryClient();
  const sent: string[] = [];
  const told: string[] = [];
  let answer = async (actionId: string): Promise<WorkCompletionResult> => { throw new Error(`no answer to ${actionId}`); };
  const page = pageOf(() => (OpenWorkTask as (props: OpenWorkTaskProps) => ReactElement<WorkTaskPageProps>)({
    api: { getTask: async () => detail, complete: async (actionId, request) => { sent.push(JSON.stringify([actionId, request])); return await answer(actionId); } },
    createActionId: () => `completion-${String(sent.length + 1)}`, rowId: workTaskRowId(task), listed: detail.workTask, claimError: null, isClaiming: false, earlierMayComplete: false,
    navigation: { search: {}, navigate: () => undefined, retainSelection: (key) => { told.push(key === null ? "released" : "retained"); } },
    onEarlierMayComplete: () => undefined, onClaim: () => undefined, onBack: () => { told.push("back"); }, onCompleted: () => { told.push("completed"); },
  }), (children) => createElement(QueryClientProvider, { client, children }));
  const settle = async (): Promise<void> => {
    do {
      await new Promise((resolve) => setTimeout(resolve, 5));
      await page.settle();
    } while (client.isFetching() + client.isMutating() > 0);
    page.draw();
  };
  await settle();
  const workspace = (elements(page.result).find((props) => "onComplete" in props) ?? assert.fail("the form is not shown")) as unknown as WorkTaskDetailWorkspaceProps;
  workspace.onComplete({ kind: "boolean", value: true });
  await settle();
  assert.equal(page.result.props.completionView.kind, "transportFailed");
  page.result.props.onBack();
  assert.deepEqual(told, ["retained"]);
  answer = async (actionId) => committedResult(actionId);
  page.result.props.onRetry();
  await settle();
  assert.deepEqual([sent.length, sent[1]], [2, sent[0]]);
  assert.deepEqual(told, ["retained", "released", "completed"]);
  page.result.props.onBack();
  assert.equal(told.at(-1), "back");
  page.leave();
  client.clear();
});

test("whoever lost the claim while the form was open keeps the form, claims again from it and completes under the new claim", async () => {
  const own = claimedBooleanDetail();
  const withClaim = (claim: PublicWorkTask["claim"], claimGeneration: number): PublicTaskDetail => ({ ...own, workTask: { ...own.workTask, claim, claimGeneration } });
  let detail: PublicTaskDetail = own;
  const client = createQueryClient();
  const sent: number[] = [];
  const claimed: number[] = [];
  const page = pageOf(() => (OpenWorkTask as (props: OpenWorkTaskProps) => ReactElement<WorkTaskPageProps>)({
    api: { getTask: async () => detail, complete: async (actionId, request) => {
      sent.push(request.expectedClaimGeneration);
      if (sent.length > 1) return committedResult(actionId);
      detail = withClaim(null, 2);
      return { state: "rejected", actionId, taskId: own.workTask.task.id, engineResult: { kind: "semantic", outcome: "rejected", reason: "taskNotOpen" } } as WorkCompletionResult;
    } },
    createActionId: () => `completion-${String(sent.length + 1)}`, rowId: workTaskRowId(task), listed: own.workTask, claimError: null, isClaiming: false, earlierMayComplete: false,
    onEarlierMayComplete: () => undefined, onClaim: ({ claimGeneration }) => { claimed.push(claimGeneration); }, onBack: () => undefined, onCompleted: () => undefined,
  }), (children) => createElement(QueryClientProvider, { client, children }));
  const settle = async (): Promise<void> => {
    do {
      await new Promise((resolve) => setTimeout(resolve, 5));
      await page.settle();
    } while (client.isFetching() + client.isMutating() > 0);
    page.draw();
  };
  const workspace = () => (elements(page.result).find((props) => "onComplete" in props) ?? assert.fail("the form is not shown")) as unknown as WorkTaskDetailWorkspaceProps;
  await settle();
  workspace().onComplete({ kind: "boolean", value: true });
  await settle();
  assert.equal(page.result.props.completionView.kind, "rejected");
  assert.equal(workspace().detail.workTask.claim, null);
  workspace().claimAgain?.onPress();
  detail = withClaim({ actorId: "demo-user", generation: 3 }, 3);
  await client.invalidateQueries({ queryKey: ["work"] });
  await settle();
  assert.deepEqual([claimed, page.result.props.completionView.kind], [[2], "idle"]);
  workspace().onComplete({ kind: "boolean", value: true });
  await settle();
  assert.deepEqual(sent, [1, 3]);
  page.leave();
  client.clear();
});

function elements(node: ReactNode): readonly Readonly<Record<string, unknown>>[] {
  return Array.isArray(node) ? node.flatMap(elements) : isValidElement<Readonly<{ children?: ReactNode }>>(node) ? [node.props, ...elements(node.props.children)] : [];
}

test("the inbox says how old it is and how much of it is shown", () => {
  const client = createQueryClient();
  const aged = { processInstances: 1, ofProcessInstances: 512, oldestEpochMs: 1_798_372_800_000, nothingReadSinceEpochMs: null };
  const render = (snapshot: object) => {
    client.setQueryData(["work", "tasks"], snapshot);
    return renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(WorkInboxPanel, { api: inertApi() }) }));
  };
  const listed = render({ tasks: [task], aged, allTasks: { counted: 512 }, nextPage: "W1" });
  assert.match(listed, /1 of 512 open Process instances was read some time ago, the oldest at <time/u);
  assert.match(listed, /1 of 512 tasks are shown\. Those you have claimed come first, then the highest priority,/u);
  assert.match(listed, /<table/u);
  assert.doesNotMatch(listed, /checked by itself/u);
  const followed = render({ tasks: [task], everyInstanceAskedSinceEpochMs: 1_798_372_800_000 });
  assert.match(followed, /Every Process instance behind this list was checked by itself at <time [^>]*>[^<]*<\/time> or later\. Between two such checks the platform goes by the changes that the engine reports\./u);
  assert.doesNotMatch(followed.slice(followed.indexOf("Every Process instance behind") - 80), /role="status"/u, "it changes with every reading, so nobody is told of it");
  const kept = (ageMs: number) => ({ tasks: [], age: { oldestEpochMs: 1_798_372_800_000, freshForMs: 30_000, cameAt: { steadyMs: performance.now() - ageMs, dateMs: Date.now() - ageMs } } });
  const old = render(kept(30_000));
  assert.match(old, /The oldest reading behind this list is from <time [^>]*>[^<]*<\/time>\. What the list shows may have changed since\./u, "it was young when the server gave it");
  assert.doesNotMatch(render(kept(0)), /The oldest reading behind|no open tasks then/u);
  for (const empty of [render({ tasks: [], aged }), old]) {
    assert.match(empty, /There were no open tasks then\./u);
    assert.doesNotMatch(empty, /No current tasks/u);
  }
});

/** One task's page as the inbox composes it; `null` is a task whose details cannot be read. */
function renderPage(...of: Parameters<typeof taskPage>): string {
  return renderToStaticMarkup(taskPage(...of));
}

/** Draws `page` with what comes from a file of its own. */
async function drawnWhole(page: ReactElement): Promise<string> {
  return await new Response((await prerender(page)).prelude).text();
}

function taskPage(
  completionView: WorkCompletionView,
  detail: PublicTaskDetail | null,
  currentness: TaskDetailCurrentness = TaskDetailCurrentness.Current,
): ReactElement {
  return createElement(WorkTaskPage, {
    completionView,
    onBack: () => undefined,
    onRetry: () => undefined,
    children: detail === null ? null : createElement(WorkTaskDetailWorkspace, {
      completionView,
      currentness,
      detail,
      onComplete: () => undefined,
      onReadAgain: () => undefined,
      task: detail.workTask,
    }),
  });
}

function inertApi() {
  return {
    listTasks: async () => ({ tasks: [] }),
    getTask: async () => ({ workTask: task, form: null }),
    claim: async () => ({ taskId: task.task.id, claim: { actorId: "demo-user", generation: 1 } }),
    release: async () => ({ taskId: task.task.id, claimGeneration: 2, released: true as const }),
    complete: async () => ({ state: "committed" as const, actionId: "complete-1", taskId: task.task.id }),
  };
}

function claimedBooleanDetail(): PublicTaskDetail {
  return {
    workTask: { ...task, claim: { actorId: "demo-user", generation: 1 } },
    form: { fields: [{
      key: "approved",
      type: "boolean",
      currentValue: { kind: "absent" },
      compatibility: "compatible",
    }], valueVersions: ["1"] },
  };
}

function committedResult(actionId: string): WorkCompletionResult {
  return { state: "committed", actionId, taskId: task.task.id };
}

test("a search stands in the field and shows its matches, and an opened task and the way back keep it", () => {
  const client = createQueryClient();
  client.setQueryData(["work", "tasks"], { tasks: [] });
  client.setQueryData(["work", "tasks", "review 4711"], { tasks: [{ ...task, claim: { actorId: "demo-user", generation: 1 } }], allTasks: { counted: 2 }, nextPage: "W1" });
  const navigated: object[] = [];
  const render = (find: string) => renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(WorkInboxPanel, {
    api: inertApi(), navigation: { search: { find }, navigate: (search: object) => { navigated.push(search); }, retainSelection: () => undefined },
  }) })).replaceAll("<!-- -->", "");
  const found = render("review 4711");
  assert.match(found, /<form[^>]*role="search".*Find a task<input[^>]*value="review 4711".*>Search<.*>Clear search</su);
  assert.match(found, /role="status">2 tasks match\.</u);
  assert.match(found, /1 of 2 matching tasks are shown\..*Add a word to see fewer\./su);
  assert.match(found, /aria-label="Matching tasks"/u);
  assert.match(render("other"), /role="status">Searching…</u);
  client.setQueryData(["work", "tasks", "other"], { tasks: [] });
  const none = render("other");
  assert.match(none, /No matches found in the open tasks that you can see\..*Why a match might be missing/su);
  assert.doesNotMatch(none, /No current tasks/u);
});

test("a list that goes on says how much there is and leads to the next page, and a later page back to the first", () => {
  const client = createQueryClient();
  const render = (snapshot: object | undefined, after?: string) => {
    client.setQueryData(after === undefined ? ["work", "tasks"] : ["work", "tasks", null, after], snapshot);
    return renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(WorkInboxPanel, {
      api: inertApi(), navigation: { search: after === undefined ? {} : { after }, navigate: () => undefined, retainSelection: () => undefined },
    }) })).replaceAll("<!-- -->", "");
  };
  const buttons = (html: string) => ["First page", "Next page"].filter((name) => html.includes(`>${name}<`));
  const whole = render({ tasks: [task] });
  assert.deepEqual(buttons(whole), []);
  assert.doesNotMatch(whole, /are shown\./u);
  const first = render({ tasks: [task], allTasks: { counted: 1_000, isMore: true }, nextPage: "W1" });
  assert.match(first, /1 of more than 1,000 tasks are shown\. /u);
  assert.deepEqual(buttons(first), ["Next page"]);
  const second = render({ tasks: [task], allTasks: { counted: 250 }, nextPage: "W2" }, "W1");
  assert.match(second, /1 of 250 tasks are shown\. .*This is a later page\. A task that has moved up since then stands on an earlier one\./u);
  assert.deepEqual(buttons(second), ["First page", "Next page"]);
  assert.deepEqual(buttons(render({ tasks: [task], allTasks: { counted: 250 } }, "W2")), ["First page"]);
  // All tasks of a page can be of instances that were just cancelled.
  for (const [html, told] of [
    [render({ tasks: [], allTasks: { counted: 250 }, nextPage: "W1" }), /The tasks of this page have just ended or moved\. More follow on the next page\./u],
    [render({ tasks: [], allTasks: { counted: 250 }, nextPage: "W3" }, "W2"), /The tasks of this page have just ended or moved\. More follow on the next page\./u],
    [render({ tasks: [], allTasks: { counted: 250 } }, "W3"), /No task is left on this page\. Go to the first page\./u],
  ] as const) {
    assert.match(html, told);
    assert.doesNotMatch(html, /No current tasks|no open tasks then/u);
  }
});

test("an inbox of a server that still counts its records says so and does not call itself empty", () => {
  const client = createQueryClient();
  client.setQueryData(["work", "tasks"], { tasks: [], lostRecordsNotCounted: true });
  const html = renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(WorkInboxPanel, { api: inertApi() }) }));
  assert.match(html, /The platform still counts whether it has lost records of Process instances\. If it has, tasks may be missing here\./u);
  assert.doesNotMatch(html, /No current tasks/u);
});

test("the next page is asked for by its place, and a task that is claimed there is told with the way to it, since it moves to the first page", async (t) => {
  const browser = visibleBrowser(t);
  const asked: unknown[] = [];
  let isClaimed = false;
  const api = {
    ...inertApi(),
    listTasks: async (find?: string, after?: string) => {
      asked.push([find, after]);
      return after === undefined ? { tasks: [], allTasks: { counted: 101 }, nextPage: "W1" } : { tasks: isClaimed ? [] : [task], allTasks: { counted: 101 } };
    },
    claim: async () => { isClaimed = true; return { taskId: task.task.id, claim: { actorId: "demo-user", generation: 1 } }; },
  };
  const client = createQueryClient();
  t.after(() => { client.clear(); });
  let search: Readonly<{ after?: string; find?: string; task?: string }> = { find: "review" };
  const page = pageOf(() => (WorkInboxPanel as (props: WorkInboxPanelProps) => ReactElement)({
    api, createActionId: () => "claim-1", navigation: { search, navigate: (next) => { search = next; }, retainSelection: () => undefined },
  }), (inner) => createElement(QueryClientProvider, { client, children: inner }));
  const settle = async (): Promise<void> => {
    page.draw();
    do {
      await new Promise((resolve) => setTimeout(resolve, 5));
      await page.settle();
    } while (client.isFetching() + client.isMutating() > 0);
    page.draw();
  };
  const html = () => browser.markup(page.result).replaceAll("<!-- -->", "");
  const props = <Shown extends object>(mark: string) => elements(page.result).find((own) => mark in own) as Shown;
  await settle();
  props<Readonly<{ onPage: (after: string | undefined) => void }>>("onPage").onPage("W1");
  assert.deepEqual(search, { find: "review", after: "W1" });
  await settle();
  assert.deepEqual(asked, [["review", undefined], ["review", "W1"]]);
  const { columns, rows } = props<Readonly<{ rows: readonly PublicWorkTask[]; columns: readonly Readonly<{ id: string; cell: (row: PublicWorkTask) => ReactElement<{ onPress: () => void }> }>[] }>>("columns");
  columns.find(({ id }) => id === "action")!.cell(rows[0]!).props.onPress();
  await settle();
  const claimed = html();
  assert.match(claimed, /role="status"[^>]*>You claimed Review request\. It now stands with your tasks on the first page\./u);
  assert.match(claimed, /<button[^>]*aria-label="Edit task: Review request"/u);
  assert.doesNotMatch(claimed, /<table/u);
  props<Readonly<{ onPage: (after: string | undefined) => void }>>("onPage").onPage(undefined);
  assert.deepEqual(search, { find: "review" });
  await settle();
  assert.doesNotMatch(html(), /You claimed Review request/u);
  page.leave();
});

test("of more than a thousand instances that a list lacks or that were read long ago only so much is said", () => {
  const client = createQueryClient();
  const told = (counted: number) => {
    client.setQueryData(["work", "tasks"], {
      tasks: [],
      aged: { processInstances: counted, ofProcessInstances: 450_000, oldestEpochMs: 1_000, nothingReadSinceEpochMs: null },
      unread: {
        causes: [{ cause: "notReadYet", processInstances: counted, sinceEpochMs: 1_000 }, { cause: "unanswered", processInstances: counted, sinceEpochMs: 1_000 }, { cause: "unreadable", processInstances: counted, sinceEpochMs: 1_000 }],
      },
    });
    return renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(WorkInboxPanel, { api: inertApi() }) })).replaceAll("<!-- -->", "");
  };
  const many = told(1_001);
  for (const line of ["More than 1,000 of 450,000 open Process instances were read some time ago", "More than 1,000 Process instances do not answer", "The state of more than 1,000 Process instances cannot be read", "Checking more than 1,000 Process instances for new tasks"]) {
    assert.ok(many.includes(line), line);
  }
  assert.ok(told(1_000).includes("1,000 of 450,000 open Process instances were read some time ago"));
  assert.ok(!told(1_000).includes("ore than 1,000"));
});
