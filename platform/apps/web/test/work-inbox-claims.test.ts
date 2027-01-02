/** The task list Current tasks as it is pressed: which task a click claims or releases, what is asked before a release, and when the list is searched anew. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";
import { QueryClientProvider } from "@tanstack/react-query";
import { createElement, isValidElement } from "react";
import type { ReactElement, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { createQueryClient } from "../src/query-client.ts";
import type { ReleaseTaskQuestionProps } from "../src/release-task-question.tsx";
import { pageOf, visibleBrowser } from "./hook-page.ts";
import { clickButton } from "./shared-button.ts";

const dependencies = ["react/jsx-runtime", "react", "@tanstack/react-query", "@bpmn-lean/platform-ui-kit", "bpmn-js/lib/NavigatedViewer.js"] as const;
const { WorkInboxPanel } = await loadPart<Pick<typeof import("../src/work-inbox-panel.tsx"), "WorkInboxPanel">>("work-inbox-panel.tsx");
const { ReleaseTaskQuestion } = await loadPart<Pick<typeof import("../src/release-task-question.tsx"), "ReleaseTaskQuestion">>("release-task-question.tsx");

const task = {
  task: { id: { processInstanceId: "called", elementId: "Review", activation: 1 }, name: "Review request", state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } } },
  hostingInstance: { processInstanceId: "host", definition: { processId: "Review_Process", version: 1 } as PublicWorkTask["hostingInstance"]["definition"] },
  claimGeneration: 0, claim: null, claimableByCurrentActor: true,
} satisfies PublicWorkTask;

/** A listed task called `elementId`, unclaimed or claimed by `claimedBy`. */
const named = (elementId: string, claimedBy: string | null): PublicWorkTask => ({
  ...task, task: { ...task.task, id: { ...task.task.id, elementId } }, claim: claimedBy === null ? null : { actorId: claimedBy, generation: 1 },
});

/** The task list in React, with its buttons pressed as a browser would tell them and its table read row by row. */
function taskListPage(api: object) {
  const client = createQueryClient();
  const page = pageOf(
    () => (WorkInboxPanel as unknown as (props: object) => ReactElement)({ api, createActionId: () => "action" }),
    (children) => createElement(QueryClientProvider, { client, children }),
  );
  type Drawn = Readonly<{
    children?: ReactNode; "aria-label"?: string;
    rows?: readonly PublicWorkTask[]; columns?: readonly Readonly<{ id: string; cell: (row: PublicWorkTask) => ReactNode }>[];
  }>;
  const drawn = (node: ReactNode): readonly Drawn[] => Array.isArray(node) ? node.flatMap(drawn)
    : isValidElement<Drawn>(node) ? [node.props, ...drawn(node.props.children)] : [];
  const cellOf = (row: number): readonly Drawn[] => {
    const table = drawn(page.result).find((props) => props["aria-label"] === "Current tasks")!;
    return drawn(table.columns!.find(({ id }) => id === "action")!.cell(table.rows![row]!));
  };
  // The query client tells its readers on a timer of no delay, which only a later timer is sure to follow.
  const round = async (): Promise<void> => {
    await new Promise((resolve) => setTimeout(resolve, 5));
    await page.settle();
  };
  const settle = async (): Promise<void> => {
    do await round(); while (client.isFetching() + client.isMutating() > 0);
    await round();
  };
  /** A mouse click at this moment, as the browser counts it; `detail` 2 is the second of a pair. */
  const click = async (label: string, row: number, detail = 1): Promise<void> => {
    clickButton(cellOf(row).find(({ children }) => children === label)!, { detail, timeStamp: performance.now(), nativeEvent: { pointerType: "mouse" } });
    await settle();
  };
  /** Leaves the task's own page for the list. */
  const back = async (): Promise<void> => {
    (drawn(page.result).find((props) => "onBack" in props) as unknown as Readonly<{ onBack: () => void }>).onBack();
    await settle();
  };
  /** The question before a release, which the list shows only where one is asked. */
  const question = () => drawn(page.result).find((props) => "onConfirm" in props) as unknown as ReleaseTaskQuestionProps | undefined;
  const rows = () => drawn(page.result).find((props) => props["aria-label"] === "Current tasks")!.rows!;
  /** Uses the control that has the property `mark`, as the search field or the way to another page. */
  const use = async (mark: "onFind" | "onPage" | "onPress", value?: string): Promise<void> => {
    (drawn(page.result).find((props) => mark in props) as unknown as Readonly<Record<string, (value?: string) => void>>)[mark]!(value);
    await settle();
  };
  return { use, back, client, page, settle, click, question, rows };
}

test("a click directly after the list changed is taken, and the second click of a pair claims and releases no other task", async (t) => {
  visibleBrowser(t);
  let list = [named("A", null), named("B", null)];
  const sent: string[] = [];
  const api = {
    listTasks: async () => ({ tasks: list }),
    // The server lists the person's own tasks first, which moves another into the row that the click was made in.
    claim: async (id: PublicWorkTask["task"]["id"]) => {
      sent.push(`claim ${id.elementId}`);
      list = [named(id.elementId, "demo-user"), ...list.filter((row) => row.task.id.elementId !== id.elementId)];
      return { taskId: id, claim: { actorId: "demo-user", generation: 1 } };
    },
    release: async (id: PublicWorkTask["task"]["id"]) => {
      sent.push(`release ${id.elementId}`);
      list = [...list.filter((row) => row.task.id.elementId !== id.elementId), named(id.elementId, null)];
      return { taskId: id, claimGeneration: 2, released: true as const };
    },
  };
  const { client, page, settle, click } = taskListPage(api);
  await settle();
  await click("Claim", 1);
  await click("Claim", 1, 2);
  assert.deepEqual(sent, ["claim B"]);
  await click("Claim", 1);
  assert.deepEqual(sent, ["claim B", "claim A"]);
  await click("Release", 0);
  await click("Release", 0, 2);
  assert.deepEqual(sent, ["claim B", "claim A", "release A"]);
  await click("Release", 0);
  page.leave();
  client.clear();
  assert.deepEqual(sent, ["claim B", "claim A", "release A", "release B"]);
});

test("a release that loses the person the task asks first, and one that they can undo by a claim does not", async (t) => {
  visibleBrowser(t);
  let list: readonly PublicWorkTask[] = [{ ...named("Lost", "demo-user"), lostByRelease: true }, named("Kept", "demo-user")];
  const sent: string[] = [];
  const api = {
    listTasks: async () => ({ tasks: list }),
    release: async (id: PublicWorkTask["task"]["id"]) => {
      sent.push(id.elementId);
      list = id.elementId === "Lost" ? list.filter((row) => row.task.id.elementId !== "Lost") : [named("Kept", null)];
      return { taskId: id, claimGeneration: 2, released: true as const };
    },
  };
  const { client, page, settle, click, question } = taskListPage(api);
  await settle();
  assert.equal(question(), undefined);
  await click("Release", 0);
  assert.deepEqual(sent, []);
  const { props } = ReleaseTaskQuestion(question()!) as ReactElement<Readonly<{ isOpen: boolean; title: string; confirmLabel: string; children: ReactNode }>>;
  assert.deepEqual([props.isOpen, props.title, props.confirmLabel], [true, "Release Review request?", "Release task"]);
  assert.match(renderToStaticMarkup(props.children), /Releasing gives the task to its group, or to the operations group if the model names none\. You can claim it again only if you belong to that group\./u);
  question()!.onCancel();
  await settle();
  assert.deepEqual([sent, question()], [[], undefined]);
  await click("Release", 0);
  question()!.onConfirm();
  await settle();
  assert.deepEqual([sent, question()], [["Lost"], undefined]);
  await click("Release", 0);
  assert.deepEqual([sent, question()], [["Lost", "Kept"], undefined]);
  page.leave();
  client.clear();
});

test("a task that the person released for good leaves the page also where the list cannot be read again", async (t) => {
  visibleBrowser(t);
  let isAway = false;
  const { client, page, settle, click, question, rows } = taskListPage({
    listTasks: async () => {
      if (isAway) throw new Error("no answer");
      return { tasks: [{ ...named("Lost", "demo-user"), lostByRelease: true }, named("Kept", "demo-user")] };
    },
    release: async (id: PublicWorkTask["task"]["id"]) => { isAway = true; return { taskId: id, claimGeneration: 2, released: true as const }; },
  });
  await settle();
  await click("Release", 0);
  question()!.onConfirm();
  await settle();
  assert.deepEqual(rows().map((row) => row.task.id.elementId), ["Kept"]);
  page.leave();
  client.clear();
});

test("the list that comes back in place of a task's page takes the first click at once", async (t) => {
  visibleBrowser(t);
  const list = [named("A", "demo-user"), named("B", null)];
  const sent: string[] = [];
  const { back, client, page, settle, click } = taskListPage({
    listTasks: async () => ({ tasks: list }),
    claim: async (id: PublicWorkTask["task"]["id"]) => {
      sent.push(`claim ${id.elementId}`);
      return { taskId: id, claim: { actorId: "demo-user", generation: 1 } };
    },
  });
  await settle();
  await click("Edit task", 0);
  await back();
  await click("Claim", 1);
  page.leave();
  client.clear();
  assert.deepEqual(sent, ["claim B"]);
});

async function loadPart<Part>(file: string): Promise<Part> {
  const built = await build({
    configFile: false, logLevel: "silent",
    build: {
      minify: false, ssr: fileURLToPath(new URL(`../src/${file}`, import.meta.url)), target: "esnext", write: false,
      rollupOptions: {
        external: (id) => dependencies.includes(id as typeof dependencies[number]) || ["definition-diagram", "bpmn-viewer", "bpmn-js-factory"].some((drawn) => id.includes(drawn)),
        output: { inlineDynamicImports: true },
      },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected task list build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk" && entry.isEntry);
  if (chunk === undefined || chunk.type !== "chunk") throw new Error("The task list test bundle is missing.");
  // The diagram is not drawn here; of its module the list needs one constant alone.
  let runnable = chunk.code.replace(/import \{ BpmnDiagramMarkerKind \} from ['"][^'"]+['"];/u, 'const BpmnDiagramMarkerKind = { Selected: "selected" };');
  for (const dependency of dependencies) for (const quote of ["'", '"']) {
    runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Part;
}

test("a search that the page asks again by itself is told as repeated, and another search, another page and the button to refresh are not", async (t) => {
  const browser = visibleBrowser(t);
  const asked: unknown[] = [];
  const { client, page, settle, use } = taskListPage({ listTasks: async (...question: readonly unknown[]) => { asked.push(question); return { tasks: [named("A", null)], allTasks: { counted: 101 }, nextPage: "W1" }; } });
  const comeBack = async (): Promise<void> => {
    browser.look(false);
    browser.look(true);
    await settle();
  };
  await settle();
  await use("onFind", "review");
  await comeBack();
  await use("onFind", "request");
  await use("onPage", "W1");
  await comeBack();
  await use("onPress");
  page.leave();
  client.clear();
  assert.deepEqual(asked, [[undefined, undefined, false], ["review", undefined, false], ["review", undefined, true], ["request", undefined, false], ["request", "W1", false], ["request", "W1", true], ["request", "W1", false]]);
});
