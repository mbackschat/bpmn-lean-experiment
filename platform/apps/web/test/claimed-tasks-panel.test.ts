/** The page Operations, Claimed tasks: who holds what, the question before a task is freed, and what is told after it. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicWorkTask, WorkFreeRequest } from "@bpmn-lean/platform-contracts";
import { QueryClientProvider } from "@tanstack/react-query";
import { createElement, isValidElement } from "react";
import type { ComponentType, ReactElement, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { freeQuestion, notFreedText } from "../src/claimed-task-texts.ts";
import type { ClaimedTask } from "../src/claimed-task-texts.ts";
import { createQueryClient } from "../src/query-client.ts";
import { WorkApiClient, WorkApiError, WorkProtocolError } from "../src/work-tasks-api.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";

type Props = Parameters<typeof import("../src/claimed-tasks-panel.tsx").ClaimedTasksPanel>[0];
const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit", "@tanstack/react-query"] as const;
const { ClaimedTasksPanel } = await loadPart<{ ClaimedTasksPanel: ComponentType<Props> }>("claimed-tasks-panel.tsx");
const { taskHistoryRow } = await loadPart<Pick<typeof import("../src/action-history-stream.tsx"), "taskHistoryRow">>("action-history-stream.tsx");

const taskId = { processInstanceId: "credit", elementId: "Check", activation: 1 };
const held: ClaimedTask = {
  hostingInstance: { processInstanceId: "order", definition: { processId: "Order", version: 1 } as PublicWorkTask["hostingInstance"]["definition"] },
  task: { id: taskId, name: "Check invoice", state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: "clerks" }] } } } as PublicWorkTask["task"],
  claimableByCurrentActor: false, claimGeneration: 3, claim: { actorId: "anna", generation: 3 },
};

test("each row names its holder, and the button whose claim it takes away", () => {
  const html = markup({ tasks: [held] });
  for (const text of ["Check invoice", "anna", "clerks", "order", "credit"]) assert.ok(html.includes(text), text);
  assert.match(html, /<button[^>]*aria-label="Free task: Check invoice, held by anna"/u);
  assert.match(markup({ tasks: [] }), /Nobody has claimed a task\./u);
  assert.doesNotMatch(markup({ tasks: [], lostRecords: 1 }), /Nobody has claimed/u, "what may be missing is never told as none");
});

test("the question says who can claim then, what becomes of entries that were not sent, and what the history keeps", () => {
  const { title, consequences } = freeQuestion(held);
  assert.equal(title, "Free Check invoice?");
  assert.match(consequences.join(" "), /everybody in the group clerks can claim it.*What anna has entered but not sent stays on their own page alone.*action history records/su);
});

test("a task is freed from the claim that was shown, only after the question, and the result is told once the list is read again", async (t) => {
  visibleBrowser(t);
  const freed: unknown[] = [];
  let tasks: readonly PublicWorkTask[] = [held];
  const client = createQueryClient();
  const api: Props["api"] = {
    listClaimedTasks: async () => ({ tasks }),
    freeTask: async (actionId: string, request: WorkFreeRequest) => {
      freed.push([actionId, request]);
      tasks = [];
      return { taskId, claimGeneration: 4, released: true, heldBy: "anna" };
    },
  };
  const page = pageOf(() => (ClaimedTasksPanel as unknown as (props: Props) => ReactElement)({ api, createActionId: () => "free-1", find: undefined, onFind: () => undefined }),
    (children) => createElement(QueryClientProvider, { client, children }));
  const settle = async (): Promise<void> => {
    do {
      await new Promise((resolve) => setTimeout(resolve, 5));
      await page.settle();
    } while (client.isFetching() + client.isMutating() > 0);
    page.draw();
  };
  await settle();
  const table = propsOf(page.result).find((props) => "columns" in props) as unknown as Readonly<{ rows: readonly ClaimedTask[]; columns: readonly Readonly<{ id: string; cell: (row: ClaimedTask) => ReactElement<{ onPress: () => void }> }>[] }>;
  table.columns.find(({ id }) => id === "action")!.cell(table.rows[0]!).props.onPress();
  await settle();
  assert.deepEqual(freed, []);
  const dialog = propsOf(page.result).find((props) => "onConfirm" in props) as unknown as Readonly<{ isOpen: boolean; onConfirm: () => void }>;
  assert.equal(dialog.isOpen, true);
  dialog.onConfirm();
  await settle();
  assert.deepEqual(freed, [["free-1", { taskId, heldBy: "anna", generation: 3 }]]);
  const told = propsOf(page.result).find((props) => (props as { role?: string }).role === "status") as { children?: unknown };
  assert.equal(told.children, "Check invoice is no longer claimed by anna. Now everybody in the group clerks can claim it.");
  assert.equal(propsOf(page.result).some((props) => "columns" in props), false);
  page.leave();
  client.clear();
});

test("the action history tells a freed task from one that its holder gave back", () => {
  const event = { eventId: "event-1", actorId: "olga", recordedAt: "2027-01-01T10:00:00.000Z", hostingProcessInstanceId: "order", taskId };
  const release = { kind: "release", actionId: "free-1", outcome: "released" } as const;
  assert.deepEqual([taskHistoryRow({ ...event, action: { ...release, heldBy: "anna" } }).action, taskHistoryRow({ ...event, action: release }).action], ["Free task held by anna", "Release task"]);
});

test("a refusal says that nothing was changed, and a lost answer that nobody knows", () => {
  assert.match(notFreedText(held, new WorkApiError(409, "conflict", "private")), /^Nothing was changed: anna no longer holds Check invoice as this page showed it\./u);
  assert.equal(notFreedText(held, new WorkApiError(409, "completionUnderway", "A completion is on its way.")), "A completion is on its way.");
  assert.equal(notFreedText(held, new WorkApiError(403, "forbidden", "Only operators may.")), "Only operators may.");
  assert.match(notFreedText(held, new TypeError("fetch failed")), /^It is not known whether Check invoice was freed: fetch failed\. Look at the list/u);
});

test("the client sends the shown claim and refuses an answer about another holder", async () => {
  const sent: string[] = [];
  const answering = (heldBy: string) => new WorkApiClient("http://test", async (input, init) => {
    const { pathname, search } = new URL(String(input));
    sent.push(`${init?.method ?? "GET"} ${pathname}${search} ${String(init?.body)}`);
    return Response.json(init?.method === "PUT" ? { taskId, claimGeneration: 4, released: true, heldBy } : { tasks: [] });
  });
  const request = { taskId, heldBy: "anna", generation: 3 };
  assert.deepEqual((await answering("anna").listClaimedTasks("anna")).tasks, []);
  assert.equal((await answering("anna").freeTask("free/1", request)).claimGeneration, 4);
  await assert.rejects(answering("bob").freeTask("free/1", request), WorkProtocolError);
  assert.deepEqual(sent.slice(0, 2), ["GET /api/v1/claimed-tasks?find=anna undefined", `PUT /api/v1/freed-claims/free%2F1 ${JSON.stringify(request)}`]);
});

function propsOf(node: ReactNode): readonly object[] {
  return Array.isArray(node) ? node.flatMap(propsOf) : isValidElement<Readonly<{ children?: ReactNode }>>(node) ? [node.props, ...propsOf(node.props.children)] : [];
}

function markup(snapshot: object): string {
  const client = createQueryClient();
  client.setQueryData(["work", "claimed-tasks", null], snapshot);
  const never = async (): Promise<never> => assert.fail("drawing asks for nothing");
  return renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(ClaimedTasksPanel, {
    api: { listClaimedTasks: never, freeTask: never }, find: undefined, onFind: () => undefined,
  }) }));
}

async function loadPart<Part>(file: string): Promise<Part> {
  const built = await build({
    configFile: false, logLevel: "silent",
    build: {
      minify: false, ssr: fileURLToPath(new URL(`../src/${file}`, import.meta.url)), target: "esnext", write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected claimed tasks build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The claimed tasks test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) for (const quote of ["'", '"']) {
    runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Part;
}
