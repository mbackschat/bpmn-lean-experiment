/** The page Operations, Claimed tasks: who holds what, the question before a task is freed, and what is told after it. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { PublicWorkTask, WorkFreeRequest } from "@bpmn-lean/platform-contracts";
import { QueryClientProvider } from "@tanstack/react-query";
import { createElement, isValidElement } from "react";
import type { ComponentType, ReactElement, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { freedText, freeQuestion, notFreedText } from "../src/claimed-task-texts.ts";
import type { ClaimedTask } from "../src/claimed-task-texts.ts";
import { createQueryClient } from "../src/query-client.ts";
import { WorkApiClient, WorkApiError, WorkProtocolError } from "../src/work-tasks-api.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";

type Props = Parameters<typeof import("../src/claimed-tasks-panel.tsx").ClaimedTasksPanel>[0];
const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit", "@tanstack/react-query", "@tanstack/react-router"] as const;
// The panel knows an error by its class, and a bundle has classes of its own.
const { ClaimedTasksPanel, WorkApiError: PanelError } = await loadPart<{ ClaimedTasksPanel: ComponentType<Props>; WorkApiError: typeof WorkApiError }>("claimed-tasks-panel.tsx", "work-tasks-api.ts");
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

test("where the model names no group, the row says so and the question and the answer name the operators", () => {
  const { metadata: _, ...bare } = held.task;
  const ofNoGroup = { ...held, task: bare };
  assert.match(markup({ tasks: [ofNoGroup] }), /The model names no group/u);
  assert.match(freeQuestion(ofNoGroup).consequences.join(" "), /every member of the operations group can claim it/u);
  assert.match(freedText(ofNoGroup), /Now every member of the operations group can claim it\./u);
});

/** The page with the answers of `api`, on which a person presses the button of the first row and confirms; `searched.find` is what they search for. */
async function opened(t: TestContext, api: Props["api"], searched: { find: string | undefined } = { find: undefined }) {
  const browser = visibleBrowser(t);
  const client = createQueryClient();
  let ids = 0;
  const page = pageOf(() => (ClaimedTasksPanel as unknown as (props: Props) => ReactElement)({ api, createActionId: () => `free-${String(ids += 1)}`, find: searched.find, onFind: () => undefined, after: undefined, onPage: () => undefined }),
    (children) => createElement(QueryClientProvider, { client, children }));
  const settle = async (): Promise<void> => {
    page.draw();
    do {
      await new Promise((resolve) => setTimeout(resolve, 5));
      await page.settle();
    } while (client.isFetching() + client.isMutating() > 0);
    page.draw();
  };
  const shown = <Shown extends object>(mark: string): Shown | undefined => propsOf(page.result).find((props) => mark in props) as Shown | undefined;
  t.after(() => { page.leave(); client.clear(); });
  await settle();
  return {
    /** Which of the list, its search and the way to free a task the page shows. */
    offered: () => ["columns", "onFind"].filter((mark) => shown(mark) !== undefined).concat(/Free a task/u.test(JSON.stringify(propsOf(page.result).map(({ children }: { children?: unknown }) => typeof children === "string" ? children : ""))) ? ["sentence"] : []),
    refresh: async () => {
      (propsOf(page.result).find(({ children }: { children?: unknown }) => children === "Refresh claimed tasks") as Readonly<{ onPress: () => void }>).onPress();
      await settle();
    },
    settle,
    /** The person goes to another tab and comes back, upon which the page reads by itself. */
    comeBack: async () => {
      browser.look(false);
      browser.look(true);
      await settle();
    },
    /** Draws at once what is there, before any answer. */
    draw: () => { page.draw(); },
    alerts: () => propsOf(page.result).filter((props) => (props as { role?: string }).role === "alert").map((props) => (props as { children?: unknown }).children),
    isListed: () => shown("columns") !== undefined,
    dialog: () => shown<Readonly<{ isOpen: boolean }>>("onConfirm")!,
    told: () => (propsOf(page.result).findLast((props) => ["alert", "status"].includes((props as { role?: string }).role ?? "")) as { children?: unknown }).children,
    ask: async () => {
      const { columns, rows } = shown<Readonly<{ rows: readonly ClaimedTask[]; columns: readonly Readonly<{ id: string; cell: (row: ClaimedTask) => ReactElement<{ onPress: () => void }> }>[] }>>("columns")!;
      columns.find(({ id }) => id === "action")!.cell(rows[0]!).props.onPress();
      await settle();
    },
    confirm: async () => {
      shown<Readonly<{ onConfirm: () => void }>>("onConfirm")!.onConfirm();
      await settle();
    },
  };
}

const freedByOlga = { taskId, claimGeneration: 4, released: true, heldBy: "anna" } as const;

test("a task is freed from the claim that was shown, only after the question, and the result is told once the list is read again", async (t) => {
  const freed: unknown[] = [];
  let tasks: readonly PublicWorkTask[] = [held];
  const page = await opened(t, {
    listClaimedTasks: async () => ({ tasks }),
    freeTask: async (actionId: string, request: WorkFreeRequest) => {
      freed.push([actionId, request]);
      tasks = [];
      return freedByOlga;
    },
  });
  await page.ask();
  assert.deepEqual(freed, []);
  assert.equal(page.dialog().isOpen, true);
  await page.confirm();
  assert.deepEqual(freed, [["free-1", { taskId, heldBy: "anna", generation: 3 }]]);
  assert.equal(page.told(), "anna no longer holds Check invoice. Now everybody in the group clerks can claim it.");
  assert.equal(page.isListed(), false);
});

test("once the platform refuses the list, the names, the buttons, the question and the search go, and they are back with the right", async (t) => {
  let isOperator = true;
  const page = await opened(t, {
    listClaimedTasks: async () => {
      if (!isOperator) throw new WorkApiError(403, "forbidden", "Only operators see who holds a task.");
      return { tasks: [held] };
    },
    freeTask: async () => assert.fail("nobody confirmed"),
  });
  const everything = ["columns", "onFind", "sentence"];
  assert.deepEqual(page.offered(), everything);
  await page.ask();
  isOperator = false;
  await page.refresh();
  assert.deepEqual([page.offered(), page.dialog().isOpen, page.told()], [[], false, "Only operators see who holds a task."]);
  isOperator = true;
  await page.refresh();
  assert.deepEqual([page.offered(), page.dialog().isOpen], [everything, false]);
});

const refusal = new PanelError(403, "forbidden", "Only operators see who holds a task.");

test("an earlier search brings no name back once the platform has refused the list", async (t) => {
  let isOperator = true;
  const searched: { find: string | undefined } = { find: "anna" };
  const page = await opened(t, {
    listClaimedTasks: async () => {
      if (!isOperator) throw refusal;
      return { tasks: [held] };
    },
    freeTask: async () => assert.fail("nobody confirmed"),
  }, searched);
  assert.equal(page.isListed(), true);
  searched.find = undefined;
  await page.settle();
  isOperator = false;
  await page.refresh();
  assert.equal(page.isListed(), false);
  searched.find = "anna";
  page.draw();
  assert.equal(page.isListed(), false, "before the server has answered");
  await page.settle();
  assert.equal(page.isListed(), false);
});

test("a search that the page asks again by itself is told as repeated, and one that a person asks for is not", async (t) => {
  const asked: unknown[] = [];
  const page = await opened(t, {
    listClaimedTasks: async (find, after, isRepeated) => { asked.push([find, after, isRepeated]); return { tasks: [held] }; }, freeTask: async () => freedByOlga,
  }, { find: "anna" });
  await page.comeBack();
  await page.refresh();
  await page.comeBack();
  await page.ask();
  await page.confirm();
  assert.deepEqual(asked, [false, true, false, true, false].map((isRepeated) => ["anna", undefined, isRepeated]));
});

test("a refused list whose next reading gets no answer is soon read again", async (t) => {
  const waits = t.mock.method(globalThis, "setTimeout");
  const answers = [async () => ({ tasks: [held] }), async () => { throw refusal; }, async () => { throw new TypeError("fetch failed"); }];
  const page = await opened(t, { listClaimedTasks: async () => await answers.shift()!(), freeTask: async () => assert.fail("nobody confirmed") });
  await page.refresh();
  waits.mock.resetCalls();
  await page.refresh();
  assert.ok(waits.mock.calls.some(({ arguments: [, ms] }) => ms === 5_000));
});

test("a refused freeing tells its reason once, although the list is refused with it", async (t) => {
  let isOperator = true;
  const page = await opened(t, {
    listClaimedTasks: async () => {
      if (!isOperator) throw refusal;
      return { tasks: [held] };
    },
    freeTask: async () => {
      isOperator = false;
      throw refusal;
    },
  });
  await page.ask();
  await page.confirm();
  assert.equal(page.isListed(), false);
  assert.deepEqual(page.alerts(), [refusal.message]);
});

test("a second try after a lost answer is the same action, and the claim after it gets one of its own", async (t) => {
  const sent: string[] = [];
  let tasks: readonly PublicWorkTask[] = [held];
  const page = await opened(t, {
    listClaimedTasks: async () => ({ tasks }),
    freeTask: async (actionId: string, { generation }: WorkFreeRequest) => {
      sent.push(`${actionId} ${String(generation)}`);
      if (sent.length === 1) throw new TypeError("fetch failed");
      return freedByOlga;
    },
  });
  await page.ask();
  await page.confirm();
  assert.match(String(page.told()), /^It is not known whether Check invoice was freed/u);
  await page.ask();
  await page.confirm();
  assert.match(String(page.told()), /^anna no longer holds Check invoice\./u);
  tasks = [{ ...held, claimGeneration: 5, claim: { actorId: "anna", generation: 5 } }];
  await page.ask();
  await page.confirm();
  await page.ask();
  await page.confirm();
  assert.deepEqual(sent, ["free-1 3", "free-1 3", "free-1 3", "free-2 5"]);
});

test("the open page spares the server, and looks sooner only while the list still lacks an instance", async (t) => {
  const waits = t.mock.method(globalThis, "setTimeout");
  const looksAfter = () => waits.mock.calls.map(({ arguments: [, ms] }) => ms).filter((ms) => ms === 5_000 || ms === 30_000).at(-1);
  await opened(t, { listClaimedTasks: async () => ({ tasks: [held] }), freeTask: async () => freedByOlga });
  assert.equal(looksAfter(), 30_000);
  await opened(t, {
    listClaimedTasks: async () => ({ tasks: [held], unread: { causes: [{ cause: "notReadYet", processInstances: 1, sinceEpochMs: 1 }] } }), freeTask: async () => freedByOlga,
  });
  assert.equal(looksAfter(), 5_000);
});

test("the action history tells a freed task from one that its holder gave back", () => {
  const event = { eventId: "event-1", actorId: "olga", recordedAt: "2027-01-01T10:00:00.000Z", hostingProcessInstanceId: "order", taskId };
  const release = { kind: "release", actionId: "free-1", outcome: "released" } as const;
  assert.deepEqual([taskHistoryRow({ ...event, action: { ...release, heldBy: "anna" } }).action, taskHistoryRow({ ...event, action: release }).action], ["Free task held by anna", "Release task"]);
});

test("a refusal says that this try changed nothing, as an earlier one may have freed the task, and a lost answer that nobody knows", () => {
  assert.equal(notFreedText(held, new WorkApiError(409, "conflict", "private")),
    "This try changed nothing, as anna no longer holds Check invoice as this page showed it. You may have freed it already, or the task was done, given back or claimed again.");
  assert.equal(notFreedText(held, new WorkApiError(409, "completionUnderway", "A completion is on its way.")), "A completion is on its way.");
  assert.equal(notFreedText(held, new WorkApiError(403, "forbidden", "Only operators may.")), "Only operators may.");
  assert.equal(notFreedText(held, new WorkApiError(410, "instanceDeleted", "Its data was deleted.")), "Its data was deleted.");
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
  client.setQueryData(["work", "claimed-tasks", null], { answer: snapshot });
  const never = async (): Promise<never> => assert.fail("drawing asks for nothing");
  return renderToStaticMarkup(createElement(QueryClientProvider, { client, children: createElement(ClaimedTasksPanel, {
    api: { listClaimedTasks: never, freeTask: never }, find: undefined, onFind: () => undefined, after: undefined, onPage: () => undefined,
  }) }));
}

async function loadPart<Part>(...files: readonly string[]): Promise<Part> {
  const entry = "virtual:part";
  const built = await build({
    configFile: false, logLevel: "silent",
    plugins: [{
      name: "part",
      resolveId: (id) => id === entry ? id : null,
      load: (id) => id === entry ? files.map((file) => `export * from ${JSON.stringify(fileURLToPath(new URL(`../src/${file}`, import.meta.url)))};`).join("\n") : null,
    }],
    build: {
      minify: false, ssr: true, target: "esnext", write: false,
      rollupOptions: { input: entry, external: (id) => dependencies.includes(id as typeof dependencies[number]) },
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

test("a list of more claimed tasks than one page has says so and asks for the next page by its place", async (t) => {
  const asked: unknown[] = [];
  const api = {
    listClaimedTasks: async (find?: string, after?: string) => { asked.push([find, after]); return { tasks: after === "K2" ? [] : [held], allTasks: { counted: 201 }, ...(after === undefined ? { nextPage: "K1" } : {}) }; },
    freeTask: async () => assert.fail("nothing is freed"),
  };
  const browser = visibleBrowser(t);
  const client = createQueryClient();
  t.after(() => { client.clear(); });
  let after: string | undefined;
  const page = pageOf(() => (ClaimedTasksPanel as unknown as (props: Props) => ReactElement)({ api, find: "anna", onFind: () => undefined, after, onPage: (next) => { after = next; } }),
    (children) => createElement(QueryClientProvider, { client, children }));
  const html = async (): Promise<string> => {
    page.draw();
    do { await new Promise((resolve) => setTimeout(resolve, 5)); await page.settle(); } while (client.isFetching() > 0);
    page.draw();
    return browser.markup(page.result).replaceAll("<!-- -->", "");
  };
  const turn = (to: string | undefined) => { (propsOf(page.result).find((props) => "onPage" in props) as Readonly<{ onPage: (to: string | undefined) => void }>).onPage(to); };
  const first = await html();
  assert.match(first, /1 of 201 matching tasks are shown\. They stand in the order of their holders/u);
  assert.match(first, />Next page</u);
  turn("K1");
  const second = await html();
  assert.match(second, />First page</u);
  assert.doesNotMatch(second, />Next page</u);
  after = "K2";
  const empty = await html();
  assert.match(empty, /No task is left on this page\. Go to the first page\./u);
  assert.doesNotMatch(empty, /Nobody has claimed a task/u);
  assert.deepEqual(asked, [["anna", undefined], ["anna", "K1"], ["anna", "K2"]]);
  page.leave();
});
