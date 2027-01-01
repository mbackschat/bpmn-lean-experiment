/** What a part of a page still shows once the platform refuses the person a reading that it answered before. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";
import { fileURLToPath } from "node:url";

import type { PublicWorkTask } from "@bpmn-lean/platform-contracts";
import { QueryClientProvider } from "@tanstack/react-query";
import type { ComponentType, ReactElement, ReactNode } from "react";
import { createElement, isValidElement } from "react";
import { build } from "vite";

import { IncidentOperationsApiError } from "../src/incident-operations-api.ts";
import { DefinitionApiError } from "../src/definitions-api.ts";
import { createQueryClient } from "../src/query-client.ts";
import { TimerStartsApiError } from "../src/timer-starts-api.ts";
import { workTaskRowId } from "../src/work-task-row.ts";
import { WorkApiError } from "../src/work-tasks-api.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit", "@tanstack/react-query", "@tanstack/react-router"] as const;
const parts = await bundled("timer-starts-panel.tsx", "action-history-stream.tsx", "incident-audit-panel.tsx", "process-instance-search-panel.tsx", "open-work-task.tsx");

type Drawn = Readonly<{ children?: ReactNode }> & Readonly<Record<string, unknown>>;
const elementsOf = (node: ReactNode): readonly Drawn[] => Array.isArray(node) ? node.flatMap(elementsOf)
  : isValidElement<Drawn>(node) ? [node.props, ...elementsOf(node.props.children)] : [];

/** The part `name` in a tab that is seen, drawn anew after each step. */
function opened(t: TestContext, name: string, props: object) {
  visibleBrowser(t);
  Object.assign(globalThis, { requestAnimationFrame: () => 0 });
  const page = pageOf(() => (parts[name] as unknown as (own: object) => ReactElement<Drawn>)(props));
  t.after(() => { page.leave(); Reflect.deleteProperty(globalThis, "requestAnimationFrame"); });
  const settle = async (): Promise<void> => { await page.settle(); page.draw(); await page.settle(); };
  const find = (has: (props: Drawn) => boolean): Drawn | undefined => elementsOf(page.result).find(has);
  return {
    settle,
    find,
    props: () => page.result.props,
    /** What stands in the alerts of the part. */
    alerts: () => elementsOf(page.result).filter(({ role }) => role === "alert").map(({ children }) => [children].flat().join("")).join(" "),
    press: async (label: string): Promise<void> => {
      (find(({ children, onPress }) => onPress !== undefined && [children].flat().join("") === label)!.onPress as () => void)();
      await settle();
    },
  };
}

/** Answers each request with the next of `answers`, and refuses where there is none. */
const answering = (refusal: Error, ...answers: readonly object[]) => {
  const left = [...answers];
  return async (): Promise<object> => left.shift() ?? Promise.reject(refusal);
};

const refusedTimers = new TimerStartsApiError(403, "forbidden", "The timers are for the operations group only.");

test("the timers go, whether the person or the page itself read them again", async (t) => {
  const timers = { timerStarts: [{ processId: "Nightly", version: 4, pending: true, notMade: [] }], more: false };
  const told = "The timers could not be read: The timers are for the operations group only.";
  const read = async (again: (page: ReturnType<typeof opened>) => Promise<void>): Promise<void> => {
    const page = opened(t, "TimerStartsPanel", { api: { list: answering(refusedTimers, timers) } });
    await page.settle();
    assert.equal(page.props().list, timers);
    await again(page);
    const { list, notice, unread } = page.props();
    assert.deepEqual([list, unread, notice], [null, null, { tone: "error", message: told }]);
  };
  await read(async (page) => {
    (page.props().onReload as () => void)();
    await page.settle();
  });
  t.mock.timers.enable({ apis: ["setInterval"] });
  await read(async (page) => {
    t.mock.timers.tick(20_000);
    await page.settle();
  });
});

test("the question about a timer closes with the list it was asked from", async (t) => {
  const timer = { processId: "Nightly", version: 4, state: "active", pending: false, engineLacks: null, notMade: [], schedule: null };
  const shown = { list: { timerStarts: [timer], more: false } as object | null, nowMs: 0, notice: null, unread: null, busy: false, onChange: () => undefined, onDone: () => undefined, onReload: () => undefined };
  const page = opened(t, "TimerStarts", shown);
  const isAsked = () => page.find(({ onConfirm }) => onConfirm !== undefined)!.isOpen;
  const { columns } = page.find(({ rows, columns }) => rows !== undefined && columns !== undefined) as unknown as Readonly<{ columns: readonly Readonly<{ id: string; cell: (row: object) => ReactNode }>[] }>;
  const hold = elementsOf(columns.find(({ id }) => id === "action")!.cell({ ...timer, state: "held" })).find(({ onPress }) => onPress !== undefined)!;
  (hold.onPress as () => void)();
  await page.settle();
  assert.equal(isAsked(), true);
  shown.list = null;
  await page.settle();
  assert.equal(isAsked(), false);
});

const history = { events: [{ eventId: "event-1", actorId: "olga" }], marks: [], completeness: {}, nextCursor: "next" };
const refusedActions = new IncidentOperationsApiError(403, "forbidden", "Only operators may read these actions.");

for (const { name, more, own } of [
  { name: "ActionHistoryStream", more: "Load more operator actions", own: (read: unknown) => ({ kind: "incident", read }) },
  { name: "IncidentAuditPanel", more: "Next audit page", own: (readAudit: unknown) => ({ isActive: true, api: { readAudit } }) },
]) {
  test(`who did what goes from the ${name} once its next page is refused`, async (t) => {
    const page = opened(t, name, own(answering(refusedActions, history)));
    await page.settle();
    const rows = () => page.find((props) => "rows" in props)?.rows as readonly unknown[] | undefined;
    assert.equal(rows()?.length, 1);
    await page.press(more);
    assert.equal(rows(), undefined);
    assert.equal(page.find(({ children }) => children === more), undefined);
    assert.match(page.alerts(), /Only operators may read these actions\./u);
  });
}

const found = (own: object) => ({ instances: [{ processInstanceId: "by-anna", definition: { processId: "Order", version: 1 } }], takenUp: [], released: [], nextCursor: "next", ...own });
const ofOperators = { businessKeys: [{ processInstanceId: "by-anna", businessKey: "4711" }], startedBy: [{ processInstanceId: "by-anna", person: "anna" }] };

function openedSearch(t: TestContext, search: () => Promise<object>) {
  const page = opened(t, "ProcessInstanceSearchPanel", { isActive: true, api: { search, loadMore: search }, executionApi: { invalidate: () => undefined } });
  const table = () => page.find((props) => "starters" in props) as unknown as Readonly<{ instances: readonly object[]; keys: ReadonlyMap<string, object>; starters: ReadonlyMap<string, string> }>;
  return {
    ...page,
    submit: async (): Promise<void> => {
      (page.find(({ onSubmit }) => onSubmit !== undefined)!.onSubmit as (event: object) => void)({ preventDefault: () => undefined });
      await page.settle();
    },
    listed: () => [table().instances.length, table().keys.size, table().starters.size],
    hasKeyField: () => page.find((props) => props.name === "businessKey") !== undefined,
  };
}

const refusedKeys = new DefinitionApiError(403, "forbidden", "Only operators may search by a business key.");

for (const again of ["Search", "Load more"]) {
  test(`the instances go with their keys and the names of their starters once “${again}” by a key is refused`, async (t) => {
    const answers: (object | Error)[] = [found(ofOperators), found(ofOperators), refusedKeys];
    const page = openedSearch(t, async () => {
      const answer = answers.shift() ?? found({});
      if (answer instanceof Error) throw answer;
      return answer;
    });
    await page.settle();
    await page.submit();
    assert.deepEqual([page.listed(), page.hasKeyField()], [[1, 1, 1], true]);
    await (again === "Search" ? page.submit() : page.press("Load more"));
    assert.deepEqual([page.listed(), page.hasKeyField()], [[0, 0, 0], false]);
    assert.equal(page.find(({ children }) => children === "Load more"), undefined);
    assert.equal(page.alerts(), "Only operators may search by a business key.");
  });
}

test("an answer that no longer names who started its instances takes the names of the answers before it away", async (t) => {
  const page = openedSearch(t, answering(refusedKeys, found(ofOperators), found(ofOperators), found({})));
  await page.settle();
  await page.submit();
  await page.submit();
  assert.deepEqual(page.listed(), [1, 0, 0]);
});

test("a linked task that the platform no longer shows to the person cannot be claimed from what was read before", async () => {
  const task = { hostingInstance: { processInstanceId: "order" }, task: { id: { processInstanceId: "order", elementId: "Check", activation: 1 } }, claim: null } as unknown as PublicWorkTask;
  const free = { workTask: task, form: null };
  let isOpen = true;
  const getTask = async (): Promise<object> => {
    if (!isOpen) throw new WorkApiError(404, "notFound", "This task is not open for you.");
    return free;
  };
  const client = createQueryClient();
  const page = pageOf(() => (parts["OpenWorkTask"] as unknown as (own: object) => ReactElement<Drawn>)({ api: { getTask }, rowId: workTaskRowId(task), listed: null, claimError: null }),
    (children) => createElement(QueryClientProvider, { client, children }));
  const linked = async (): Promise<readonly unknown[]> => {
    do {
      await new Promise((resolve) => setTimeout(resolve, 5));
      await page.settle();
    } while (client.isFetching() > 0);
    page.draw();
    const { detail, error } = elementsOf(page.result).find((props) => "link" in props) as unknown as Readonly<{ detail: unknown; error: Error | null }>;
    return [detail, error?.message];
  };
  assert.deepEqual(await linked(), [free, undefined]);
  isOpen = false;
  await client.invalidateQueries({ queryKey: ["work"] });
  assert.deepEqual(await linked(), [undefined, "This task is not open for you."]);
  page.leave();
  client.clear();
});

async function bundled(...files: readonly string[]): Promise<Readonly<Record<string, ComponentType<object>>>> {
  const entry = "virtual:bundled";
  const built = await build({
    configFile: false, logLevel: "silent",
    plugins: [{
      name: "bundled-sources",
      resolveId: (id) => id === entry ? id : null,
      load: (id) => id === entry ? files.map((file) => `export * from ${JSON.stringify(fileURLToPath(new URL(`../src/${file}`, import.meta.url)))};`).join("\n") : null,
    }],
    build: {
      minify: false, ssr: true, target: "esnext", write: false,
      rollupOptions: {
        input: entry, output: { inlineDynamicImports: true },
        external: (id) => dependencies.includes(id as typeof dependencies[number]) || id.includes("bpmn-js-factory"),
      },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected build result of the refused parts.");
  const chunk = built.output.find((output) => output.type === "chunk" && output.isEntry);
  if (chunk === undefined || chunk.type !== "chunk") throw new Error("The test bundle of the refused parts is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) for (const quote of ["'", '"']) {
    runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Readonly<Record<string, ComponentType<object>>>;
}
