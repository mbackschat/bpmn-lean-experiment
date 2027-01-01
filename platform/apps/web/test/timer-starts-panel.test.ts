/** The page Operations, Timers: what stands there of each timer, and what is told after something was done on it. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicTimerStart, TimerStartListResponse } from "@bpmn-lean/platform-contracts";
import { createElement, isValidElement } from "react";
import type { ComponentType, ReactElement, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { TimerStartsApiClient, failedChangeText } from "../src/timer-starts-api.ts";
import { pageOf } from "./hook-page.ts";

type PanelModule = typeof import("../src/timer-starts-panel.tsx");
const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { TimerStarts } = await loadPanel();

const at = "2026-12-29T02:00:00.000Z";
const timer: PublicTimerStart = {
  processId: "Nightly", version: 4, startEventId: "S", schedule: null, state: "active", revision: 7, pending: false,
  engineLacks: null, readAt: new Date().toISOString(), setBy: { by: "inherited", actorId: null, fromVersion: 3, at }, nextDueAt: at, startingDueAt: at, lastStart: { dueAt: at, processInstanceId: "by-timer" },
  lastStartByHand: { state: "requested", processInstanceId: "by-hand", actorId: "olga", at },
  notMade: [
    { reason: "skipped", refusal: null, count: 3, atLeast: false, firstDueAt: at, lastDueAt: at, done: { count: 3, actorId: "olga", at } },
    { reason: "refused", refusal: "some-code", count: 2, atLeast: false, firstDueAt: at, lastDueAt: at, done: null },
  ],
};

test("a timer shows its state with the source, its next date, what is requested and what started, and one change", () => {
  const html = render([timer]);
  for (const text of ["Nightly", "Active. It starts instances by itself.", "Inherited from version 3", "29 December 2026, 02:00 UTC", "Start requested for", "Started for", "Start by hand requested by olga"]) {
    assert.ok(html.includes(text), text);
  }
  assert.match(html, /<button[^>]*aria-label="Hold timer of Nightly, version 4"[^>]*>Hold timer<\/button>/u);
  assert.match(html, /aria-label="Open Process instance by-timer"/u);
  assert.doesNotMatch(html, /Open Process instance by-hand/u, "nobody can open an instance that is not confirmed");
});

test("only the dates that nobody is done with stand apart, each with its Done", () => {
  const html = render([timer]);
  assert.match(html, /some-code/u);
  assert.equal(html.match(/>\s*Mark as done\s*<\/button>/gu)?.length, 1);
  assert.match(html, /aria-label="Mark as done: dates refused with some-code of Nightly, version 4"/u);
  assert.doesNotMatch(render([{ ...timer, notMade: [timer.notMade[0]!] }]), /Dates without an instance/u);
});

test("a held timer can be released once the engine confirmed the hold, and an ended one cannot be changed", () => {
  const held = { ...timer, state: "held", startingDueAt: null } as const;
  assert.match(render([held]), /Automatic starts are paused\. Starts by hand are available\..*<button[^>]*aria-label="Release timer of Nightly, version 4"/su);
  assert.doesNotMatch(render([held]), /Ask the engine again/u);
  const pending = render([{ ...held, pending: true }]);
  assert.doesNotMatch(pending, /Release timer/u);
  assert.match(pending, /<button[^>]*aria-label="Ask the engine again to hold the timer of Nightly, version 4"[^>]*>Ask the engine again<\/button>/u);
  assert.doesNotMatch(render([{ ...held, state: "finished" }]), /Release timer|Hold timer/u);
});

test("a timer whose version the engine lost can be held but not released, and one that stands in for it cannot be changed", () => {
  assert.match(render([{ ...timer, engineLacks: "version", pending: true }]), /has lost this version.*Hold timer<\/button>/su);
  const held = { ...timer, state: "held", startingDueAt: null, pending: false } as const;
  for (const engineLacks of ["version", "laterVersion"] as const) {
    const html = render([{ ...held, engineLacks }]);
    assert.match(html, /None until the process is deployed again/u);
    assert.doesNotMatch(html, /Release timer|Starts by hand are available/u);
  }
});

test("a state that is older than readings are is told with its date", () => {
  assert.doesNotMatch(render([timer]), /As it was on/u);
  const old = { timerStarts: [{ ...timer, readAt: at }], more: false };
  assert.match(markup(old, { nowMs: Date.parse(at) + 600_000 }), /<strong>As it was on 29 December 2026, 02:00 UTC/u);
  assert.doesNotMatch(markup(old, { nowMs: Date.parse(at) + 60_000 }), /As it was on/u, "the age is that of the reading, not of the drawing");
});

test("what somebody did is told where the focus can go, and a reading that failed is told beside the list", () => {
  const html = markup({ timerStarts: [timer], more: false }, { notice: { tone: "status", message: "Not held yet." }, unread: "No answer." });
  assert.match(html, /<p[^>]*role="status"[^>]*tabindex="-1"[^>]*>Not held yet\.<\/p>/u);
  assert.match(html, /could not read the timers again: No answer\. It shows them as they were before/u);
  assert.match(html, /Hold timer of Nightly/u);
});

test("the page says when there is no timer, when there are more, and nothing of either before it has read them", () => {
  assert.match(render([]), /No deployed process starts by a timer\./u);
  assert.match(render([timer], true), /There are more timers than these 1\./u);
  assert.doesNotMatch(markup(null), /No deployed process/u);
});

test("timers that are missing because the platform cannot read their record are counted, and the page never says then that there are none", () => {
  const html = markup({ timerStarts: [], more: false, unnamed: 1 }).replaceAll("<!-- -->", "");
  assert.match(html, /role="alert">1 timer is missing here, because the platform cannot read its record\..*may go on starting instances/u);
  assert.doesNotMatch(html, /No deployed process/u);
});

test("a refusal of the platform is told as it stands, and after any other failure nobody is told that nothing was changed", async () => {
  const api = (status: number, body: unknown) => new TimerStartsApiClient("http://test", async () => new Response(JSON.stringify(body), { status, headers: { "content-type": "application/json" } }));
  const failure = async (status: number, body: unknown) => await api(status, body).change(timer, { state: "held", revision: 7 }).then(() => assert.fail("the change was answered"), failedChangeText);
  assert.equal((await failure(409, { error: { code: "conflict", message: "Somebody changed this timer meanwhile. Nothing was changed now." } })), "Somebody changed this timer meanwhile. Nothing was changed now.");
  assert.match((await failure(500, { error: { code: "internalFailure", message: "The timer request could not be completed." } })), /^It is not known whether this was done:/u);
  assert.match(failedChangeText(new TypeError("fetch failed")), /^It is not known whether this was done: fetch failed\. Look at the timer/u);
});

test("the client names the version, the revision and the dates it is about", async () => {
  const sent: string[] = [];
  const client = new TimerStartsApiClient("http://test", async (input, init) => {
    sent.push(`${init?.method} ${new URL(String(input)).pathname} ${String(init?.body)}`);
    return Response.json(init?.method === "GET" ? { timerStarts: [timer], more: false } : init?.method === "PUT" ? { timerStart: timer, alsoHeld: [] } : { timerStart: timer });
  });
  assert.deepEqual((await client.list()).timerStarts, [timer]);
  await client.change(timer, { state: "held", revision: 7 });
  await client.done(timer, { reason: "refused", refusal: "some-code", count: 2 });
  assert.deepEqual(sent, [
    "GET /api/v1/timer-starts undefined",
    'PUT /api/v1/definitions/Nightly/versions/4/timer-start {"state":"held","revision":7}',
    'POST /api/v1/definitions/Nightly/versions/4/timer-start/done {"reason":"refused","refusal":"some-code","count":2}',
  ]);
});

function render(timerStarts: TimerStartListResponse["timerStarts"], more = false): string {
  return markup({ timerStarts, more });
}

function markup(list: TimerStartListResponse | null, over: Partial<Pick<Parameters<PanelModule["TimerStarts"]>[0], "notice" | "unread" | "nowMs">> = {}): string {
  const none = (): void => undefined;
  return renderToStaticMarkup(createElement(TimerStarts as ComponentType<Parameters<PanelModule["TimerStarts"]>[0]>, {
    list, nowMs: Date.parse(at), notice: null, unread: null, busy: false, openInstance: none, onChange: none, onDone: none, onReload: none, ...over,
  }));
}

async function loadPanel(): Promise<PanelModule> {
  const built = await build({
    configFile: false, logLevel: "silent",
    build: {
      minify: false, ssr: fileURLToPath(new URL("../src/timer-starts-panel.tsx", import.meta.url)), target: "esnext", write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected timers page build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The timers page test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) for (const quote of ["'", '"']) {
    runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as PanelModule;
}

type Click = Readonly<{ detail: number; timeStamp: number }>;
type Row = Readonly<{ entry: Readonly<{ reason: string }> }>;
type Table = Readonly<{
  children?: ReactNode;
  rows?: readonly Row[];
  columns?: readonly Readonly<{ id: string; cell: (row: Row) => ReactNode }>[];
}>;
const elementsOf = (node: ReactNode): readonly Table[] => Array.isArray(node) ? node.flatMap(elementsOf)
  : isValidElement<Table>(node) ? [node.props, ...elementsOf(node.props.children)] : [];

test("a quick second click marks no other date as done, where the entry that went has moved it up", async () => {
  const open = { ...timer, notMade: [{ ...timer.notMade[0]!, done: null }, timer.notMade[1]!] };
  let list: TimerStartListResponse = { timerStarts: [open], more: false };
  const done: string[] = [];
  const page = pageOf(() => (TimerStarts as unknown as (props: object) => ReactElement)({
    list, nowMs: Date.parse(at), notice: null, unread: null, busy: false, onChange: () => undefined, onReload: () => undefined,
    onDone: (_timer: unknown, entry: Readonly<{ reason: string }>) => { done.push(entry.reason); },
  }));
  await page.settle();
  const click = (detail: number, timeStamp: number): void => {
    const table = elementsOf(page.result).find(({ columns }) => columns?.some(({ id }) => id === "action"))!;
    const cell = table.columns!.find(({ id }) => id === "action")!.cell(table.rows![0]!);
    const { onClick, onPress } = elementsOf(cell as ReactNode)
      .find((props) => (props as { children?: unknown }).children === "Mark as done") as unknown as Readonly<{ onPress?: (click: Click) => void; onClick?: (click: Click) => void }>;
    (onClick ?? onPress)!({ detail, timeStamp });
  };
  click(1, performance.now() + 600);
  list = { timerStarts: [{ ...open, notMade: [timer.notMade[1]!] }], more: false };
  page.draw();
  await page.settle();
  click(2, performance.now() + 600);
  click(1, 0);
  assert.deepEqual(done, ["skipped"]);
  await page.settle();
  assert.ok(renderToStaticMarkup(page.result).includes("The list had just changed, so this click was not taken. Press again."), "the click is told as not taken");
  click(1, performance.now() + 600);
  page.leave();
  assert.deepEqual(done, ["skipped", "refused"]);
});

test("a quick second click asks the engine nothing again, where a date that went has moved that button up", async () => {
  const held: PublicTimerStart = { ...timer, state: "held", pending: true, notMade: [{ ...timer.notMade[0]!, done: null }] };
  let list: TimerStartListResponse = { timerStarts: [held], more: false };
  const asked: string[] = [];
  const page = pageOf(() => (TimerStarts as unknown as (props: object) => ReactElement)({
    list, nowMs: Date.parse(at), notice: null, unread: null, busy: false, onReload: () => undefined, onDone: () => undefined,
    onChange: (_timer: unknown, wish: string) => { asked.push(wish); },
  }));
  await page.settle();
  list = { timerStarts: [{ ...held, notMade: [] }], more: false };
  page.draw();
  await page.settle();
  const click = (detail: number, timeStamp: number): void => {
    const table = elementsOf(page.result).find((props) => (props as { "aria-label"?: string })["aria-label"] === "Timers")!;
    const cell = table.columns!.find(({ id }) => id === "action")!.cell(table.rows![0]!);
    const { onClick, onPress } = elementsOf(cell as ReactNode)
      .find((props) => (props as { children?: unknown }).children === "Ask the engine again") as unknown as Readonly<{ onPress?: (click: Click) => void; onClick?: (click: Click) => void }>;
    (onClick ?? onPress)!({ detail, timeStamp });
  };
  click(2, performance.now() + 600);
  click(1, 0);
  assert.deepEqual(asked, []);
  await page.settle();
  assert.ok(renderToStaticMarkup(page.result).includes("The list had just changed, so this click was not taken. Press again."), "the click is told as not taken");
  click(1, performance.now() + 600);
  page.leave();
  assert.deepEqual(asked, ["held"]);
});
