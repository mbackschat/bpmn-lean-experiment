/** What the page of a version's planned starts holds while its server answers, refuses or is away. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { DefinitionScheduleStatus, PublicApiErrorCode } from "@bpmn-lean/platform-contracts";
import type { DefinitionSchedule, DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import { isValidElement } from "react";
import type { ReactElement, ReactNode } from "react";
import { build } from "vite";

import { DefinitionApiError } from "../src/definitions-api.ts";
import type { DefinitionScheduleApiClient } from "../src/definition-schedule-api.ts";
import { useDefinitionSchedules } from "../src/use-definition-schedules.ts";
import { pageOf } from "./hook-page.ts";

const definition = { processId: "Order", version: 2 } as DeployedDefinitionVersion;
const entry = (scheduleId: string, status: DefinitionSchedule["status"], more: object = {}) => ({ scheduleId, status, instance: null, ...more }) as unknown as DefinitionSchedule;
const away = async (): Promise<never> => { throw new TypeError("network unavailable"); };
const idTaken = async (): Promise<never> => { throw new DefinitionApiError(409, PublicApiErrorCode.ScheduleIdTaken, "It is stored, but its ID is in use."); };

async function opened(over: Partial<Record<keyof DefinitionScheduleApiClient, unknown>>) {
  const api = {
    list: async () => ({ definition, schedules: [] }), occurrences: async () => ({ occurrences: [{ dueAt: "2027-01-01T00:00:00.000Z" }] }), ...over,
  } as unknown as DefinitionScheduleApiClient;
  const page = pageOf(() => useDefinitionSchedules(api, definition, true));
  await page.settle();
  return page;
}
const shown = ({ result: { schedules, isKnownEmpty, listError, error } }: Awaited<ReturnType<typeof opened>>) =>
  ({ schedules: schedules.map(({ scheduleId, status }) => [scheduleId, status]), isKnownEmpty, listError, error });

test("a version has no planned starts only where its list says so, not where the list could not be read", async () => {
  const empty = await opened({});
  assert.deepEqual(shown(empty), { schedules: [], isKnownEmpty: true, listError: null, error: null });
  empty.leave();
  const api = { list: away as () => Promise<unknown> };
  const page = await opened({ list: () => api.list() });
  assert.deepEqual(shown(page), { schedules: [], isKnownEmpty: false, listError: "network unavailable", error: null }, "the dates read after it do not take the error away");
  api.list = async () => ({ definition, schedules: [] });
  await page.result.refreshList();
  await page.settle();
  assert.deepEqual(shown(page), { schedules: [], isKnownEmpty: true, listError: null, error: null });
  page.leave();
});

test("nothing says that there are none beside another error either", async () => {
  const page = await opened({ occurrences: away });
  assert.deepEqual(shown(page), { schedules: [], isKnownEmpty: false, listError: null, error: "network unavailable" });
  page.leave();
});

test("a cancellation or a creation that meets a taken ID is told, and its entry shown as it stands now", async () => {
  const [planned, cancelled] = [entry("evening", DefinitionScheduleStatus.IdTaken, { cancelling: false }), entry("evening", DefinitionScheduleStatus.IdTaken, { cancelling: true })];
  const cancelling = await opened({ list: async () => ({ definition, schedules: [planned] }), cancel: idTaken, get: async () => cancelled });
  await cancelling.result.cancel(planned);
  await cancelling.settle();
  assert.deepEqual([cancelling.result.schedules, cancelling.result.error], [[cancelled], "It is stored, but its ID is in use."]);
  cancelling.leave();

  const creating = await opened({ create: idTaken, get: async () => planned });
  const proposed = creating.result.scheduleId;
  await creating.result.create();
  await creating.settle();
  assert.deepEqual([creating.result.schedules, creating.result.error], [[planned], "It is stored, but its ID is in use."]);
  assert.notEqual(creating.result.scheduleId, proposed, "the stored one keeps its ID");
  creating.leave();
});

test("a cancellation or a creation that is stored without standing in the engine is told, and its entry shown as it stands now", async () => {
  const notInForce = async (): Promise<never> => { throw new DefinitionApiError(409, PublicApiErrorCode.ScheduleNotInForce, "It is stored, but not confirmed."); };
  const [planned, cancelled] = [false, true].map((cancelling) => entry("evening", DefinitionScheduleStatus.Unconfirmed, { cancelling })) as [DefinitionSchedule, DefinitionSchedule];
  const page = await opened({ list: async () => ({ definition, schedules: [planned] }), cancel: notInForce, create: notInForce, get: async () => cancelled });
  await page.result.cancel(planned);
  await page.settle();
  assert.deepEqual([page.result.schedules, page.result.error], [[cancelled], "It is stored, but not confirmed."]);
  const proposed = page.result.scheduleId;
  await page.result.create();
  await page.settle();
  assert.notEqual(page.result.scheduleId, proposed, "the stored one keeps its ID");
  page.leave();
});

test("an entry that cannot be read after it met a taken ID leaves the refusal told", async () => {
  const planned = entry("evening", DefinitionScheduleStatus.IdTaken, { cancelling: false });
  const page = await opened({ list: async () => ({ definition, schedules: [planned] }), cancel: idTaken, get: away });
  await page.result.cancel(planned);
  await page.settle();
  assert.deepEqual([page.result.schedules, page.result.error, page.result.busy], [[planned], "It is stored, but its ID is in use.", null]);
  page.leave();
});

test("a list that lacks a damaged planned start says how many, and never that there are none", async () => {
  const page = await opened({ list: async () => ({ definition, schedules: [], unnamed: 1 }) });
  assert.deepEqual([page.result.unnamed, page.result.isKnownEmpty], [1, false]);
  page.leave();
});

test("a press after a planned start was made sends nothing until another date is chosen, also once the plan is cancelled", async () => {
  const [one, two] = ["2027-01-01T00:00:00.000Z", "2027-01-02T00:00:00.000Z"];
  const planned: string[] = [];
  const page = await opened({
    occurrences: async () => ({ occurrences: [{ dueAt: one }, { dueAt: two }] }),
    create: async (_definition: unknown, scheduleId: string, { dueAt }: { dueAt: string }) => { planned.push(dueAt); return entry(scheduleId, DefinitionScheduleStatus.Scheduled, { definition, dueAt }); },
    cancel: async (_definition: unknown, scheduleId: string) => entry(scheduleId, DefinitionScheduleStatus.Cancelled, { definition, dueAt: two }),
  });
  // The handler the page had when it was pressed, which a press uses that arrives before the page is drawn anew.
  const first = page.result.create;
  await first();
  await first();
  await page.settle();
  await page.result.create();
  await page.settle();
  assert.deepEqual([planned, page.result.isPlanned, page.result.error], [[one], true, null]);
  page.result.select(two);
  await page.settle();
  assert.equal(page.result.isPlanned, false);
  await page.result.create();
  await page.settle();
  const made = page.result.schedules.find(({ dueAt }) => dueAt === two)!;
  await page.result.cancel(made);
  await page.settle();
  assert.deepEqual([page.result.isPlanned, page.result.holder?.scheduleId, page.result.holder?.status], [false, made.scheduleId, DefinitionScheduleStatus.Cancelled]);
  await page.result.create();
  await page.settle();
  assert.deepEqual([planned, page.result.error], [[one, two], null], "the server would refuse it");
  page.leave();
});

test("a date that another person's planned start holds by now is refused, and that entry shown", async () => {
  const dueAt = "2027-01-01T00:00:00.000Z";
  const theirs = entry("evening", DefinitionScheduleStatus.Cancelled, { definition, dueAt });
  const lists: DefinitionSchedule[][] = [[], [theirs]];
  const page = await opened({
    list: async () => ({ definition, schedules: lists.shift() }),
    create: async () => { throw new DefinitionApiError(409, PublicApiErrorCode.Conflict, "This date cannot be planned again."); },
  });
  assert.equal(page.result.holder, null);
  await page.result.create();
  await page.settle();
  assert.deepEqual([page.result.schedules, page.result.holder, page.result.error], [[theirs], theirs, "This date cannot be planned again."]);
  page.leave();
});

test("a plan that is stored without standing in the engine is not told as created", async () => {
  const notInForce = async (): Promise<never> => { throw new DefinitionApiError(409, PublicApiErrorCode.ScheduleNotInForce, "It is stored, but not confirmed."); };
  const stored = await opened({ create: notInForce, get: async () => entry("evening", DefinitionScheduleStatus.Unconfirmed) });
  await stored.result.create();
  await stored.settle();
  assert.deepEqual([stored.result.isPlanned, stored.result.isStoredOnly], [true, true]);
  stored.leave();
  const created = await opened({ create: async (_definition: unknown, scheduleId: string) => entry(scheduleId, DefinitionScheduleStatus.Scheduled) });
  await created.result.create();
  await created.settle();
  assert.deepEqual([created.result.isPlanned, created.result.isStoredOnly], [true, false]);
  created.leave();
});

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;

async function loadPanel(): Promise<(props: object) => ReactElement> {
  const built = await build({
    configFile: false, logLevel: "silent",
    build: {
      minify: false, ssr: fileURLToPath(new URL("../src/definition-schedule-panel.tsx", import.meta.url)), target: "esnext", write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected schedule panel build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The schedule panel test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) for (const quote of ["'", '"']) {
    runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return (await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Readonly<{ DefinitionSchedulePanel: (props: object) => ReactElement }>).DefinitionSchedulePanel;
}

type Entry = Readonly<{ children?: ReactNode; schedule?: DefinitionSchedule; dropped?: ReactElement<Readonly<{ role?: string; children?: ReactNode }>> | null; onCancel?: (click: Readonly<{ detail: number; timeStamp: number }>) => void }>;
const elementsOf = (node: ReactNode): readonly Entry[] => Array.isArray(node) ? node.flatMap(elementsOf)
  : isValidElement<Entry>(node) ? [node.props, ...elementsOf(node.props.children)] : [];

const textOf = (node: ReactNode): string => Array.isArray(node) ? node.map(textOf).join("")
  : isValidElement<Entry>(node) ? textOf(node.props.children) : typeof node === "string" ? node : "";

test("a quick second click cancels no planned start, where the entry that went has moved another up", async () => {
  const DefinitionSchedulePanel = await loadPanel();
  const timed = { ...definition, startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "S", durationMs: 1 }] } };
  const gone = entry("a", DefinitionScheduleStatus.OutcomeUnknown, { timerStart: { startEventId: "S" } });
  const planned = entry("b", DefinitionScheduleStatus.Scheduled, { timerStart: { startEventId: "S" } });
  const cancelled: string[] = [];
  const api = {
    list: async () => ({ definition, schedules: [gone, planned] }),
    occurrences: async () => ({ occurrences: [] }),
    cancel: async (_definition: unknown, scheduleId: string) => {
      cancelled.push(scheduleId);
      return scheduleId === "a" ? gone : entry(scheduleId, DefinitionScheduleStatus.Cancelled);
    },
  };
  const page = pageOf(() => DefinitionSchedulePanel({ api, definition: timed }));
  await page.settle();
  const click = async (detail: number, timeStamp: number): Promise<void> => {
    elementsOf(page.result).find((element) => element.schedule !== undefined)!.onCancel!({ detail, timeStamp });
    await page.settle();
  };
  await click(1, performance.now() + 600);
  // The mouse's second click of the pair, and a finger's second tap, which may come without a count.
  await click(2, performance.now() + 600);
  await click(1, 0);
  assert.deepEqual(cancelled, ["a"]);
  await click(1, performance.now() + 600);
  page.leave();
  assert.deepEqual(cancelled, ["a", "b"]);
});

test("the page names the planned start that holds the chosen date, before anybody tries, and its button takes no press", async () => {
  const DefinitionSchedulePanel = await loadPanel();
  const timed = { ...definition, startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "S", durationMs: 1 }] } };
  const dueAt = "2027-01-01T00:00:00.000Z";
  const shownWith = async (status: DefinitionSchedule["status"], more: object = {}) => {
    const held = entry("evening", status, { definition, dueAt, timerStart: { startEventId: "S" }, ...more });
    const api = { list: async () => ({ definition, schedules: [held] }), occurrences: async () => ({ occurrences: [{ dueAt }] }) };
    const page = pageOf(() => DefinitionSchedulePanel({ api, definition: timed }));
    await page.settle();
    const elements = elementsOf(page.result) as readonly Readonly<Record<string, unknown>>[];
    const button = elements.find(({ type }) => type === "submit")!;
    const said = textOf(elements.find(({ role }) => role === "status")!.children as ReactNode);
    page.leave();
    return [button["aria-disabled"], said];
  };
  assert.deepEqual(await shownWith(DefinitionScheduleStatus.Cancelled), [true,
    "This date cannot be planned again for this version: its planned start evening was cancelled, and that is final. Choose another date, or start the process by hand at that time, unless its own timer is active, which starts an instance at that date by itself. Operations, Timers, shows whether it is."]);
  const taken = "This version already has the planned start evening for this date, and a date takes only one. The list below tells how it stands. Choose another date to plan a further one.";
  assert.deepEqual(await shownWith(DefinitionScheduleStatus.Scheduled), [true, taken]);
  assert.deepEqual(await shownWith(DefinitionScheduleStatus.Unconfirmed, { cancelling: true }), [true, taken], "it may still start its instance");
});

test("a click that the rule drops is told at its button until the next press", async (t) => {
  const presses = new Set<(event: Readonly<{ detail: number }>) => void>();
  Object.assign(globalThis, { document: {
    addEventListener: (type: string, listener: (event: Readonly<{ detail: number }>) => void) => { if (type === "click") presses.add(listener); },
    removeEventListener: (_type: string, listener: (event: Readonly<{ detail: number }>) => void) => { presses.delete(listener); },
  } });
  t.after(() => { Reflect.deleteProperty(globalThis, "document"); });
  const DefinitionSchedulePanel = await loadPanel();
  const timed = { ...definition, startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "S", durationMs: 1 }] } };
  const gone = entry("a", DefinitionScheduleStatus.OutcomeUnknown, { timerStart: { startEventId: "S" } });
  const api = {
    list: async () => ({ definition, schedules: [gone, entry("b", DefinitionScheduleStatus.Scheduled, { timerStart: { startEventId: "S" } })] }),
    occurrences: async () => ({ occurrences: [] }),
    // Removing the first entry is what moves the other, whose own cancellation gets no answer here.
    cancel: async (_definition: unknown, scheduleId: string) => scheduleId === "a" ? gone : await new Promise(() => undefined),
  };
  const page = pageOf(() => DefinitionSchedulePanel({ api, definition: timed }));
  await page.settle();
  const item = (scheduleId: string): Entry => elementsOf(page.result).find((element) => element.schedule?.scheduleId === scheduleId)!;
  const told = () => item("b").dropped?.props.children ?? null;
  const click = async (detail: number, timeStamp: number): Promise<void> => {
    item("b").onCancel!({ detail, timeStamp });
    await page.settle();
  };
  const elsewhere = async (detail: number): Promise<void> => {
    for (const press of [...presses]) press({ detail });
    await page.settle();
  };
  const dropped = "The list had just changed, so this click was not taken. Press again.";
  item("a").onCancel!({ detail: 1, timeStamp: performance.now() + 600 });
  await page.settle();
  await click(2, 0);
  assert.equal(told(), null, "the second click of a pair says nothing");
  await click(1, 0);
  assert.equal(told(), dropped);
  assert.equal(item("b").dropped!.props.role, "alert");
  await elsewhere(2);
  await click(2, 0);
  assert.equal(told(), dropped, "the second click of the pair takes nothing away");
  await elsewhere(1);
  assert.equal(told(), null);
  await click(1, 0);
  assert.equal(told(), dropped);
  await click(1, performance.now() + 600);
  assert.equal(told(), null, "a click that is taken");
  page.leave();
});
