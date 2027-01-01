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
import { clickButton, clickConfirm } from "./shared-button.ts";

const definition = { processId: "Order", version: 2 } as DeployedDefinitionVersion;
const entry = (scheduleId: string, status: DefinitionSchedule["status"], more: object = {}) => ({ scheduleId, status, instance: null, ...more }) as unknown as DefinitionSchedule;
const away = async (): Promise<never> => { throw new TypeError("network unavailable"); };
const idTaken = async (): Promise<never> => { throw new DefinitionApiError(409, PublicApiErrorCode.ScheduleIdTaken, "It is stored, but its ID is in use."); };

async function opened(over: Partial<Record<keyof DefinitionScheduleApiClient, unknown>>, onForbidden: () => void = () => undefined) {
  const api = {
    list: async () => ({ definition, schedules: [] }), occurrences: async () => ({ occurrences: [{ dueAt: "2027-01-01T00:00:00.000Z" }] }), ...over,
  } as unknown as DefinitionScheduleApiClient;
  const page = pageOf(() => useDefinitionSchedules(api, definition, true, onForbidden));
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

test("a plan or a cancellation by somebody who left the operations group is told as refused, asks who they are now and shows what an earlier try did", async () => {
  const dueAt = "2027-01-01T00:00:00.000Z";
  const refused = async (): Promise<never> => { throw new DefinitionApiError(403, PublicApiErrorCode.Forbidden, "Only members can. This request changed nothing."); };
  const lost = entry("evening", DefinitionScheduleStatus.Scheduled, { dueAt });
  let asked = 0;
  let stored: DefinitionSchedule[] = [];
  const api = { create: away as () => Promise<unknown> };
  const page = await opened({ list: async () => ({ definition, schedules: stored }), create: () => api.create(), cancel: refused }, () => { asked += 1; });
  await page.result.create();
  await page.settle();
  assert.deepEqual([page.result.error, asked], ["network unavailable", 0]);
  // The answer was lost and not the request.
  stored = [lost];
  api.create = refused;
  await page.result.create();
  await page.settle();
  assert.deepEqual([page.result.schedules, page.result.error, page.result.isPlanned, asked], [[lost], "Only members can. This request changed nothing.", false, 1]);
  await page.result.cancel(lost);
  await page.settle();
  assert.deepEqual([page.result.schedules, page.result.error, asked], [[lost], "Only members can. This request changed nothing.", 2]);
  page.leave();
});

test("a refused plan stays told once the page knows that its person left the group, and the chosen date once they are back", async () => {
  const [first, chosen] = ["2027-01-01T00:00:00.000Z", "2027-03-05T00:00:00.000Z"];
  const [isOperator, asked] = [{ now: true }, [] as (string | undefined)[]];
  const api = {
    list: async () => ({ definition, schedules: [] }),
    occurrences: async (_definition: unknown, { from }: { from?: string }) => { asked.push(from); return { occurrences: [{ dueAt: from === undefined ? first : chosen }] }; },
    create: async () => { throw new DefinitionApiError(403, PublicApiErrorCode.Forbidden, "Only members can. This request changed nothing."); },
  } as unknown as DefinitionScheduleApiClient;
  // The page asks who the person is as soon as it is refused, and its parts hear the answer after that.
  const page = pageOf(() => useDefinitionSchedules(api, definition, isOperator.now, () => { isOperator.now = false; }));
  await page.settle();
  await page.result.loadOccurrences("2027-03-01T00:00:00.000Z");
  await page.settle();
  await page.result.create();
  page.draw();
  await page.settle();
  const held = () => [page.result.error, page.result.page?.selected, page.result.pageFrom, page.result.busy];
  assert.deepEqual(held(), ["Only members can. This request changed nothing.", chosen, "2027-03-01T00:00:00.000Z", null]);
  isOperator.now = true;
  page.draw();
  await page.settle();
  assert.deepEqual(held().slice(1), [chosen, "2027-03-01T00:00:00.000Z", null]);
  assert.deepEqual(asked, [undefined, "2027-03-01T00:00:00.000Z"]);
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

test("a press after a planned start was made sends nothing until another date is chosen or the plan is cancelled", async () => {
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
  assert.deepEqual([page.result.isPlanned, page.result.holder, page.result.schedules.find(({ scheduleId }) => scheduleId === made.scheduleId)?.status], [false, null, DefinitionScheduleStatus.Cancelled]);
  await page.result.create();
  await page.settle();
  assert.deepEqual([planned, page.result.error], [[one, two, two], null], "a cancelled date is free again");
  assert.notEqual(page.result.holder?.scheduleId, made.scheduleId);
  page.leave();
});

test("a date that another person's planned start holds by now is refused, and that entry shown", async () => {
  const dueAt = "2027-01-01T00:00:00.000Z";
  const theirs = entry("evening", DefinitionScheduleStatus.Scheduled, { definition, dueAt });
  const lists: DefinitionSchedule[][] = [[], [theirs]];
  const page = await opened({
    list: async () => ({ definition, schedules: lists.shift() }),
    create: async () => { throw new DefinitionApiError(409, PublicApiErrorCode.Conflict, "This date is taken."); },
  });
  assert.equal(page.result.holder, null);
  await page.result.create();
  await page.settle();
  assert.deepEqual([page.result.schedules, page.result.holder, page.result.error], [[theirs], theirs, "This date is taken."]);
  page.leave();
});

test("an ID that a planned start has already is held back, and one answered with its cancelled start is told as not planned", async () => {
  const dueAt = "2027-01-01T00:00:00.000Z";
  const sent: string[] = [];
  const page = await opened({
    list: async () => ({ definition, schedules: [entry("later", DefinitionScheduleStatus.Scheduled, { definition, dueAt: "2027-01-02T00:00:00.000Z" })] }),
    // Cancelled by somebody else since the list was read.
    create: async (_definition: unknown, scheduleId: string) => { sent.push(scheduleId); return entry(scheduleId, scheduleId === "evening" ? DefinitionScheduleStatus.Cancelled : DefinitionScheduleStatus.Scheduled, { definition, dueAt }); },
  });
  const press = async (scheduleId: string): Promise<void> => {
    page.result.setScheduleId(scheduleId);
    await page.settle();
    await page.result.create();
    await page.settle();
  };
  await press("later");
  assert.deepEqual([sent, page.result.idHolder?.scheduleId], [[], "later"]);
  await press("evening");
  await page.result.create();
  await page.settle();
  assert.deepEqual([sent, page.result.isPlanned, page.result.holder, page.result.idHolder?.status], [["evening"], false, null, DefinitionScheduleStatus.Cancelled]);
  await press("evening-2");
  assert.deepEqual([sent, page.result.isPlanned, page.result.holder?.scheduleId, page.result.idHolder], [["evening", "evening-2"], true, "evening-2", null]);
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

type Click = Readonly<{ detail: number; timeStamp: number; nativeEvent: object }>;
type Entry = Readonly<{ children?: ReactNode; schedule?: DefinitionSchedule; onCancel?: () => void; onPress?: () => void }>;
const elementsOf = (node: ReactNode): readonly Entry[] => Array.isArray(node) ? node.flatMap(elementsOf)
  : isValidElement<Entry>(node) ? [node.props, ...elementsOf(node.props.children)] : [];

const entriesOf = (node: ReactNode): readonly ReactElement<Entry>[] => Array.isArray(node) ? node.flatMap(entriesOf)
  : isValidElement<Entry>(node) ? node.props.schedule !== undefined ? [node] : entriesOf(node.props.children) : [];

/** A click on what cancels or removes the first entry that is shown, on the button that its item draws. */
async function clickFirstEntry(panel: ReactNode, click: Click): Promise<void> {
  const entry = entriesOf(panel)[0]!;
  const item = pageOf(() => (entry.type as (props: Entry) => ReactElement)(entry.props));
  await item.settle();
  clickButton(elementsOf(item.result).find(({ onPress }) => onPress !== undefined && onPress === entry.props.onCancel)!, click);
  item.leave();
}

const textOf = (node: ReactNode): string => Array.isArray(node) ? node.map(textOf).join("")
  : isValidElement<Entry>(node) ? textOf(node.props.children) : typeof node === "string" ? node : "";

test("a click on an entry that has just moved up asks about it, and the second click of a pair asks nothing", async () => {
  const DefinitionSchedulePanel = await loadPanel();
  const timed = { ...definition, startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "S", durationMs: 1 }] } };
  const [dueAt, timerStart] = ["2027-01-01T00:00:00.000Z", { startEventId: "S" }];
  const gone = entry("a", DefinitionScheduleStatus.OutcomeUnknown, { dueAt, timerStart });
  const planned = entry("b", DefinitionScheduleStatus.Scheduled, { dueAt, timerStart });
  const cancelled: string[] = [];
  const api = {
    list: async () => ({ definition, schedules: [gone, planned] }),
    occurrences: async () => ({ occurrences: [] }),
    cancel: async (_definition: unknown, scheduleId: string) => {
      cancelled.push(scheduleId);
      return scheduleId === "a" ? gone : entry(scheduleId, DefinitionScheduleStatus.Cancelled, { dueAt, timerStart });
    },
  };
  const page = pageOf(() => DefinitionSchedulePanel({ api, definition: timed, operator: { isOperator: true, askAgain: () => undefined } }));
  await page.settle();
  /** A mouse click at this moment on the first entry that is shown. */
  const click = async (detail = 1): Promise<void> => {
    await clickFirstEntry(page.result, { detail, timeStamp: performance.now(), nativeEvent: { pointerType: "mouse" } });
    await page.settle();
  };
  await click();
  await click(2);
  assert.deepEqual([cancelled, dialogOf(page.result).isOpen], [["a"], false]);
  await click();
  assert.deepEqual([cancelled, dialogOf(page.result).isOpen], [["a"], true]);
  page.leave();
});

/** The question before a cancellation: whether it stands, what it says and its two answers. */
function dialogOf(panel: ReactNode) {
  const question = elementsOf(panel).find((element) => "confirmLabel" in element) as unknown as
    Readonly<{ isOpen: boolean; children: ReactNode; onCancel: () => void }>;
  const { isOpen, children, onCancel } = question;
  return { isOpen, said: (children as readonly ReactNode[]).map(textOf).join(" "), onCancel, onConfirm: (click: Click) => { clickConfirm(question, click); } };
}

test("a cancellation asks first, names the version and the date, and says that the timer of the process may still start an instance then", async () => {
  const DefinitionSchedulePanel = await loadPanel();
  const [dueAt, timerStart] = ["2027-01-04T08:00:00.000Z", { startEventId: "S" }];
  const timed = { ...definition, startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "S", durationMs: 1 }] } };
  const cancelled: string[] = [];
  const api = {
    list: async () => ({ definition, schedules: [entry("monday", DefinitionScheduleStatus.Scheduled, { dueAt, timerStart })] }), occurrences: async () => ({ occurrences: [] }),
    cancel: async (_definition: unknown, scheduleId: string) => { cancelled.push(scheduleId); return entry(scheduleId, DefinitionScheduleStatus.Cancelled, { dueAt, timerStart }); },
  };
  const page = pageOf(() => DefinitionSchedulePanel({ api, definition: timed, operator: { isOperator: true, askAgain: () => undefined } }));
  await page.settle();
  const key = { detail: 0, timeStamp: 0, nativeEvent: {} };
  const ask = async (): Promise<void> => {
    await clickFirstEntry(page.result, key);
    await page.settle();
  };
  await ask();
  const { isOpen, said } = dialogOf(page.result);
  assert.equal(isOpen, true);
  assert.equal(said, "Planned start monday of Order, version 2, for 2027-01-04T08:00:00.000Z. Once its cancellation is confirmed, it starts no instance on this date, and the date can be planned again with another ID. " +
    "If the timer of the process itself is active, it still starts an instance on this date. Operations, Timers, shows whether it is.");
  dialogOf(page.result).onCancel();
  await page.settle();
  assert.deepEqual([dialogOf(page.result).isOpen, cancelled], [false, []]);
  await ask();
  dialogOf(page.result).onConfirm({ detail: 2, timeStamp: 0, nativeEvent: { pointerType: "mouse" } });
  await page.settle();
  assert.deepEqual([dialogOf(page.result).isOpen, cancelled], [true, []], "the second click of the pair that opened the question");
  dialogOf(page.result).onConfirm(key);
  await page.settle();
  assert.deepEqual([dialogOf(page.result).isOpen, cancelled], [false, ["monday"]]);
  page.leave();
});

test("the entries stand by date, the one that counts first and the cancelled plans of the same date beneath it", async () => {
  const DefinitionSchedulePanel = await loadPanel();
  const timed = { ...definition, startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "S", durationMs: 1 }] } };
  const of = (scheduleId: string, day: string, status: DefinitionSchedule["status"]) => entry(scheduleId, status, { dueAt: `2027-01-${day}T08:00:00.000Z`, timerStart: { startEventId: "S" } });
  const { Cancelled, Scheduled, Started } = DefinitionScheduleStatus;
  const schedules = [of("a", "11", Cancelled), of("b", "04", Cancelled), of("c", "18", Cancelled), of("d", "04", Cancelled), of("e", "04", Scheduled), of("f", "01", Started), of("g", "18", Cancelled)];
  const page = pageOf(() => DefinitionSchedulePanel({ api: { list: async () => ({ definition, schedules }), occurrences: async () => ({ occurrences: [] }) }, definition: timed, operator: { isOperator: true, askAgain: () => undefined } }));
  await page.settle();
  const shown = (elementsOf(page.result) as ReadonlyArray<Entry & Readonly<{ place?: string }>>).flatMap(({ schedule, place }) => schedule === undefined ? [] : [[schedule.scheduleId, place]]);
  page.leave();
  assert.deepEqual(shown, [["f", "counts"], ["e", "counts"], ["b", "earlier"], ["d", "earlier"], ["a", "freed"], ["c", "freed"], ["g", "freed"]]);
});

test("whoever is not in the operations group reads the planned starts with who can plan, and gets the form once they are in it", async () => {
  const DefinitionSchedulePanel = await loadPanel();
  const timed = { ...definition, startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "S", durationMs: 1 }] } };
  const held = entry("evening", DefinitionScheduleStatus.Scheduled, { dueAt: "2027-01-01T00:00:00.000Z", timerStart: { startEventId: "S" } });
  let pagesOfDates = 0;
  const api = { list: async () => ({ definition, schedules: [held] }), occurrences: async () => { pagesOfDates += 1; return { occurrences: [] }; } };
  let isOperator: boolean | null = null;
  const page = pageOf(() => DefinitionSchedulePanel({ api, definition: timed, operator: { isOperator, askAgain: () => undefined } }));
  type Shown = Entry & Readonly<{ what?: string; operator?: object; mayChange?: boolean; type?: string }>;
  const shown = () => {
    const elements = elementsOf(page.result) as readonly Shown[];
    const guarded = elements.find(({ what }) => what !== undefined)!;
    return [guarded.operator, (elementsOf(guarded.children) as readonly Shown[]).some(({ type }) => type === "submit"), elements.find(({ schedule }) => schedule !== undefined)?.mayChange, pagesOfDates];
  };
  await page.settle();
  const seen = [];
  for (const next of [false, true, false]) {
    isOperator = next;
    page.draw();
    await page.settle();
    const [operator, ...rest] = shown();
    assert.equal((operator as { isOperator: boolean }).isOperator, next);
    seen.push(rest);
  }
  page.leave();
  assert.deepEqual(seen, [[true, false, 0], [true, true, 1], [true, false, 1]], "what stands in the guarded part is drawn by it alone");
});

test("the page names the planned start that holds the chosen date, before anybody tries, and its button takes no press", async () => {
  const DefinitionSchedulePanel = await loadPanel();
  const timed = { ...definition, startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "S", durationMs: 1 }] } };
  const dueAt = "2027-01-01T00:00:00.000Z";
  const shownWith = async (status: DefinitionSchedule["status"], more: object = {}) => {
    const held = entry("evening", status, { definition, dueAt, timerStart: { startEventId: "S" }, ...more });
    const api = { list: async () => ({ definition, schedules: [held] }), occurrences: async () => ({ occurrences: [{ dueAt }] }) };
    const page = pageOf(() => DefinitionSchedulePanel({ api, definition: timed, operator: { isOperator: true, askAgain: () => undefined } }));
    await page.settle();
    const elements = elementsOf(page.result) as readonly Readonly<Record<string, unknown>>[];
    const button = elements.find(({ type }) => type === "submit")!;
    const said = textOf(elements.find(({ role }) => role === "status")!.children as ReactNode);
    page.leave();
    return [button["aria-disabled"], said];
  };
  assert.deepEqual(await shownWith(DefinitionScheduleStatus.Cancelled), [undefined, "The planned start evening for this date was cancelled. You can plan the date again."]);
  const taken = "This version already has the planned start evening for this date, and a date takes only one. The list below tells how it stands. If somebody may have cancelled it since, choose “Refresh schedules”. To plan a further one, choose another date.";
  assert.deepEqual(await shownWith(DefinitionScheduleStatus.Scheduled), [true, taken]);
  assert.deepEqual(await shownWith(DefinitionScheduleStatus.Unconfirmed, { cancelling: true }), [true,
    "The planned start evening still has this date, since its cancellation is not confirmed yet. Refresh it in the list below. Once it is told as cancelled, the date can be planned again."], "it may still start its instance");
});

test("a date that the page shows as planned or cancelled under the ID of the form sends nothing, also where the Enter key sends the form", async () => {
  const dueAt = "2027-01-01T00:00:00.000Z";
  const { Scheduled, Cancelled } = DefinitionScheduleStatus;
  for (const [what, status, usesItsId, sends] of [
    ["a planned date", Scheduled, false, 0], ["the ID of a cancelled one", Cancelled, true, 0], ["a date that is free again", Cancelled, false, 1],
  ] as const) {
    const sent: string[] = [];
    const page = await opened({
      list: async () => ({ definition, schedules: [entry("evening", status, { dueAt })] }),
      create: async (_definition: unknown, scheduleId: string) => { sent.push(scheduleId); return entry(scheduleId, Scheduled, { dueAt }); },
    });
    if (usesItsId) page.result.setScheduleId("evening");
    await page.settle();
    await page.result.create();
    await page.settle();
    page.leave();
    assert.equal(sent.length, sends, what);
  }
});

test("a date that was planned here can be planned again as soon as the list shows that somebody cancelled it, and a double click still plans it once", async () => {
  const dueAt = "2027-01-01T00:00:00.000Z";
  const { Scheduled, Cancelled } = DefinitionScheduleStatus;
  let stored: readonly DefinitionSchedule[] = [];
  const page = await opened({
    list: async () => ({ definition, schedules: stored }),
    create: async (_definition: unknown, scheduleId: string) => {
      const made = entry(scheduleId, Scheduled, { dueAt });
      stored = [...stored, made];
      return made;
    },
  });
  const press = async (): Promise<void> => {
    const { create } = page.result;
    await create();
    // The second click of the pair reaches the button before it is drawn anew.
    await create();
    await page.settle();
  };
  await press();
  assert.deepEqual([stored.length, page.result.isPlanned], [1, true]);
  await page.result.refreshList();
  await page.settle();
  assert.equal(page.result.isPlanned, true, "it is still planned");
  stored = stored.map(({ scheduleId }) => entry(scheduleId, Cancelled, { dueAt }));
  await page.result.refreshList();
  await page.settle();
  assert.deepEqual([page.result.isPlanned, page.result.freed?.status], [false, Cancelled]);
  await press();
  assert.deepEqual([stored.length, page.result.isPlanned], [2, true]);
  page.leave();
});
