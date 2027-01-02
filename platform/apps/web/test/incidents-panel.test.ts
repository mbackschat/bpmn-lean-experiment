/** When the open Incidents page reads its list again by itself, and what it tells where it cannot. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { PublicStoppedInstances } from "@bpmn-lean/platform-contracts";
import type { ReactElement } from "react";

import type { InstanceReleases } from "../src/unknown-instances.tsx";
import { IncidentOperationsApiError } from "../src/incident-operations-api.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";
import { loadIncidentsPage } from "./incidents-page.ts";

const { IncidentsPanel } = await loadIncidentsPage();
const opened = Date.UTC(2026, 11, 28, 12);
const incident = { hostingInstance: { processInstanceId: "order-1" }, incident: { id: { generation: 1, effectId: { elementId: "Charge", activation: 1 } } }, availableInteractions: [] };
const awaited = { causes: [{ cause: "notReadYet", processInstances: 1, sinceEpochMs: 1 }] };

test("an open page on which nothing waits looks again every thirty seconds, after the answer before", async (t) => {
  const page = await open(t);
  await page.pass(29_999);
  assert.equal(page.state.lists, 1);
  const answer = page.answerLater();
  await page.pass(1);
  assert.equal(page.state.lists, 2);
  await page.pass(120_000);
  assert.equal(page.state.lists, 2, "no second reading while one is under way");
  page.state.snapshot = { incidents: [incident] };
  answer();
  await page.pass(0);
  assert.deepEqual(page.props().incidents, [incident], "what came meanwhile is there without anybody's doing");
  await page.pass(30_000);
  assert.equal(page.state.lists, 3);
  page.leave();
});

test("it looks again after five seconds while an entry is awaited or a reading is old, and slowly again afterwards", async (t) => {
  for (const waiting of [{ unread: awaited }, { aged: { processInstances: 1, ofProcessInstances: 2, oldestEpochMs: 1, nothingReadSinceEpochMs: null } }]) {
    const page = await open(t, { incidents: [], ...waiting });
    await page.pass(5_000);
    await page.pass(5_000);
    assert.equal(page.state.lists, 3);
    page.state.snapshot = { incidents: [] };
    await page.pass(5_000);
    await page.pass(29_999);
    assert.equal(page.state.lists, 4);
    await page.pass(1);
    assert.equal(page.state.lists, 5);
    page.leave();
  }
});

test("it looks again before its oldest reading is too old, and tells since when the list may have changed where no answer comes", async (t) => {
  t.mock.method(performance, "now", () => Date.now());
  const snapshot = (oldestEpochMs: number) => ({ incidents: [], age: { oldestEpochMs, freshForMs: 10_000, cameAt: { steadyMs: Date.now(), dateMs: Date.now() } } });
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: opened });
  const page = await open(t, snapshot(1));
  await page.pass(7_999);
  assert.equal(page.state.lists, 1);
  page.state.isAway = true;
  await page.pass(1);
  assert.deepEqual([page.state.lists, page.props().oldSinceEpochMs], [2, null]);
  await page.pass(2_000);
  assert.equal(page.props().oldSinceEpochMs, 1);
  page.state.isAway = false;
  page.state.snapshot = { incidents: [], age: { oldestEpochMs: 2, freshForMs: 10_000, cameAt: { steadyMs: Date.now() + 6_000, dateMs: Date.now() + 6_000 } } };
  await page.pass(6_000);
  assert.deepEqual([page.state.lists, page.props().oldSinceEpochMs], [3, null]);
  page.leave();
});

test("nothing is read while the person is at another tab, and at once when the person comes back", async (t) => {
  const page = await open(t);
  page.browser.look(false);
  await page.pass(600_000);
  assert.deepEqual([page.state.lists, page.state.parts], [1, 1]);
  page.browser.look(true);
  await page.pass(0);
  assert.deepEqual([page.state.lists, page.state.parts], [2, 2]);
  await page.pass(30_000);
  assert.equal(page.state.lists, 3);
  page.leave();
  page.browser.look(false);
  page.browser.look(true);
  t.mock.timers.tick(600_000);
  assert.equal(page.state.lists, 3, "a page that was left reads nothing");
});

test("one failed reading passes unnoticed, two in a row are told with the time of the last good one, and what is shown stays", async (t) => {
  const page = await open(t, { incidents: [incident] });
  page.state.isAway = true;
  await page.pass(30_000);
  assert.deepEqual([page.props().notReadSinceMs, page.props().error], [null, null]);
  for (let again = 0; again < 3; again += 1) {
    await page.pass(30_000);
    assert.deepEqual([page.props().notReadSinceMs, page.props().error, page.props().incidents], [opened, null, [incident]]);
  }
  page.state.isAway = false;
  await page.pass(30_000);
  assert.equal(page.props().notReadSinceMs, null);
  page.state.isAway = true;
  await page.pass(30_000);
  assert.equal(page.props().notReadSinceMs, null, "failures with a good reading between them are not in a row");
  page.leave();
});

test("a first reading that fails is told by its reason, and the page finds the list by itself later", async (t) => {
  const page = await open(t, { incidents: [incident] }, true);
  assert.equal(page.props().error, "The current incident snapshot is unavailable.");
  await page.pass(30_000);
  await page.pass(30_000);
  assert.deepEqual([page.props().error, page.props().notReadSinceMs], ["The current incident snapshot is unavailable.", null], "one failure is told in one way");
  page.state.isAway = false;
  await page.pass(30_000);
  assert.deepEqual([page.props().error, page.props().incidents], [null, [incident]]);
  page.leave();
});

test("the other parts of the page are read every thirty seconds however often the list is, and one failure takes nothing from them", async (t) => {
  const page = await open(t, { incidents: [], unread: awaited });
  for (let look = 0; look < 6; look += 1) await page.pass(5_000);
  assert.deepEqual([page.state.lists, page.state.parts], [7, 2]);
  assert.equal(page.state.unknown, 1, "a person may be choosing among the instances to release");
  assert.equal(page.props().failing, page.state.part);
  page.state.isAway = true;
  await page.pass(30_000);
  assert.equal(page.props().failing, page.state.part);
  await page.pass(30_000);
  assert.equal(page.props().failing, "unknown");
  page.leave();
});

test("an incident that goes because its instance stopped is followed by the stopped instance, also where its stop is stored later", async (t) => {
  const page = await open(t, { incidents: [incident] });
  page.state.snapshot = { incidents: [] };
  await page.pass(30_000);
  assert.deepEqual([page.props().incidents, page.props().stopped], [[], page.state.stopped]);
  const stopped: PublicStoppedInstances = { count: 1, nextCursor: null, everyInstance: true, named: [{
    instance: { processInstanceId: "order-1", definition: { processId: "Order", version: 1 } } as unknown as PublicStoppedInstances["named"][number]["instance"],
    stopped: "stoppedByEngine", stopReason: "waitingInstancesFull", noticedAt: "2026-12-28T12:00:20.000Z",
  }] };
  page.state.stopped = stopped;
  await page.pass(30_000);
  assert.deepEqual(page.props().stopped, stopped, "nobody had to open the page again");
  page.leave();
});

test("the stopped instances are read with each reading of the list, and are not known after two failures in a row", async (t) => {
  const page = await open(t, { incidents: [], unread: awaited });
  await page.pass(5_000);
  await page.pass(5_000);
  assert.deepEqual([page.state.lists, page.state.stoppedReadings], [3, 3]);
  page.state.isAway = true;
  await page.pass(5_000);
  assert.deepEqual(page.props().stopped, page.state.stopped);
  await page.pass(5_000);
  assert.equal(page.props().stopped, "unknown", "a list that fails too takes this reading from nobody");
  page.leave();
});

test("a search is asked for at once and kept by every later reading, and what was shown before does not stand under it", async (t) => {
  const page = await open(t, { incidents: [incident], omittedIncidents: 1 });
  const seek = (find: string | undefined) => { (page.props().onFind as (find: string | undefined) => void)(find); };
  const answer = page.answerLater();
  seek("charge");
  await page.pass(0);
  assert.deepEqual([page.props().find, page.props().incidents, page.props().omitted, page.props().result], ["charge", [], {}, null]);
  answer();
  await page.pass(0);
  assert.deepEqual([page.props().incidents, (page.props().result as Readonly<{ sentence: string }>).sentence], [[incident], "Found: 2 incidents."]);
  await page.pass(30_000);
  assert.deepEqual(page.state.sought, [undefined, "charge", "charge"]);
  seek(undefined);
  await page.pass(0);
  assert.deepEqual([page.props().find, page.props().result, page.props().incidents], [undefined, null, [incident]]);
  assert.deepEqual(page.state.sought, [undefined, "charge", "charge", undefined]);
  page.leave();
});

test("a release that is refused looks for its hold in the whole list and not among the matches of a search", async (t) => {
  const page = await open(t, { incidents: [] });
  (page.props().onFind as (find: string) => void)("ship");
  await page.pass(0);
  const occurrence = { processInstanceId: "order-1", elementId: "Ship", activation: 1 };
  const heldStep = { id: { life: "life", number: 1, occurrence }, heldAt: "2026-12-28T00:00:00.000Z", reason: "answerRefused", received: "answer" };
  (page.props().releases as Readonly<{ release: (held: object) => void }>).release({ hostingInstance: { processInstanceId: "order-1" }, heldStep });
  await page.pass(0);
  await page.pass(0);
  assert.deepEqual(page.state.sought.slice(-2), ["ship", undefined]);
  page.leave();
});

test("a list that is hours old is told so while it is read, and as not read again from the first failure", async (t) => {
  const page = await open(t, { incidents: [incident] });
  page.browser.look(false);
  await page.pass(3 * 60 * 60_000);
  const answer = page.answerLater();
  page.state.isAway = true;
  page.browser.look(true);
  await page.pass(0);
  assert.deepEqual([page.props().oldSinceMs, page.props().notReadSinceMs, page.props().incidents], [opened, null, [incident]]);
  answer();
  await page.pass(0);
  assert.deepEqual([page.props().oldSinceMs, page.props().notReadSinceMs, page.props().incidents], [null, opened, [incident]]);
  assert.equal(page.props().failing, "unknown", "a part of the page that is as old says so with it");
  page.leave();
});

test("a refused list goes with its reason, and is asked for again only when the person comes back", async (t) => {
  const page = await open(t, { incidents: [incident], heldSteps: [{}], lostRecords: 1 });
  page.state.refusal = new IncidentOperationsApiError(403, "forbidden", "The incidents are forbidden.");
  await page.pass(30_000);
  const refused = ["The incidents are forbidden.", [], [], null, false, null];
  const shown = () => [page.props().error, page.props().incidents, page.props().held, page.props().lostRecords, page.props().shown, page.props().notReadSinceMs];
  assert.deepEqual(shown(), refused);
  await page.pass(600_000);
  assert.deepEqual([page.state.lists, shown()], [2, refused]);
  page.state.refusal = null;
  page.state.isAway = true;
  page.browser.look(false);
  page.browser.look(true);
  await page.pass(0);
  assert.deepEqual([page.state.lists, shown()], [3, refused]);
  page.state.isAway = false;
  await page.pass(30_000);
  assert.deepEqual([page.state.lists, page.props().error, page.props().incidents], [4, null, [incident]], "a return that got no answer is followed by others");
  page.leave();
});

test("an instance whose hour ends on the open page is left out of the next release, also after the reading that follows a release", async (t) => {
  const listed = (id: string, releasableFromMs: number) => ({ instance: { processInstanceId: id }, releasableFrom: new Date(releasableFromMs).toISOString() });
  const releases = (page: Awaited<ReturnType<typeof open>>) => page.props().instanceReleases as InstanceReleases;
  const page = await open(t, { incidents: [] }, false, { instances: [listed("late", opened), listed("early", opened + 1_000)] });
  const taken = () => ["late", "early"].map((id) => releases(page).choice.isTaken(id));
  assert.deepEqual([taken(), releases(page).choice.now], [[true, false], opened]);
  await page.pass(1_000);
  assert.deepEqual([taken(), releases(page).choice.now], [[true, false], opened + 1_000]);
  for (const isAway of [true, false]) {
    page.state.isAway = isAway;
    releases(page).release({ processInstanceIds: ["late"] });
    await page.pass(0);
    assert.equal(page.props().unknown === "unknown", isAway);
    assert.deepEqual(taken(), [true, false]);
  }
  assert.ok(page.state.unknown >= 3, "each release was followed by a reading");
  releases(page).choice.toggle("early");
  await page.pass(0);
  assert.deepEqual(taken(), [true, true]);
  page.leave();
});

/** The page just opened, whose list the server has as `snapshot`. */
async function open(t: TestContext, snapshot: object = { incidents: [] }, isAway = false, unknown: object = { instances: [] }) {
  t.mock.timers.reset();
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: opened });
  const browser = visibleBrowser(t);
  const stopped: PublicStoppedInstances = { count: 0, named: [], nextCursor: null, everyInstance: true };
  const state = { snapshot, isAway, refusal: null as Error | null, sought: [] as (string | undefined)[], lists: 0, parts: 0, unknown: 0, part: { instances: [] }, stopped, stoppedReadings: 0 };
  let pending: Promise<void> | null = null;
  const answered = async <Answer>(answer: () => Answer): Promise<Answer> => {
    await pending;
    if (state.isAway) throw new Error("The current incident snapshot is unavailable.");
    return answer();
  };
  const api = {
    listIncidents: async (find?: string) => { state.lists += 1; state.sought.push(find); if (state.refusal !== null) throw state.refusal; return await answered(() => structuredClone(state.snapshot)); },
    submitAction: async (actionId: string, interaction: object) => ({ state: "rejected", actionId, interaction, engineResult: { kind: "heldStepOver" } }),
    listFailingInstances: async () => { state.parts += 1; return await answered(() => state.part); },
    listStoppedInstances: async () => { state.stoppedReadings += 1; return await answered(() => state.stopped); },
    readHistoryLosses: async () => await answered(() => ({})),
    readHistoryDeletion: async () => await answered(() => ({ deletion: null })),
    readEnginePopulation: async () => await answered(() => ({})),
    readInstanceSearch: async () => await answered(() => ({})),
    readUnknownInstances: async () => { state.unknown += 1; return await answered(() => unknown); },
    releaseInstances: async () => await answered(() => ({ releaseId: "release", recordedAt: new Date(opened).toISOString(), released: 1 })),
  };
  const page = pageOf(() => (IncidentsPanel as unknown as (props: object) => ReactElement<Record<string, unknown>>)({ api, definitionApi: {}, isActive: true }));
  await page.settle();
  return {
    state, browser,
    props: () => page.result.props,
    pass: async (ms: number) => { t.mock.timers.tick(ms); await page.settle(); },
    /** Holds every answer from now on back until the returned function is called. */
    answerLater: () => {
      const { promise, resolve } = Promise.withResolvers<void>();
      pending = promise;
      return () => { pending = null; resolve(); };
    },
    leave: page.leave,
  };
}
