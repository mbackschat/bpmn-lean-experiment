/** The stopped instances as the Incidents page holds them: page after page, each read again with the first one. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PublicStoppedInstances } from "@bpmn-lean/platform-contracts";

import { IncidentOperationsApiError } from "../src/incident-operations-api.ts";
import { useStoppedInstances } from "../src/use-stopped-instances.ts";
import { pageOf } from "./hook-page.ts";

/** The hook over a server that names two on a page, and what it was asked for. */
function mounted(...stored: readonly string[]) {
  const server = { ids: stored, isAway: false, refusal: null as Error | null, asked: [] as (string | null)[] };
  const api = { listStoppedInstances: async (cursor?: string): Promise<PublicStoppedInstances> => {
    server.asked.push(cursor ?? null);
    const { ids, isAway } = server;
    if (server.refusal !== null) throw server.refusal;
    if (isAway) throw new TypeError("network unavailable");
    const from = cursor === undefined ? 0 : ids.indexOf(cursor) + 1;
    const named = ids.slice(from, from + 2);
    return { count: ids.length, nextCursor: from + 2 < ids.length ? named.at(-1)! : null, everyInstance: true,
      named: named.map((processInstanceId) => ({ instance: { processInstanceId } })) } as unknown as PublicStoppedInstances;
  } };
  const page = pageOf(() => useStoppedInstances(api));
  const act = async (name: "load" | "loadAgain" | "loadOlder") => { void page.result[name](); await page.settle(); };
  const shown = () => {
    const { view } = page.result;
    return view === null || view === "unknown" ? view : [view.count, view.named.map(({ instance }) => instance.processInstanceId).join(""), view.nextCursor];
  };
  return { act, server, shown, page };
}

test("older ones are added behind the ones shown, and a failure to read them leaves those and can be repeated", async () => {
  const { act, server, shown, page } = mounted("e", "d", "c", "b", "a");
  await act("load");
  assert.deepEqual(shown(), [5, "ed", "d"]);
  server.isAway = true;
  await act("loadOlder");
  assert.deepEqual([shown(), page.result.older], [[5, "ed", "d"], "failed"]);
  server.isAway = false;
  await act("loadOlder");
  assert.deepEqual([shown(), page.result.older], [[5, "edcb", "b"], "idle"]);
  await act("loadOlder");
  assert.deepEqual(shown(), [5, "edcba", null]);
  page.leave();
});

test("a later reading brings every page that is shown, with new ones first and without those that were released", async () => {
  const { act, server, shown, page } = mounted("e", "d", "c", "b", "a");
  await act("load");
  await act("loadOlder");
  server.ids = ["g", "f", "e", "d", "c", "b", "a"];
  await act("loadAgain");
  assert.deepEqual(shown(), [7, "gfed", "d"]);
  server.ids = ["g", "e", "b", "a"];
  await act("loadAgain");
  assert.deepEqual(shown(), [4, "geba", null]);
  server.ids = ["g"];
  server.asked = [];
  await act("loadAgain");
  assert.deepEqual([shown(), server.asked], [[1, "g", null], [null]], "nothing is asked for beyond the last page");
  page.leave();
});

test("however often a later reading fails, what the person loaded stays and is told as aged until one goes through", async () => {
  const { act, server, shown, page } = mounted("e", "d", "c", "b", "a");
  await act("load");
  await act("loadOlder");
  server.isAway = true;
  const told: unknown[] = [];
  for (let failure = 0; failure < 3; failure += 1) {
    await act("loadAgain");
    told.push([shown(), page.result.isAged]);
  }
  assert.deepEqual(told, [[[5, "edcb", "b"], false], [[5, "edcb", "b"], true], [[5, "edcb", "b"], true]]);
  server.isAway = false;
  await act("loadAgain");
  assert.deepEqual([shown(), page.result.isAged], [[5, "edcb", "b"], false]);
  page.leave();
});

test("a failure after hours is told at once, and a refusal leaves nothing", async (t) => {
  t.mock.timers.enable({ apis: ["Date"], now: Date.UTC(2026, 11, 28, 12) });
  const { act, server, shown, page } = mounted("e", "d", "c", "b", "a");
  await act("load");
  await act("loadOlder");
  t.mock.timers.setTime(Date.UTC(2026, 11, 28, 15));
  server.isAway = true;
  await act("loadAgain");
  assert.deepEqual([shown(), page.result.isAged], [[5, "edcb", "b"], true]);
  server.refusal = new IncidentOperationsApiError(403, "forbidden", "The stopped instances are forbidden.");
  await act("loadAgain");
  assert.deepEqual([shown(), page.result.isAged], ["unknown", false]);
  page.leave();
});

test("a reading that began before the person asked for older ones does not take them away again", async () => {
  const held = Promise.withResolvers<void>();
  let calls = 0;
  const answer = (id: string, nextCursor: string | null) => ({ count: 2, nextCursor, everyInstance: true, named: [{ instance: { processInstanceId: id } }] }) as unknown as PublicStoppedInstances;
  const page = pageOf(() => useStoppedInstances({ listStoppedInstances: async (cursor) => {
    calls += 1;
    if (calls === 2) await held.promise;
    return cursor === undefined ? answer("b", "b") : answer("a", null);
  } }));
  await page.result.load();
  void page.result.loadAgain();
  void page.result.loadOlder();
  await page.settle();
  held.resolve();
  await page.settle();
  const { view } = page.result;
  assert.ok(view !== null && view !== "unknown");
  assert.deepEqual(view.named.map(({ instance }) => instance.processInstanceId), ["b", "a"]);
  page.leave();
});

test("the ones that cannot be named are counted over all pages that are shown", async () => {
  const page = pageOf(() => useStoppedInstances({ listStoppedInstances: async (cursor?: string) =>
    ({ count: 6, named: [], unnamed: cursor === undefined ? 1 : 2, nextCursor: cursor === undefined ? "older" : null, everyInstance: true }) as PublicStoppedInstances }));
  for (const [name, unnamed] of [["load", 1], ["loadOlder", 3], ["loadAgain", 3]] as const) {
    void page.result[name]();
    await page.settle();
    const { view } = page.result;
    assert.ok(view !== null && view !== "unknown");
    assert.equal(view.unnamed, unnamed, name);
  }
  page.leave();
});
