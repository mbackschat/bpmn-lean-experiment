/** The stopped instances as the Incidents page holds them: page after page, and read again beside the incidents. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PublicIncidentSnapshot, PublicStoppedInstances } from "@bpmn-lean/platform-contracts";

import { LatestRequest } from "../src/latest-request.ts";
import { listReadAgainAfterMs, useIncidentsReadAgain } from "../src/use-incidents-read-again.ts";
import { useStoppedInstances } from "../src/use-stopped-instances.ts";
import { pageOf } from "./hook-page.ts";

const answer = (count: number, nextCursor: string | null, ...ids: readonly string[]) =>
  ({ count, nextCursor, everyInstance: true, named: ids.map((processInstanceId) => ({ instance: { processInstanceId } })) }) as unknown as PublicStoppedInstances;
const failure = new TypeError("network unavailable");

/** The hook over an interface that gives `answers` in turn, and what it was asked for. */
function mounted(...answers: (PublicStoppedInstances | TypeError)[]) {
  const asked: (string | null)[] = [];
  const api = { listStoppedInstances: async (cursor: string | null = null) => {
    asked.push(cursor);
    const next = answers.shift()!;
    if (next instanceof TypeError) throw next;
    return next;
  } };
  const page = pageOf(() => useStoppedInstances(api));
  const act = async (name: "load" | "readAgain" | "loadOlder") => { void page.result[name](); await page.settle(); };
  const shown = () => {
    const { view } = page.result;
    return view === null || view === "unknown" ? view : [view.count, view.named.map(({ instance }) => instance.processInstanceId), view.nextCursor];
  };
  return { act, asked, shown, page };
}

test("older ones are added behind the ones shown, each once, and a failure to read them can be repeated", async () => {
  const { act, asked, shown, page } = mounted(answer(4, "c1", "d", "c"), failure, answer(4, null, "c", "b", "a"));
  await act("load");
  await act("loadOlder");
  assert.deepEqual([shown(), page.result.older], [[4, ["d", "c"], "c1"], "failed"]);
  await act("loadOlder");
  assert.deepEqual([shown(), page.result.older, asked], [[4, ["d", "c", "b", "a"], null], "idle", [null, "c1", "c1"]]);
  await act("loadOlder");
  assert.equal(asked.length, 3, "there are no older ones");
  page.leave();
});

test("a later reading puts new ones first and keeps the older ones that were asked for", async () => {
  const { act, shown, page } = mounted(answer(5, "c1", "d", "c"), answer(5, "c2", "b"), answer(6, "c3", "e", "d"), answer(9, "c4", "z", "y"), answer(1, null, "z"));
  await act("load");
  await act("loadOlder");
  await act("readAgain");
  assert.deepEqual(shown(), [6, ["e", "d", "c", "b"], "c2"]);
  await act("readAgain");
  assert.deepEqual(shown(), [9, ["z", "y"], "c4"], "others may lie between those and the ones shown before");
  await act("readAgain");
  assert.deepEqual(shown(), [1, ["z"], null], "a first page that is the whole list leaves nothing behind it");
  page.leave();
});

test("only a reading somebody asked for says that it failed", async () => {
  const { act, shown, page } = mounted(failure, answer(1, null, "a"), failure, failure);
  await act("readAgain");
  assert.equal(shown(), "unknown", "nothing stood there");
  await act("load");
  await act("readAgain");
  assert.deepEqual(shown(), [1, ["a"], null]);
  await act("load");
  assert.equal(shown(), "unknown");
  page.leave();
});

test("each repeat of the incidents reads the stopped instances after them, so an entry that left with a stopped instance is not gone without a word", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  const read: string[] = [];
  const requests = { current: new LatestRequest() };
  const api = { listIncidents: async () => {
    read.push("incidents");
    if (read.length > 3) throw failure;
    return {} as PublicIncidentSnapshot;
  } };
  const reading = { requests, show: () => { read.push("shown"); }, keep: () => { read.push("kept"); }, readStopped: async () => { read.push("stopped"); } };
  let isDue = true;
  let shown = { unread: null, aged: null };
  const page = pageOf(() => { useIncidentsReadAgain(api, isDue, shown, reading); });
  t.mock.timers.tick(listReadAgainAfterMs);
  await page.settle();
  assert.deepEqual(read, ["incidents", "shown", "stopped"]);
  shown = { unread: {}, aged: null } as unknown as typeof shown;
  page.draw();
  page.draw();
  t.mock.timers.tick(listReadAgainAfterMs);
  await page.settle();
  assert.deepEqual(read.slice(3), ["incidents", "kept"]);
  isDue = false;
  page.draw();
  page.draw();
  t.mock.timers.tick(10 * listReadAgainAfterMs);
  assert.equal(read.length, 5);
  page.leave();
});
