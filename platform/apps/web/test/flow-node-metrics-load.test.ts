/** What the metrics of a version still show when they cannot be read again, and that they never show those of another version. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FlowNodeMetricsResultKind, FlowNodeMetricsUnavailableMessage } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, FlowNodeMetricsResult } from "@bpmn-lean/platform-contracts";
import { QueryClientProvider } from "@tanstack/react-query";
import { createElement } from "react";
import type { TestContext } from "node:test";

import type { Aging } from "../src/answer-age.ts";
import { FlowNodeMetricsApiClient, FlowNodeMetricsApiError } from "../src/flow-node-metrics-api.ts";
import { useFlowNodeMetrics, whyNoMetrics } from "../src/flow-node-metrics-load.ts";
import { createQueryClient } from "../src/query-client.ts";
import { isRefusedReading } from "../src/refused-reading.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";

const first = definition("Order", 1, "a");
const second = definition("Order", 2, "b");
const unavailable: FlowNodeMetricsResult = { kind: FlowNodeMetricsResultKind.Unavailable, reason: "flowNodeMetricsUnavailable" };
const readAtMs = Date.UTC(2026, 11, 31, 9);
const nothing = { shown: null, failure: undefined, isRefused: false, isRefreshing: false, oldSinceMs: null, notReadSinceMs: null };

function opened(t: TestContext) {
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: readAtMs });
  visibleBrowser(t);
  const asked: (PromiseWithResolvers<Aging<FlowNodeMetricsResult>> & Readonly<{ of: DeployedDefinitionVersion }>)[] = [];
  const api = { get: (of: DeployedDefinitionVersion) => { const request = { ...Promise.withResolvers<Aging<FlowNodeMetricsResult>>(), of }; asked.push(request); return request.promise; } };
  const client = createQueryClient();
  let [version, isActive] = [first, true];
  const draw = () => pageOf(() => useFlowNodeMetrics(api, version, isActive), (inner) => createElement(QueryClientProvider, { client, children: inner }));
  let page = draw();
  const settle = async (ms = 0): Promise<void> => {
    t.mock.timers.tick(ms);
    for (let turn = 0; turn < 3; turn += 1) { await page.settle(); t.mock.timers.tick(0); }
  };
  return {
    asked, settle,
    shown: () => { const { readNow: _readNow, failure, ...rest } = page.result; return { ...rest, failure: failure?.message }; },
    choose: (next: DeployedDefinitionVersion) => { version = next; page.draw(); },
    look: (next: boolean) => { isActive = next; page.draw(); },
    /** Takes the panel away and draws it anew, as another tab of Operations does. */
    reopen: () => { page.leave(); page = draw(); },
    readNow: () => { page.result.readNow(); },
    leave: () => { page.leave(); },
  };
}

test("a panel without metrics tells the server's reason, and nothing where there is only that there are none", () => {
  const refused = (code: "flowNodeMetricsUnavailable" | "notFound", message: string) => new FlowNodeMetricsApiError(code === "notFound" ? 404 : 503, code, message);
  assert.equal(whyNoMetrics({ failure: refused("flowNodeMetricsUnavailable", "It is too old."), isRefused: false }), "It is too old.");
  assert.equal(whyNoMetrics({ failure: refused("flowNodeMetricsUnavailable", FlowNodeMetricsUnavailableMessage), isRefused: false }), null);
  assert.equal(whyNoMetrics({ failure: refused("notFound", "The definition version was not found."), isRefused: true }), "The definition version was not found.");
  assert.equal(whyNoMetrics({ failure: new TypeError("Failed to fetch"), isRefused: false }), null);
  assert.equal(whyNoMetrics({ failure: null, isRefused: false }), null);
});

test("the metrics of one version never stand under another one, neither while it is read nor when that fails", async (t) => {
  const { asked, settle, shown, choose, leave } = opened(t);
  await settle();
  asked[0]!.resolve(available(first));
  await settle();
  assert.deepEqual(shown(), { ...nothing, shown: available(first).snapshot });
  choose(second);
  assert.deepEqual(shown(), nothing);
  await settle();
  assert.deepEqual([shown(), asked[1]!.of], [nothing, second]);
  asked[1]!.reject(new Error("away"));
  await settle(60_000);
  assert.deepEqual(shown(), { ...nothing, failure: "away" });
  choose(first);
  assert.equal(shown().shown?.definition.version, 1);
  await settle();
  choose(second);
  await settle();
  asked[2]!.resolve(available(first));
  await settle();
  assert.equal(shown().shown, null, "a late answer of the version before");
  asked[3]!.resolve(available(second));
  await settle();
  assert.deepEqual(shown(), { ...nothing, shown: available(second).snapshot });
  leave();
});

test("what was read stays on the return to the tab until the new answer, and where none comes says since when", async (t) => {
  const { asked, settle, shown, look, reopen, leave } = opened(t);
  await settle();
  asked[0]!.resolve(available(first));
  await settle();
  const read = { ...nothing, shown: available(first).snapshot };
  await settle(60_000);
  reopen();
  assert.deepEqual(shown(), { ...read, isRefreshing: true });
  await settle();
  asked[1]!.resolve(unavailable);
  await settle();
  assert.deepEqual(shown(), read, "one failure passes unnoticed");
  await settle(5_000);
  asked[2]!.reject(new Error("away"));
  await settle();
  assert.deepEqual(shown(), { ...read, notReadSinceMs: readAtMs });
  await settle(10_000);
  asked[3]!.resolve(available(first, 2));
  await settle();
  assert.deepEqual(shown(), { ...nothing, shown: available(first, 2).snapshot });
  look(false);
  await settle(60_000);
  assert.equal(asked.length, 4, "nobody reads for a reader who is away");
  leave();
});

test("metrics that never came tell so, and are read once more for whoever asks", async (t) => {
  const { asked, settle, shown, readNow, leave } = opened(t);
  await settle();
  asked[0]!.resolve(unavailable);
  await settle();
  assert.match(shown().failure ?? "", /no metrics/u);
  readNow();
  await settle();
  assert.deepEqual(shown(), nothing);
  asked[1]!.resolve(available(first));
  await settle();
  assert.deepEqual(shown(), { ...nothing, shown: available(first).snapshot });
  leave();
});

test("whoever asks for old metrics again sees that they are read, and not at each reading that the page makes by itself", async (t) => {
  const { asked, settle, shown, readNow, leave } = opened(t);
  await settle();
  asked[0]!.resolve({ ...available(first), age: { oldestEpochMs: 1, ageMs: 360_000, freshForMs: -330_000, cameAt: { steadyMs: 0, dateMs: 0 } } });
  await settle();
  await settle(30_000);
  assert.deepEqual([asked.length, shown().isRefreshing], [2, false]);
  readNow();
  await settle();
  readNow();
  await settle();
  assert.deepEqual([asked.length, shown().isRefreshing], [4, true]);
  asked[3]!.reject(new Error("away"));
  await settle();
  assert.equal(shown().isRefreshing, false);
  leave();
});

test("what is minutes old is told so from the first moment of its reading, and as not read again from the first failure", async (t) => {
  const { asked, settle, shown, look, leave } = opened(t);
  await settle();
  asked[0]!.resolve(available(first));
  await settle();
  const read = { ...nothing, shown: available(first).snapshot };
  look(false);
  await settle(4 * 60_000);
  look(true);
  await settle();
  assert.deepEqual(shown(), { ...read, oldSinceMs: readAtMs });
  asked[1]!.reject(new Error("away"));
  await settle();
  assert.deepEqual(shown(), { ...read, notReadSinceMs: readAtMs });
  await settle(5_000);
  assert.equal(asked.length, 3);
  assert.deepEqual(shown(), { ...read, notReadSinceMs: readAtMs }, "the line stays while it is read once more");
  asked[2]!.resolve(available(first, 2));
  await settle();
  assert.deepEqual(shown(), { ...nothing, shown: available(first, 2).snapshot });
  leave();
});

test("metrics that came old are read again every 30 seconds until they are fresh, and stay with the time of their answer while none comes", async (t) => {
  const { asked, settle, shown, leave } = opened(t);
  const old = { oldestEpochMs: 1, ageMs: 360_000, freshForMs: -330_000, cameAt: { steadyMs: 0, dateMs: 0 } };
  const fresh = { ...old, ageMs: 0, freshForMs: 30_000 };
  await settle();
  asked[0]!.resolve({ ...available(first), age: old });
  await settle();
  const read = { ...nothing, shown: { ...available(first).snapshot, age: old } };
  for (let minute = 1; minute <= 2; minute += 1) {
    await settle(30_000);
    assert.equal(asked.length, minute + 1, "time passes, and nobody presses a button");
    assert.deepEqual(shown(), read, "no note comes and goes with each reading");
    asked[minute]!.resolve({ ...available(first), age: old });
    await settle();
    assert.deepEqual(shown(), read);
  }
  await settle(30_000);
  asked[3]!.reject(new TypeError("fetch failed"));
  await settle();
  assert.deepEqual(shown(), read, "a server that is started anew");
  await settle(5_000);
  asked[4]!.reject(new TypeError("fetch failed"));
  await settle();
  assert.deepEqual(shown(), { ...read, notReadSinceMs: readAtMs + 60_000 });
  await settle(10_000);
  asked[5]!.resolve({ ...available(first, 2), age: fresh });
  await settle();
  assert.deepEqual(shown(), { ...nothing, shown: { ...available(first, 2).snapshot, age: fresh } });
  await settle(3_600_000);
  assert.equal(asked.length, 6, "fresh ones are read again by the person");
  leave();
});

test("a refusal takes the metrics away with its reason and is asked about again only at the next return", async (t) => {
  for (const [status, code] of [[403, "forbidden"], [404, "notFound"]] as const) {
    await t.test(code, async (inner) => {
      const { asked, settle, shown, look, leave } = opened(inner);
      await settle();
      asked[0]!.resolve(available(first));
      await settle();
      look(false);
      look(true);
      await settle();
      asked[1]!.reject(new FlowNodeMetricsApiError(status, code, "The reason."));
      await settle();
      const refused = { ...nothing, failure: "The reason.", isRefused: true };
      assert.deepEqual(shown(), refused);
      await settle(60_000);
      assert.deepEqual([asked.length, shown()], [2, refused], "the page does not ask again by itself");
      look(false);
      look(true);
      await settle();
      asked[2]!.reject(new Error("away"));
      await settle();
      await settle(5_000);
      assert.deepEqual([asked.length, shown()], [4, refused], "a server that does not answer says nothing about the refusal");
      asked[3]!.resolve(available(first));
      await settle();
      assert.deepEqual(shown(), { ...nothing, shown: available(first).snapshot });
      leave();
    });
  }
});

test("a 404 is a refusal only with the platform's own code", async () => {
  const answered = async (body: string, type: string): Promise<unknown> => await new FlowNodeMetricsApiClient("https://platform.test", async () =>
    new Response(body, { status: 404, headers: { "content-type": type } })).get(first).catch((cause: unknown) => cause);
  assert.equal(isRefusedReading(await answered(JSON.stringify({ error: { code: "notFound", message: "Not found." } }), "application/json")), true);
  assert.equal(isRefusedReading(await answered("<html>404</html>", "text/html")), false);
  assert.equal(isRefusedReading(await answered(JSON.stringify({ message: "no Route matched" }), "application/json")), false);
});

function definition(
  processId: string,
  version: number,
  digestCharacter: string,
): DeployedDefinitionVersion {
  return {
    processId,
    version,
    source: {
      kind: "bpmnSource",
      id: `${processId}.bpmn`,
      sha256: digestCharacter.repeat(64),
      byteLength: 100,
      declaredEncoding: "UTF-8",
      decodedAs: "UTF-8",
    },
    semanticProfile: "metrics-profile",
    sourceOverlay: null,
    startCapabilities: { messageStarts: [], timerStarts: [] },
  };
}

function available(definition: DeployedDefinitionVersion, processInstances = 1) {
  return {
    kind: FlowNodeMetricsResultKind.Available,
    snapshot: {
      definition,
      population: { processInstances, label: "allRetainedEvidence", stopped: { stoppedByEngine: 0, endedOutsideEngine: 0, stoppedUnknown: 0 }, withoutSteps: 0, notYetCounted: 0, withGap: 0, released: 0 },
      flowNodes: [],
    },
  } as const;
}
