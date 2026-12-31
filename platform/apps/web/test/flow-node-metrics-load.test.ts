/** What the metrics of a version still show when they cannot be read again, and that they never show those of another version. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FlowNodeMetricsResultKind } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, FlowNodeMetricsResult } from "@bpmn-lean/platform-contracts";
import { QueryClientProvider } from "@tanstack/react-query";
import { createElement } from "react";
import type { TestContext } from "node:test";

import { useFlowNodeMetrics } from "../src/flow-node-metrics-load.ts";
import { createQueryClient } from "../src/query-client.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";

const first = definition("Order", 1, "a");
const second = definition("Order", 2, "b");
const unavailable: FlowNodeMetricsResult = { kind: FlowNodeMetricsResultKind.Unavailable, reason: "flowNodeMetricsUnavailable" };
const readAtMs = Date.UTC(2026, 11, 31, 9);
const nothing = { shown: null, failure: undefined, isRefreshing: false, notReadSinceMs: null };

function opened(t: TestContext) {
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: readAtMs });
  visibleBrowser(t);
  const asked: (PromiseWithResolvers<FlowNodeMetricsResult> & Readonly<{ of: DeployedDefinitionVersion }>)[] = [];
  const api = { get: (of: DeployedDefinitionVersion) => { const request = { ...Promise.withResolvers<FlowNodeMetricsResult>(), of }; asked.push(request); return request.promise; } };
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
  await settle(5_000);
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
