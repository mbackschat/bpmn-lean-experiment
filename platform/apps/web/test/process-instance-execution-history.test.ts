import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";

import type { CommittedTransitionBatch, ExecutionHistoryGap } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { transformWithEsbuild } from "vite";

const historySource = (await readFile(
  new URL("../src/process-instance-execution-history.tsx", import.meta.url),
  "utf8",
)).replace(
  'import styles from "./process-instance-execution-history.module.css";',
  "const styles = new Proxy({}, { get: (_target, key) => String(key) });",
);
const transformed = await transformWithEsbuild(
  historySource,
  "process-instance-execution-history.tsx",
  { format: "esm", jsx: "automatic", loader: "tsx" },
);
const historyModule = await import(
  `data:text/javascript;base64,${Buffer.from(transformed.code
    .replaceAll('"react/jsx-runtime"', JSON.stringify(import.meta.resolve("react/jsx-runtime")))
    .replaceAll('"@bpmn-lean/platform-contracts"', JSON.stringify(import.meta.resolve("@bpmn-lean/platform-contracts"))))
    .toString("base64")}`
) as Readonly<{
  missingRevisions: (gaps: readonly ExecutionHistoryGap[]) => string;
  ProcessInstanceExecutionHistory: ComponentType<Readonly<{ batches: readonly CommittedTransitionBatch[]; inLocalMode: boolean; gaps: readonly ExecutionHistoryGap[] }>>;
}>;

const batches = [{
  commandId: "command-start",
  fromRevision: 0,
  throughRevision: 3,
  transitions: [{
    revision: 1,
    role: { kind: "input", input: "start" },
    element: "StartEvent_1",
    sourceType: "startEvent",
  }, {
    revision: 2,
    role: { kind: "arrive", flow: "Flow_1" },
    element: "Task_Review",
    sourceType: "userTask",
  }, {
    revision: 3,
    role: { kind: "idle" },
    element: null,
    sourceType: null,
  }],
}, {
  commandId: "command-timer",
  fromRevision: 3,
  throughRevision: 4,
  transitions: [{
    revision: 4,
    role: { kind: "input", input: "timerFire" },
    element: "Timer_Deadline",
    sourceType: "boundaryEvent",
  }],
}] as const satisfies readonly CommittedTransitionBatch[];

test("shows each record's role, element and element type in revision order, and no scope ordinal", () => {
  const markup = renderToStaticMarkup(createElement(historyModule.ProcessInstanceExecutionHistory, { batches, gaps: [], inLocalMode: false }));

  assert.deepEqual([...markup.matchAll(/data-revision="(\d+)"/gu)].map((match) => match[1]), ["1", "2", "3", "4"]);
  assert.match(markup, /<strong>Start<\/strong>/u);
  assert.match(markup, /<strong>Sequence Flow arrival<\/strong>[\s\S]*<code>Flow_1<\/code>[\s\S]*<code>Task_Review<\/code>[\s\S]*<code>userTask<\/code>/u);
  assert.match(markup, /<strong>Scope idle<\/strong>[\s\S]*<dt>Element<\/dt><dd>None<\/dd>/u);
  assert.match(markup, /<strong>Timer or job firing<\/strong>[\s\S]*<code>command-timer<\/code>/u);
  assert.doesNotMatch(markup, /Logical time|Stimulus|Operation|Owner scope|Idle scope/u);
});

test("shows in its place which steps the platform can no longer reach, when it noticed, and whether nobody expected it", () => {
  const show = (gaps: readonly ExecutionHistoryGap[]) => renderToStaticMarkup(createElement(historyModule.ProcessInstanceExecutionHistory, {
    inLocalMode: false, batches: [batches[0], { ...batches[1], fromRevision: 9, throughRevision: 10, transitions: [{ ...batches[1].transitions[0], revision: 10 }] }], gaps,
  }));
  const gap = { afterRevision: 3, throughRevision: 8, noticedAtEpochMs: Date.UTC(2026, 11, 28, 12) };
  const markup = show([gap, { afterRevision: 8, throughRevision: 9, noticedAtEpochMs: gap.noticedAtEpochMs, early: true }]);
  assert.deepEqual([...markup.matchAll(/data-(?:revision|gap)="(\d+)"/gu)].map((match) => match[1]), ["1", "2", "3", "4", "9", "10"]);
  assert.match(markup, /data-gap="4"[^>]*><div[^>]*><strong>The platform can no longer reach these steps<\/strong><span>Revisions 4 to 8<\/span>/u);
  assert.match(markup, /<time dateTime="2026-12-28T12:00:00.000Z">/u);
  assert.match(markup, /<span>Revision 9<\/span>[\s\S]*Somebody deleted these steps in Temporal before their time, or the platform was connected to another server, or it could not read for how\s+long Temporal keeps them/u);
  assert.doesNotMatch(show([gap]), /Unexpected|deleted/u);
});

test("says of a history in local mode, and of no other, that it may lack steps", () => {
  const show = (inLocalMode: boolean) => renderToStaticMarkup(createElement(historyModule.ProcessInstanceExecutionHistory, { batches, gaps: [], inLocalMode }));
  assert.match(show(true), /In local mode a complete history is not guaranteed\.[\s\S]*Steps that Temporal has deleted by then are missing\./u);
  assert.doesNotMatch(show(false), /local mode|not guaranteed/u);
});

test("names the first three ranges that are missing and how many more there are", () => {
  const gaps = [1, 4, 10, 20, 30].map((afterRevision) => ({ afterRevision, throughRevision: afterRevision + (afterRevision === 4 ? 1 : 2), noticedAtEpochMs: 1 }));
  assert.equal(historyModule.missingRevisions(gaps.slice(1, 2)), "revision 5");
  assert.equal(historyModule.missingRevisions(gaps.slice(0, 3)), "revisions 2 to 3, 5, 11 to 12");
  assert.equal(historyModule.missingRevisions(gaps), "revisions 2 to 3, 5, 11 to 12 and 2 more ranges");
  assert.equal(historyModule.missingRevisions(gaps.slice(0, 4)), "revisions 2 to 3, 5, 11 to 12 and 1 more range");
});
