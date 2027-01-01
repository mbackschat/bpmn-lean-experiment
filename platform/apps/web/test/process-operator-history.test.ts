import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";

import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { transformWithEsbuild } from "vite";
import type { OperatorAuditExport } from "@bpmn-lean/platform-contracts";
import { wholeHistory } from "@bpmn-lean/platform-contracts/testing";

/** The module of a page part that Node can import: its styles give their own names, and its imports are found from here. */
async function pagePart(file: string, parts: Readonly<Record<string, string>> = {}): Promise<string> {
  const source = await readFile(new URL(`../src/${file}`, import.meta.url), "utf8");
  const { code } = await transformWithEsbuild(source, file, { format: "esm", jsx: "automatic", loader: "tsx" });
  const runnable = code
    .replace(/import \{\s*downloadOperatorAudit,?\s*\} from "\.\/operator-audit-api\.ts";/u, "function downloadOperatorAudit() {}")
    .replace(/import styles from "\.\/[a-z-]+\.module\.css";/u, "const styles = new Proxy({}, { get: (_target, key) => String(key) });")
    .replace(/import \{ RefreshNote \} from "\.\/refresh-note\.tsx";/u, "const RefreshNote = () => null;")
    .replace(/import \{ NotReadAgain, OldReading \} from "\.\/unread-instances\.tsx";/u, "const NotReadAgain = () => null, OldReading = NotReadAgain;")
    .replaceAll(/ from "([^"]+)";/gu, (_all, from: string) =>
      ` from ${JSON.stringify(parts[from] ?? import.meta.resolve(from.startsWith("./") ? `../src/${from.slice(2)}` : from))};`);
  return `data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`;
}
const module = await import(
  await pagePart("process-operator-history.tsx", { "./history-marks.tsx": await pagePart("history-marks.tsx") })
) as Readonly<{
  OperatorAuditCollections: ComponentType<Readonly<{ value: OperatorAuditExport }>>;
}>;

const value = {
  format: "bpmn-lean.operator-audit.v1",
  instance: {
    processInstanceId: "instance-1",
    definition: {
      processId: "Process_1",
      version: 1,
      source: {
        kind: "bpmnSource",
        id: "source.bpmn",
        sha256: "a".repeat(64),
        byteLength: 100,
        declaredEncoding: "UTF-8",
        decodedAs: "UTF-8",
      },
      semanticProfile: "profile-1",
      sourceOverlay: null,
      startCapabilities: { messageStarts: [], timerStarts: [] },
    },
  },
  work: {
    headEventId: "work-2",
    events: [{
      eventId: "work-1",
      actorId: "worker-a",
      recordedAt: "2026-08-15T10:20:00.000Z",
      hostingProcessInstanceId: "instance-1",
      taskId: { processInstanceId: "instance-1", elementId: "Task_A", activation: 1 },
      action: { kind: "claim", actionId: "claim-1", outcome: "claimed" },
    }, {
      eventId: "work-2",
      actorId: "worker-b",
      recordedAt: "2026-08-15T10:00:00.000Z",
      hostingProcessInstanceId: "instance-1",
      taskId: { processInstanceId: "instance-1", elementId: "Task_B", activation: 2 },
      action: { kind: "completion", actionId: "complete-2", outcome: "committed" },
    }],
    ...wholeHistory,
  },
  incidentActions: {
    headEventId: "incident-2",
    events: [{
      eventId: "incident-1",
      actorId: "operator-a",
      recordedAt: "2026-08-15T10:00:00.000Z",
      hostingProcessInstanceId: "instance-1",
      incidentId: {
        effectId: { processInstanceId: "instance-1", elementId: "Service_A", activation: 1 },
        generation: 1,
      },
      actionId: "retry-1",
      actionKind: "retryIncident",
      outcome: "committed",
    }, {
      eventId: "incident-2",
      actorId: "operator-b",
      recordedAt: "2026-08-15T09:00:00.000Z",
      hostingProcessInstanceId: "instance-1",
      incidentId: {
        effectId: { processInstanceId: "instance-1", elementId: "Service_B", activation: 2 },
        generation: 1,
      },
      actionId: "cancel-2",
      actionKind: "cancelIncidentProcess",
      outcome: "rejected",
    }],
    ...wholeHistory,
  },
  release: null,
} as const satisfies OperatorAuditExport;

test("renders two labelled source-local collections without a merged chronology", () => {
  const html = renderToStaticMarkup(createElement(module.OperatorAuditCollections, { value }));

  assert.match(html, /Work actions \(2\)/u);
  assert.match(html, /Captured head <code>work-2<\/code>/u);
  assert.match(html, /aria-label="Work actions"/u);
  assert.match(html, /Operator actions \(2\)/u);
  assert.match(html, /Captured head <code>incident-2<\/code>/u);
  assert.match(html, /aria-label="Operator actions"/u);
  assert.ok(html.indexOf("<code>work-1</code>") < html.lastIndexOf("<code>work-2</code>"));
  assert.ok(html.indexOf("<code>incident-1</code>") < html.lastIndexOf("<code>incident-2</code>"));
  assert.ok(html.lastIndexOf("<code>work-2</code>") < html.indexOf("<code>incident-1</code>"));
  assert.doesNotMatch(html, /global sequence|merged timeline/iu);
});

test("renders complete work and incident identities, actions, actors, and outcomes", () => {
  const html = renderToStaticMarkup(createElement(module.OperatorAuditCollections, { value }));

  for (const expected of [
    "instance-1 / Task_A / activation 1",
    "claim-1",
    "claimed",
    "worker-a",
    "instance-1 / Service_B / activation 2 / generation 1",
    "cancel-2",
    "Cancel Process",
    "rejected",
    "operator-b",
  ]) assert.match(html, new RegExp(expected, "u"));
});

test("a freed task names the holder beside the operator, and one that was given back names nobody", () => {
  const render = (action: object) => renderToStaticMarkup(createElement(module.OperatorAuditCollections, {
    value: { ...value, work: { ...value.work, events: [{ ...value.work.events[0], actorId: "olga", action }] } } as unknown as OperatorAuditExport,
  }));
  const release = { kind: "release", actionId: "free-1", outcome: "released" };
  assert.match(render({ ...release, heldBy: "anna" }), /Free task held by anna/u);
  assert.doesNotMatch(render(release), /held by/u);
});

test("names who released the instance, when, and what was confirmed", () => {
  const render = (release: OperatorAuditExport["release"]) => renderToStaticMarkup(createElement(module.OperatorAuditCollections, { value: { ...value, release } }));
  const release = { releaseId: "0d9f6b54-6f0e-4a5b-9a53-0c1d2e3f4a5b", actorId: "A. Example", recordedAt: "2026-12-28T15:31:00.000Z", cause: "tooEarly", temporalPutBack: true } as const;
  assert.match(render(release), /Released at 2026-12-28T15:31:00\.000Z by A\. Example, because Temporal did not know this instance\. It was missing earlier than Temporal deletes an ended instance, as far as the platform could tell\. It was confirmed that Temporal had been put back on purpose\./u);
  assert.doesNotMatch(render({ ...release, cause: "expected", temporalPutBack: false }), /earlier than|on purpose/u);
  assert.doesNotMatch(render(null), /Released at/u);
});

test("states an independent empty stream and its null head exactly", () => {
  const empty = structuredClone(value) as any;
  empty.incidentActions = { headEventId: null, events: [], ...wholeHistory };
  const html = renderToStaticMarkup(createElement(module.OperatorAuditCollections, { value: empty }));

  assert.match(html, /Operator actions \(0\)/u);
  assert.match(html, /Captured head: empty/u);
  assert.match(html, /No operator actions were captured/u);
});

test("marks each gap in its place and says on top of each list whether it is whole", () => {
  const damaged = {
    ...value,
    work: { ...value.work, marks: [{ kind: "oneRecord", position: 0 }, { kind: "missing", position: 1, count: 2 }], completeness: { comparison: "compared", damaged: 1, missing: 2, notCopied: 0 } },
  } as const satisfies OperatorAuditExport;
  const html = renderToStaticMarkup(createElement(module.OperatorAuditCollections, { value: damaged }));
  const places = ["This history is incomplete: 1 entry is damaged and 2 entries are missing.", "damaged in one of its two records", "<code>work-1</code>", "2 entries are missing here.", "<code>work-2</code></td>",
    "All entries of this history were compared with their second record and agree with it.", "<code>incident-1</code>"].map((text) => html.indexOf(text));
  assert.ok(places.every((place) => place >= 0), String(places));
  assert.deepEqual(places, places.toSorted((one, other) => one - other));
});
