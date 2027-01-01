/** What the Overview of an instance says of a history with a gap, beside the lists it makes of that history. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { LocalExecutionHistoryTooLongMessage } from "@bpmn-lean/platform-contracts";
import type { CommittedTransitionBatch, ExecutionHistoryGap } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

const definition = {
  processId: "Process_SequentialMultiInstanceReview", version: 4, semanticProfile: "bpmn-2.0.2",
  source: { id: "review.bpmn", sha256: "982f77f7fcca2d01bd2357c11057c5fdb6aaf3b383ac351a93aa32ab1bbca3ff" },
};
const fired = {
  commandId: "command-timer", fromRevision: 6, throughRevision: 7,
  transitions: [{ revision: 7, role: { kind: "input", input: "timerFire" }, element: "BoundaryTimer_Review", sourceType: "boundaryEvent" }],
} as const satisfies CommittedTransitionBatch;
const gap = { afterRevision: 2, throughRevision: 6, noticedAtEpochMs: 1_000 };
const { ExecutionOverview, OldInstanceNote, ReleasedNote, TakenUpNote } = await loadOverview();

const render = (gaps: readonly ExecutionHistoryGap[], batches: readonly CommittedTransitionBatch[]): string => renderToStaticMarkup(createElement(ExecutionOverview, {
  download: { hasFailed: false, why: null, isPending: false, start: () => undefined }, instance: { processInstanceId: "order-1", definition },
  publication: { headRevision: 7, batches, gaps, current: { revision: 7, state: { status: "running", logicalTimeMs: 0, variables: [] } } },
})).replaceAll("<!-- -->", "");

test("the Overview names the revisions that are missing, and says nothing where none is", () => {
  assert.match(render([gap], [fired]), /<dt>History<\/dt><dd><code>Incomplete: revisions 3 to 6 missing \(see the History tab\)<\/code><\/dd>/u);
  assert.doesNotMatch(render([], [fired]), /Incomplete|<dt>History/u);
});

/** The note about an answer that was `cameOldMs` old when it came, `ageMs` ago. */
const note = (ageMs: number, status = "running", cameOldMs = 0, unanswered = 0, isLocal = false, why: string | null = null) => renderToStaticMarkup(createElement(OldInstanceNote, {
  answeredAtMs: Date.UTC(2026, 11, 31, 10), unanswered, why,
  publication: {
    age: isLocal ? undefined : { oldestEpochMs: Date.UTC(2026, 11, 31, 9), ageMs: cameOldMs, freshForMs: 30_000 - cameOldMs, cameAt: { steadyMs: performance.now() - ageMs, dateMs: Date.now() - ageMs } },
    current: { revision: 7, state: { status } },
  },
  released: false, onReadAgain: () => undefined,
})).replaceAll("<!-- -->", "");

test("a page that was left open says as of when it shows a running instance, and nothing of one that is over or was just read", () => {
  assert.match(note(30_000), /This Process instance is shown as of <time dateTime="2026-12-31T09:00:00\.000Z">[^<]*<\/time>, less than a minute ago\. It may have gone on since\..*>Read again<\/button>/u);
  assert.doesNotMatch(note(30_000), /engine|role="status"/u, "a page that did not ask again knows of no outage");
  assert.equal(note(10_000), "");
  assert.equal(note(600_000, "completed"), "");
});

test("a page that gets only an old state says how old it is, blames the engine for nothing it does not know, and announces no age", () => {
  const html = note(1_000, "running", 360_000);
  assert.match(html, /This Process instance is shown as of <time [^>]*>[^<]*<\/time>, 6 minutes ago\. It may have gone on since\./u);
  const announced = /<p role="status">(.*?)<\/p>/u.exec(html)?.[1];
  assert.equal(announced, "Nothing newer can be read at the moment: the engine may not be answering or no longer know this instance, or the platform may be behind with its reading. This page tries again by itself.");
  assert.equal(note(600_000, "completed", 360_000), "");
});

test("a page whose readings get no answer says so beside the age of what it shows, and blames the engine for nothing", () => {
  const html = note(1_000, "running", 360_000, 1);
  assert.match(html, /This Process instance is shown as of <time [^>]*>[^<]*<\/time>, 6 minutes ago\./u);
  assert.match(html, /<p role="status">The platform has given no newer answer since <time dateTime="2026-12-31T10:00:00\.000Z">[^<]*<\/time>\. This page tries again by itself\.<\/p>/u);
  assert.doesNotMatch(html, /engine/u);
  assert.equal(note(1_000, "running", 0, 5), "", "what it shows is still as fresh as permitted");
  assert.equal(note(600_000, "completed", 360_000, 5), "");
  assert.equal(note(1_000, "running", 0, 1, true), "", "one failure passes unnoticed");
  assert.match(note(1_000, "running", 0, 2, true), /role="status">This Process instance could not be read again since <time dateTime="2026-12-31T10:00:00\.000Z">[^<]*<\/time>\. It is shown as it was then\./u);
  assert.equal(note(1_000, "completed", 0, 2, true), "");
});

test("the note beside an old state gives the platform's own reason for having nothing newer", () => {
  const why = "This Process instance has ended, and the platform has not read the end of each of its steps yet.";
  assert.match(note(1_000, "running", 360_000, 1, false, why), /The platform has given no newer answer since <time [^>]*>[^<]*<\/time>\. It says: This Process instance has ended, and the platform has not read the end of each of its steps yet\. This page tries again by itself\.<\/p>/u);
  assert.match(note(1_000, "running", 0, 2, true, why), /It is shown as it was then\. The platform says: This Process instance has ended, [^<]* yet\.<\/p>/u);
  assert.doesNotMatch(note(1_000, "running", 360_000, 1), /says/u);
});

test("the Overview calls an old state the last known one, and a fresh one the present one", () => {
  const overview = (isOld: boolean) => renderToStaticMarkup(createElement(ExecutionOverview, {
    download: { hasFailed: false, why: null, isPending: false, start: () => undefined }, instance: { processInstanceId: "order-1", definition }, isOld,
    publication: { headRevision: 7, batches: [], gaps: [], current: { revision: 7, state: { status: "running", logicalTimeMs: 0, variables: [] } } },
  }));
  assert.match(overview(false), /Exact current fact.*<dt>Current status<\/dt>/u);
  assert.match(overview(true), /Last known state.*<dt>Last known status<\/dt>/u);
  assert.doesNotMatch(overview(true), /current/iu);
});

test("the list of Timer firings says that some may be missing where the history is incomplete, also when it shows none", () => {
  const missing = /Some may be missing here, since the history of this instance is incomplete\./u;
  assert.match(render([gap], [fired]), missing);
  assert.match(render([gap], []), missing);
  assert.match(render([gap], [fired]), /Revision 7: <code>timerFire<\/code>/u);
  assert.doesNotMatch(render([], [fired]), missing);
  assert.doesNotMatch(render([], []), /Committed Timer firings/u);
});

test("the page of an instance that was taken up says that the platform did not start it and what is not known", () => {
  const html = renderToStaticMarkup(createElement(TakenUpNote)).replaceAll(/\s+/gu, " ");
  assert.match(html, /found this instance in the engine and took it up[\s\S]*Who started it and when is not known here[\s\S]*History tab names them/u);
  assert.doesNotMatch(html, /DMN/u, "what is nearly always right gets no doubt");
});

test("the page of a released instance says since when nothing is known, and names a last status as no present one", () => {
  const note = (lastReadAt: string | null) => renderToStaticMarkup(createElement(ReleasedNote, { release: { processInstanceId: "order-1", releasedAt: "2026-12-28T15:31:00.000Z", lastReadAt } })).replaceAll("<!-- -->", "").replaceAll(/\s+/gu, " ");
  const read = note("2026-12-12T09:14:00.000Z");
  assert.match(read, /Temporal did not know this instance, so an operator released it at <time dateTime="2026-12-28T15:31:00\.000Z">[^<]+<\/time>, and the platform follows it no more\. What became of it was not known\./u);
  assert.match(read, /It was last read at <time dateTime="2026-12-12T09:14:00\.000Z">[^<]+<\/time>: what happened after that is missing\. The Operator history names who released it\./u);
  assert.match(note(null), /Steps may be missing, and nobody knows since when\./u);
  const overview = renderToStaticMarkup(createElement(ExecutionOverview, {
    download: { hasFailed: false, why: null, isPending: false, start: () => undefined }, instance: { processInstanceId: "order-1", definition },
    publication: { headRevision: 7, batches: [fired], gaps: [], current: { revision: 7, released: true, state: { status: "running", logicalTimeMs: 0, variables: [] } } },
  }));
  assert.match(overview, /Unknown to Temporal, released, last status running/u);
});

test("a download of the history that failed is told at its button, beside all that the Overview shows", () => {
  const overview = (hasFailed: boolean, why: string | null = null) => renderToStaticMarkup(createElement(ExecutionOverview, {
    download: { hasFailed, why, isPending: false, start: () => undefined }, instance: { processInstanceId: "order-1", definition },
    publication: { headRevision: 7, batches: [fired], gaps: [], current: { revision: 7, state: { status: "running", logicalTimeMs: 0, variables: [] } } },
  })).replaceAll(/\s+/gu, " ");
  const failed = overview(true);
  assert.match(failed, /<dt>Current status<\/dt><dd><code>running<\/code>/u);
  assert.match(failed, /Download execution history<\/button><\/div><p [^>]*role="alert"[^>]*>The execution history was not downloaded\. What this page shows is not affected, and you can read the history in the History tab\. Try the download again later\. For a very long history it may fail each time\.<\/p>/u);
  assert.doesNotMatch(failed, /take effect|suppressed/u);
  assert.match(overview(true, "It is too old."), />The execution history was not downloaded\. It is too old\. What this page shows is not affected/u);
  const tooLong = overview(true, LocalExecutionHistoryTooLongMessage);
  assert.ok(tooLong.includes(`>The execution history was not downloaded. ${LocalExecutionHistoryTooLongMessage} The History tab keeps what this page has read until the page is read again.</p>`), tooLong);
  assert.doesNotMatch(tooLong, /Try the download again|may fail/u);
  assert.doesNotMatch(overview(false), /role="alert"/u);
});

test("local mode says from 12,000 revisions on that a history that still grows is not shown above 16,000", () => {
  const overview = (headRevision: number, inLocalMode: boolean, status = "running") => renderToStaticMarkup(createElement(ExecutionOverview, {
    download: { hasFailed: false, why: null, isPending: false, start: () => undefined }, instance: { processInstanceId: "order-1", definition },
    publication: { headRevision, inLocalMode, batches: [fired], gaps: [], current: { revision: headRevision, state: { status, logicalTimeMs: 0, variables: [] } } },
  }));
  const warning = /Above 16,000 revisions local mode no longer shows this history here; you can download it now\./u;
  assert.match(overview(12_000, true), warning);
  assert.doesNotMatch(overview(11_999, true), warning);
  assert.doesNotMatch(overview(12_000, false), warning, "the shared database has no such limit");
  assert.doesNotMatch(overview(12_000, true, "completed"), warning, "a history that is over grows no more");
});

/** Builds the page without the tabs, whose diagram and links need a browser. */
async function loadOverview(): Promise<Readonly<{ ExecutionOverview: ComponentType<Record<string, unknown>>; TakenUpNote: ComponentType; OldInstanceNote: ComponentType<Record<string, unknown>>; ReleasedNote: ComponentType<Record<string, unknown>> }>> {
  const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
  const tabs = /process-instance-execution-diagram|process-operator-history|process-description-link/u;
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/process-instance-execution-detail.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) || tabs.test(id) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected instance page build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The instance page test bundle is missing.");
  let runnable = chunk.code.replaceAll(/import \{ (\w+) \} from ['"]([^'"]+)['"];/gu, (statement, name: string, source: string) =>
    tabs.test(source) ? `const ${name} = () => null;` : statement);
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Awaited<ReturnType<typeof loadOverview>>;
}
