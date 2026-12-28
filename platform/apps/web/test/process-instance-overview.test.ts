/** What the Overview of an instance says of a history with a gap, beside the lists it makes of that history. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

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
const { ExecutionOverview, TakenUpNote } = await loadOverview();

const render = (gaps: readonly ExecutionHistoryGap[], batches: readonly CommittedTransitionBatch[]): string => renderToStaticMarkup(createElement(ExecutionOverview, {
  busy: false, instance: { processInstanceId: "order-1", definition }, onDownload: () => undefined,
  publication: { headRevision: 7, batches, gaps, current: { revision: 7, state: { status: "running", logicalTimeMs: 0, variables: [] } } },
})).replaceAll("<!-- -->", "");

test("the Overview names the revisions that are missing, and says nothing where none is", () => {
  assert.match(render([gap], [fired]), /<dt>History<\/dt><dd><code>Incomplete: revisions 3 to 6 missing \(see the History tab\)<\/code><\/dd>/u);
  assert.doesNotMatch(render([], [fired]), /Incomplete|<dt>History/u);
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
  assert.match(html, /found this instance in the engine and took it up[\s\S]*no record of who started the instance, when, and with which start data[\s\S]*History tab names them[\s\S]*DMN files[\s\S]*keeps those it started with[\s\S]*may show others/u);
});

/** Builds the page without the tabs, whose diagram and links need a browser. */
async function loadOverview(): Promise<Readonly<{ ExecutionOverview: ComponentType<Record<string, unknown>>; TakenUpNote: ComponentType }>> {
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
