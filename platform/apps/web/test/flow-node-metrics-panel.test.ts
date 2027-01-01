import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

const workspace = await readFile(
  new URL("../src/operations-workspace.tsx", import.meta.url),
  "utf8",
);
const panel = await readFile(
  new URL("../src/flow-node-metrics-panel.tsx", import.meta.url),
  "utf8",
);

test("owns metrics in Operations with the existing honest metric states", () => {
  assert.match(workspace, /label: "Process metrics"/u);
  assert.match(workspace, /<ProcessMetricsWorkspace/u);
  assert.match(workspace, /metricsApi/u);
  assert.match(panel, /Process metrics are unavailable\./u);
  assert.match(panel, />Retry</u);
  assert.match(panel, /All retained evidence/u);
  assert.match(panel, /No completed samples/u);
  assert.match(panel, /<td>\{metric\.stopped\}<\/td>/u);
  assert.match(panel, /aria-describedby": missingSteps/u);
  assert.match(panel, /onMissingMetricElementIds/u);
});

test("metrics that add up old instances say how many are old and how old the oldest is, and announce only that the engine was not read", async () => {
  const OldMetricsNote = await loadOldMetricsNote();
  const note = (aged?: object, cameOldMs = 360_000, shownMs = 0, kept: object = {}) => renderToStaticMarkup(createElement(OldMetricsNote, {
    ...kept,
    metrics: {
      age: { oldestEpochMs: 1_000, ageMs: cameOldMs, freshForMs: 30_000 - cameOldMs, cameAt: { steadyMs: performance.now() - shownMs, dateMs: Date.now() - shownMs } },
      ...(aged === undefined ? {} : { aged }),
    },
    onReadAgain: () => undefined,
  })).replaceAll("<!-- -->", "");
  const stuck = { processInstances: 1, ofProcessInstances: 40, oldestEpochMs: 1_000, nothingReadSinceEpochMs: null };
  assert.match(note(stuck), /<p>1 of 40 open Process instances counts here as it was read last, as of <time [^>]*>[^<]*<\/time>, 6 minutes ago\. It may have gone on since\.<\/p>.*>Read again<\/button>/u);
  assert.doesNotMatch(note(stuck), /role="status"/u);
  const silent = note({ ...stuck, processInstances: 40, nothingReadSinceEpochMs: 2_000 });
  assert.match(silent, /<p>40 of 40 open Process instances count here as they were read last, the oldest as of <time [^>]*>[^<]*<\/time>, 6 minutes ago\. They may have gone on since\.<\/p>/u);
  assert.match(silent, /<p role="status">Nothing has been read from the engine since <time dateTime="1970-01-01T00:00:02\.000Z">[^<]*<\/time>\.<\/p>/u);
  assert.match(note(undefined, 0, 90_000), /<p>These metrics are as of <time [^>]*>[^<]*<\/time>, 1 minute ago\. Process instances may have gone on since\.<\/p>/u);
  assert.equal(note(undefined, 0), "");
  const unanswered = note({ ...stuck, nothingReadSinceEpochMs: 2_000 }, 360_000, 0, { notReadSinceMs: 3_000 });
  assert.match(unanswered, /<p>1 of 40 open Process instances .*, 6 minutes ago\..*<p role="status">The platform has given no newer numbers since <time dateTime="1970-01-01T00:00:03\.000Z">[^<]*<\/time>\. This page tries again by itself\.<\/p>/u);
  assert.doesNotMatch(unanswered, /from the engine/u, "nobody knows that any more");
  assert.match(note(stuck, 360_000, 0, { oldSinceMs: 3_000 }), /6 minutes ago/u, "the age of the numbers stays while they are read, and not that of the answer");
  assert.match(note(undefined, 0, 0, { notReadSinceMs: 3_000 }), /^<div[^>]*><p role="status">This set of metrics could not be read again since/u);
  assert.match(note(undefined, 0, 0, { oldSinceMs: 3_000 }), /This set of metrics is from .*being read again/u);
});

/** Builds the panel without its diagram, which needs a browser. */
async function loadOldMetricsNote(): Promise<ComponentType<Record<string, unknown>>> {
  const dependencies = ["react/jsx-runtime", "react", "@tanstack/react-query", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/flow-node-metrics-panel.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) || id.includes("definition-diagram") },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected metrics panel build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The metrics panel test bundle is missing.");
  let runnable = chunk.code.replaceAll(/import \{ (\w+) \} from ['"][^'"]*definition-diagram[^'"]*['"];/gu, "const $1 = () => null;");
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return (await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`)).OldMetricsNote;
}
