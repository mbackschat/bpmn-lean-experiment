import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { RouterContextProvider, createMemoryHistory, createRootRoute, createRouter } from "@tanstack/react-router";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import type { ProcessShowcaseEntry } from "../../../../model-corpus/rc-showcases.ts";
import type { ProcessShowcasePanelProps } from "../src/process-showcase-panel.tsx";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit", "@tanstack/react-router"] as const;
const built = await build({
  configFile: false, logLevel: "silent",
  build: {
    minify: false, write: false, target: "esnext",
    ssr: fileURLToPath(new URL("../src/process-showcase-panel.tsx", import.meta.url)),
    rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
  },
});
if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected showcase panel test bundle.");
const chunk = built.output.find((entry) => entry.type === "chunk");
if (chunk === undefined) throw new Error("The showcase panel test bundle is missing.");
let runnable = chunk.code;
for (const dependency of dependencies) for (const quote of ["'", '"']) {
  runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
}
const { ProcessShowcasePanel } = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Readonly<{ ProcessShowcasePanel: ComponentType<ProcessShowcasePanelProps> }>;

const review: ProcessShowcaseEntry = {
  id: "review", title: "Review", businessPurpose: "A review.", sourcePath: "review.bpmn", sha256: "a".repeat(64), profile: "profile", xml: "<definitions/>",
  bpmnProcesses: [{ id: "Review", name: null }], capabilityIds: [], pipelineCaseId: null, browserEvidence: "journeyBacked", browserLimit: "None.",
  showcase: { mode: "human", tryIt: "Start it.", start: { instanceId: "review-1" } as unknown as NonNullable<ProcessShowcaseEntry["showcase"]>["start"] },
};

function shown(isOperator: boolean | null, isPrepared: boolean): string {
  const definition = {
    processId: "Review", version: 1, semanticProfile: review.profile, sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
    source: { kind: "bpmnSource", id: "review.bpmn", sha256: review.sha256, byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
  } as const;
  const panel = createElement(ProcessShowcasePanel, {
    api: {} as never, operator: { isOperator, askAgain: () => undefined }, entries: [review], definitions: isPrepared ? [definition] : [],
    navigation: { search: { model: review.id }, navigate: () => undefined, retainSelection: () => undefined }, onPrepared: async () => undefined, onBack: () => undefined,
  });
  const router = createRouter({ routeTree: createRootRoute(), history: createMemoryHistory() });
  return renderToStaticMarkup(createElement(RouterContextProvider, { router, children: panel })).replaceAll("<!-- -->", "");
}

test("only a member of the operations group is offered to prepare a showcase, and everybody the links of a prepared one", () => {
  const button = />Prepare this showcase<\/button>/u;
  assert.match(shown(true, false), button);
  const others = shown(false, false);
  assert.doesNotMatch(others, button);
  assert.match(others, /Only members of the operations group can prepare a showcase, which deploys its process model\. Ask one of them, or ask whoever runs the platform to add you to the group\. You can start the showcases that are prepared\./u);
  assert.doesNotMatch(others, /Next: we’ll open the starting details/u);
  assert.doesNotMatch(shown(null, false), button);
  for (const isOperator of [true, false, null]) {
    const prepared = shown(isOperator, true);
    assert.match(prepared, /Prepared · Ready to start.*>Go to Start</u);
    assert.doesNotMatch(prepared, /operations group|Checking whether/u);
  }
});
