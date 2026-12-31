import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { DeployedDefinitionVersion, ProcessInstanceStartResult } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { DefinitionStartAttempts } from "../src/definition-start-attempt.ts";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-ui-kit", "@bpmn-lean/platform-contracts"] as const;
const built = await build({
  configFile: false, logLevel: "silent",
  build: {
    minify: false, write: false, target: "esnext",
    ssr: fileURLToPath(new URL("../src/definition-start-panel.tsx", import.meta.url)),
    rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
  },
});
if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected Start panel test bundle.");
const chunk = built.output.find((entry) => entry.type === "chunk");
if (chunk === undefined) throw new Error("Start panel test bundle is missing.");
let runnable = chunk.code;
for (const dependency of dependencies) {
  runnable = runnable.replaceAll(`'${dependency}'`, JSON.stringify(import.meta.resolve(dependency)));
  runnable = runnable.replaceAll(`"${dependency}"`, JSON.stringify(import.meta.resolve(dependency)));
}
const module = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Readonly<{
  DefinitionStartPanel: ComponentType<Readonly<{ api: unknown; attempts: DefinitionStartAttempts; definition: DeployedDefinitionVersion }>>;
  StartResult: ComponentType<Readonly<{ result: ProcessInstanceStartResult }>>;
}>;
const definition = {
  processId: "GenericProcess", version: 1,
  source: { kind: "bpmnSource", id: "generic.bpmn", sha256: "a".repeat(64), byteLength: 16, declaredEncoding: null, decodedAs: "UTF-8" },
  semanticProfile: "explicit-profile", sourceOverlay: { id: "literal", sha256: "b".repeat(64) },
  startCapabilities: { messageStarts: [], timerStarts: [] },
} as const satisfies DeployedDefinitionVersion;

test("offers explicit string input without creating a default row or model-specific fields", () => {
  const html = renderToStaticMarkup(createElement(module.DefinitionStartPanel, { api: {}, attempts: new DefinitionStartAttempts(), definition }));
  assert.match(html, /Add input/u);
  assert.match(html, /String/u);
  assert.match(html, /Start version 1/u);
  assert.doesNotMatch(html, /<(?:fieldset|textarea)\b/u);
  assert.equal(html.match(/<input\b/gu)?.length, 1, "the business key alone");
  assert.doesNotMatch(html, /invoiceValidator|policyChecker|JSON editor/u);
});

test("says beside the business key who sees it, for a preset as well", () => {
  const html = renderToStaticMarkup(createElement(module.DefinitionStartPanel, { api: {}, attempts: new DefinitionStartAttempts(), definition }));
  const id = /<p[^>]* id="([^"]+)">An order number or another reference\. Everybody who sees a task of this instance, or of a process it calls, sees the key, and the operations group can search by it\. Enter nothing confidential\./u.exec(html)?.[1];
  assert.ok(id !== undefined);
  assert.match(html, new RegExp(`<label>Business key \\(optional\\)<input[^>]*aria-describedby="${id}"`, "u"));
});

test("warns before a start by hand where a timer starts the process as well", () => {
  const timed = { ...definition, startCapabilities: { messageStarts: [], timerStarts: [{ startEventId: "S", durationMs: null }] } };
  const render = (shown: DeployedDefinitionVersion) => renderToStaticMarkup(createElement(module.DefinitionStartPanel, { api: {}, attempts: new DefinitionStartAttempts(), definition: shown }));
  const id = /<p[^>]* id="([^"]+)">A timer can start this process as well\. Your start is an extra one\. It neither replaces nor moves a start of the timer\./u.exec(render(timed))?.[1];
  assert.ok(id !== undefined);
  assert.match(render(timed), new RegExp(`<button[^>]*aria-describedby="${id}"[^>]*>Start version 1</button>`, "u"));
  assert.doesNotMatch(render(definition), /timer/iu);
});

test("warns that key and values of an instance are not verified only where its start data could not be compared", () => {
  for (const contentCompared of [true, false]) {
    const html = renderToStaticMarkup(createElement(module.StartResult, { result: { status: "started", contentCompared, instance: { processInstanceId: "found", definition } } }));
    assert.equal(/Process instance started/u.test(html), contentCompared);
    assert.equal(/This instance already exists[\s\S]*could not verify its original business key or starting values\. Check the instance ID against your records before you go on\./u.test(html), !contentCompared);
  }
});

test("retains the exact Alpha input and does not offer generic edits for that preset", () => {
  const alpha = {
    ...definition,
    processId: "Process_SequentialMultiInstanceReview",
    semanticProfile: "bpmn-2.0.2",
    source: { ...definition.source, sha256: "982f77f7fcca2d01bd2357c11057c5fdb6aaf3b383ac351a93aa32ab1bbca3ff" },
    sourceOverlay: null,
  };
  const html = renderToStaticMarkup(createElement(module.DefinitionStartPanel, { api: {}, attempts: new DefinitionStartAttempts(), definition: alpha }));
  assert.match(html, /contract, invoice, receipt/u);
  assert.doesNotMatch(html, /Add input/u);
});

test("a start that the engine refused is told with the engine's code, what to do and that nothing runs", () => {
  const html = renderToStaticMarkup(createElement(module.StartResult, { result: { status: "refused", definition, refusal: { outcome: "rolledBack", code: "multiInstance.negativeCount" } } }));
  assert.match(html, /Process instance not started.*GenericProcess, version 1.*<code>multiInstance\.negativeCount<\/code>.*Nothing was started, and nothing runs\./u);
});
