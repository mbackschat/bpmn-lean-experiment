import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { DeployedDefinitionVersion, ProcessInstanceStartResult } from "@bpmn-lean/platform-contracts";
import { createElement, isValidElement } from "react";
import type { ComponentType, ReactElement, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { DefinitionStartAttempts } from "../src/definition-start-attempt.ts";
import { pageOf } from "./hook-page.ts";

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

type Drawn = Readonly<{
  "aria-disabled"?: boolean;
  children?: ReactNode;
  onChange?: (event: object) => void;
  onPress?: () => void;
  type?: string;
  ref?: unknown;
  afterwards?: unknown;
}>;

function elementsOf(node: ReactNode): readonly Drawn[] {
  if (Array.isArray(node)) return node.flatMap(elementsOf);
  return isValidElement<Drawn>(node) ? [node.props, ...elementsOf(node.props.children)] : [];
}

/** The panel on a page that draws nothing, with a server that answers every start at once, and the identities that it was sent. */
function startPage() {
  const sent: string[] = [];
  let made = 0;
  const attempts = new DefinitionStartAttempts(() => `start-${made += 1}`);
  const api = {
    start: async (_definition: DeployedDefinitionVersion, startId: string): Promise<ProcessInstanceStartResult> => {
      sent.push(startId);
      return { status: "started", contentCompared: true, instance: { processInstanceId: `instance-of-${startId}`, definition } };
    },
  };
  const page = pageOf(() => (module.DefinitionStartPanel as (props: object) => ReactElement)({ api, attempts, definition }));
  const button = (label: string): Drawn | undefined => elementsOf(page.result).find(({ children, onPress }) => onPress !== undefined && children === label);
  const press = async (label: string): Promise<void> => {
    button(label)!.onPress!();
    await page.settle();
  };
  return { page, sent, button, press };
}

test("a press after the answer, as the second click of a double click or a held key gives, starts no second instance", async () => {
  const { page, sent, button, press } = startPage();
  // The handler the page had when it was pressed, which a press uses that arrives before the page is drawn anew.
  const first = button("Start version 1")!.onPress!;
  await press("Start version 1");
  first();
  await page.settle();
  await press("Start version 1");
  await press("Start version 1");
  assert.deepEqual(sent, ["start-1"]);
  assert.equal(button("Start version 1")!["aria-disabled"], true, "the button shows that it takes no press");
  page.leave();
});

test("another instance is started after “Start another”, or with a changed value", async () => {
  const { page, sent, button, press } = startPage();
  assert.equal(button("Start another"), undefined);
  await press("Start version 1");
  await press("Start another");
  assert.equal(button("Start version 1")!["aria-disabled"], undefined);
  assert.equal(button("Start another"), undefined);
  await press("Start version 1");
  assert.deepEqual(sent, ["start-1", "start-2"]);
  elementsOf(page.result).find(({ type, onChange }) => type === "text" && onChange !== undefined)!.onChange!({ currentTarget: { value: "4711" } });
  await page.settle();
  await press("Start version 1");
  await press("Start version 1");
  assert.deepEqual(sent, ["start-1", "start-2", "start-3"]);
  page.leave();
});

test("the start panel gives the notice the business key field to go on to", () => {
  const { page } = startPage();
  const drawn = elementsOf(page.result);
  assert.equal(drawn.find((element) => element.afterwards !== undefined)!.afterwards, drawn.find((element) => element.type === "text" && element.ref !== undefined)!.ref);
  page.leave();
});
