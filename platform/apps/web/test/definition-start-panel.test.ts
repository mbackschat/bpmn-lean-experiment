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
// The panel's click rule watches the window's keys from when it is loaded; the library of the buttons is loaded before that.
await import("@bpmn-lean/platform-ui-kit");
const keys = new EventTarget();
const { window: drawnIn } = globalThis;
Object.assign(globalThis, { window: keys });
const module = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Readonly<{
  DefinitionStartPanel: ComponentType<Readonly<{ api: unknown; attempts: DefinitionStartAttempts; definition: DeployedDefinitionVersion }>>;
  StartResult: ComponentType<Readonly<{ result: ProcessInstanceStartResult }>>;
}>;
Object.assign(globalThis, { window: drawnIn });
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
  onClick?: (event: Readonly<{ detail: number; timeStamp?: number; currentTarget?: object; nativeEvent?: object }>) => void;
  type?: string;
  ref?: unknown;
  afterwards?: unknown;
  "aria-label"?: string;
}>;

function elementsOf(node: ReactNode): readonly Drawn[] {
  if (Array.isArray(node)) return node.flatMap(elementsOf);
  return isValidElement<Drawn>(node) ? [node.props, ...elementsOf(node.props.children)] : [];
}

/** The panel on a page that draws nothing, with a server that answers every start at once, and the identities that it was sent. */
function startPage(answered: (startId: string) => Promise<ProcessInstanceStartResult> = async (startId) =>
  ({ status: "started", contentCompared: true, instance: { processInstanceId: `instance-of-${startId}`, definition } })) {
  const sent: string[] = [];
  let made = 0;
  const attempts = new DefinitionStartAttempts(() => `start-${made += 1}`);
  const api = {
    start: async (_definition: DeployedDefinitionVersion, startId: string): Promise<ProcessInstanceStartResult> => {
      sent.push(startId);
      return await answered(startId);
    },
  };
  const page = pageOf(() => (module.DefinitionStartPanel as (props: object) => ReactElement)({ api, attempts, definition }));
  const button = (label: string): Drawn | undefined => elementsOf(page.result).find(({ children, onPress, onClick }) => (onPress ?? onClick) !== undefined && children === label);
  const press = async (label: string): Promise<void> => {
    const { onPress, onClick } = button(label)!;
    if (onPress !== undefined) onPress();
    else onClick!({ detail: 1 });
    await page.settle();
  };
  const enterKey = async (value: string): Promise<void> => {
    elementsOf(page.result).find(({ type, onChange }) => type === "text" && onChange !== undefined)!.onChange!({ currentTarget: { value } });
    await page.settle();
  };
  return { page, sent, button, press, enterKey, markup: () => renderToStaticMarkup(page.result), attempts };
}

/** Presses Start at `timeStamp`: with the mouse, a finger, or a key, which has no count. */
async function startAt(started: ReturnType<typeof startPage>, by: "mouse" | "touch" | "key", timeStamp: number, detail = by === "key" ? 0 : 1): Promise<void> {
  // The same button, whatever it says while a start is under way.
  (started.button("Start version 1") ?? started.button("Starting…"))!.onClick!({ detail, timeStamp, currentTarget: keys, ...(by === "key" ? {} : { nativeEvent: { pointerType: by } }) });
  await started.page.settle();
}

test("a double click on Start starts one instance, and the next single click starts another", async () => {
  const started = startPage();
  await startAt(started, "mouse", 100_000);
  await startAt(started, "mouse", 100_100, 2);
  assert.deepEqual(started.sent, ["start-1"]);
  assert.equal(started.button("Start version 1")!["aria-disabled"], undefined, "the button does not wait");
  await startAt(started, "mouse", 100_200);
  assert.deepEqual(started.sent, ["start-1", "start-2"]);
  assert.equal(started.button("Start another"), undefined);
  started.page.leave();
});

test("two presses of Enter or two taps within half a second start one instance, and a held Enter none besides", async () => {
  const started = startPage();
  await startAt(started, "key", 200_000);
  await startAt(started, "key", 200_300);
  assert.equal(started.sent.length, 1);
  await startAt(started, "key", 201_000);
  assert.equal(started.sent.length, 2);
  await startAt(started, "touch", 202_000);
  await startAt(started, "touch", 202_200);
  assert.equal(started.sent.length, 3);
  // The browser repeats a held key by itself, the first time after about half a second.
  keys.dispatchEvent(Object.assign(new Event("keydown"), { repeat: true }));
  await startAt(started, "key", 203_000);
  assert.equal(started.sent.length, 3);
  keys.dispatchEvent(new Event("keyup"));
  await startAt(started, "key", 204_000);
  assert.equal(started.sent.length, 4);
  started.page.leave();
});

/** A server that answers when the test says so. */
function held() {
  const waiting: ((result: ProcessInstanceStartResult) => void)[] = [];
  return {
    answered: (): Promise<ProcessInstanceStartResult> => new Promise((resolve) => { waiting.push(resolve); }),
    answer: () => { waiting.shift()!({ status: "started", contentCompared: true, instance: { processInstanceId: "I", definition } }); },
  };
}

test("a start under way takes no second press, however late it comes", async () => {
  const server = held();
  const started = startPage(server.answered);
  await startAt(started, "mouse", 300_000);
  await startAt(started, "mouse", 360_000);
  assert.equal(started.sent.length, 1);
  server.answer();
  await started.page.settle();
  await startAt(started, "mouse", 370_000);
  assert.equal(started.sent.length, 2);
  server.answer();
  await started.page.settle();
  started.page.leave();
});

test("a start that is answered after another version was shown leaves its request for the panel that is mounted then", async () => {
  const server = held();
  const { page, button, attempts } = startPage(server.answered);
  await page.settle();
  button("Start version 1")!.onClick!({ detail: 1 });
  await page.settle();
  page.leave();
  const other = pageOf(() => (module.DefinitionStartPanel as (props: object) => ReactElement)({ api: {}, attempts, definition: { ...definition, version: 2 } }));
  await other.settle();
  other.leave();
  server.answer();
  await other.settle();
  assert.equal(attempts.requests.open("start", definition).length, 1);
});

test("a rejected repeat says of itself that it started nothing", async () => {
  let isAway = true;
  const { page, press, markup } = startPage(async () => {
    if (isAway) throw new Error("Failed to fetch");
    return { status: "rejected", definition, failure: { code: "definition-not-deployed", evidence: "not registered" } };
  });
  await press("Start version 1");
  isAway = false;
  await press("Start version 1");
  assert.match(markup(), /This repeat started nothing/u);
  assert.doesNotMatch(markup(), /Process instance not started/u);
  page.leave();
});

test("the start panel gives the notice the business key field to go on to", () => {
  const { page } = startPage();
  const drawn = elementsOf(page.result);
  assert.equal(drawn.find((element) => element.afterwards !== undefined)!.afterwards, drawn.find((element) => element.type === "text" && element.ref !== undefined)!.ref);
  page.leave();
});

test("a click on an input row that has just moved up removes it, and the second click of a pair removes none", async () => {
  const { page } = startPage();
  const rows = (): number => elementsOf(page.result).filter((element) => element["aria-label"]?.startsWith("Remove input") === true).length;
  for (const row of [1, 2]) {
    elementsOf(page.result).find(({ children }) => children === "Add input")!.onPress!();
    await page.settle();
    assert.equal(rows(), row);
  }
  const remove = async (detail = 1): Promise<void> => {
    const { onClick, onPress } = elementsOf(page.result).find((element) => element["aria-label"] === "Remove input 1")!;
    if (onClick !== undefined) onClick({ detail, timeStamp: performance.now(), nativeEvent: { pointerType: "mouse" } });
    else onPress!();
    await page.settle();
  };
  await remove();
  await remove(2);
  assert.equal(rows(), 1);
  await remove();
  assert.equal(rows(), 0);
  page.leave();
});
