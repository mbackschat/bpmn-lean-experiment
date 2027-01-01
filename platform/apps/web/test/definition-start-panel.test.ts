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
  onClick?: (event: Readonly<{ detail: number; timeStamp?: number }>) => void;
  type?: string;
  ref?: unknown;
  afterwards?: unknown;
  hasStartAnotherAbove?: boolean;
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

test("“Start another” starts one more at once, and a changed value starts on the first press", async () => {
  const { page, sent, button, press, enterKey } = startPage();
  assert.equal(button("Start another"), undefined);
  await press("Start version 1");
  await press("Start another");
  assert.deepEqual(sent, ["start-1", "start-2"]);
  assert.equal(button("Start version 1")!["aria-disabled"], true);
  await enterKey("4711");
  assert.equal(button("Start another"), undefined);
  await press("Start version 1");
  await press("Start version 1");
  assert.deepEqual(sent, ["start-1", "start-2", "start-3"]);
  page.leave();
});

/** A server that answers when the test says so. */
function held() {
  const waiting: ((result: ProcessInstanceStartResult) => void)[] = [];
  return {
    answered: (): Promise<ProcessInstanceStartResult> => new Promise((resolve) => { waiting.push(resolve); }),
    answer: () => { waiting.shift()!({ status: "started", contentCompared: true, instance: { processInstanceId: "I", definition } }); },
  };
}

test("“Start another” takes neither the second click of a pair nor a press while a start is under way", async () => {
  const server = held();
  const { page, sent, button } = startPage(server.answered);
  button("Start version 1")!.onPress!();
  await page.settle();
  server.answer();
  await page.settle();
  const another = button("Start another")!.onClick!;
  another({ detail: 2 });
  await page.settle();
  assert.equal(sent.length, 1);
  another({ detail: 1 });
  another({ detail: 1 });
  await page.settle();
  button("Start another")!.onClick!({ detail: 1 });
  await page.settle();
  assert.equal(sent.length, 2);
  server.answer();
  await page.settle();
  // A key on the button has no count of clicks.
  button("Start another")!.onClick!({ detail: 0 });
  await page.settle();
  assert.equal(sent.length, 3);
  page.leave();
});

test("the explanation of a waiting button stands in a region that was there before it, and so is announced", async () => {
  const { page, press, markup } = startPage();
  assert.match(markup(), /role="status"><\/div>/u);
  await press("Start version 1");
  assert.match(markup(), /role="status"><p [^>]*>So that a double click starts nothing twice[^<]*Quick clicks on it count as one\.<\/p>/u);
  page.leave();
});

test("a failed start of other values leaves no button waiting without a way on", async () => {
  let isAway = false;
  const { page, sent, button, press, enterKey } = startPage(async () => {
    if (isAway) throw new Error("Failed to fetch");
    return { status: "started", contentCompared: true, instance: { processInstanceId: "I", definition } };
  });
  await press("Start version 1");
  await enterKey("4711");
  isAway = true;
  await press("Start version 1");
  await enterKey("");
  isAway = false;
  assert.ok(button("Start version 1")!["aria-disabled"] === undefined || button("Start another") !== undefined, "a waiting button comes with its way on");
  assert.equal(sent.length, 2);
  page.leave();
});

test("where “Start another” gets no instance, the Start button takes its press again", async () => {
  let isAway = false;
  const { page, sent, button, press } = startPage(async () => {
    if (isAway) throw new Error("Failed to fetch");
    return { status: "started", contentCompared: true, instance: { processInstanceId: "I", definition } };
  });
  await press("Start version 1");
  isAway = true;
  await press("Start another");
  assert.deepEqual([button("Start another"), button("Start version 1")!["aria-disabled"]], [undefined, undefined]);
  await press("Start version 1");
  assert.deepEqual(sent, ["start-1", "start-2", "start-2"], "the same values ask after the same start");
  page.leave();
});

test("the notice is told whether “Start another” stands above it, which a refusal takes away again", async () => {
  let isRefused = false;
  const { page, button, press } = startPage(async () => isRefused ? { status: "refused", definition, refusal: null }
    : { status: "started", contentCompared: true, instance: { processInstanceId: "I", definition } });
  const toldOfAnother = () => elementsOf(page.result).find(({ afterwards }) => afterwards !== undefined)!.hasStartAnotherAbove;
  assert.deepEqual([button("Start another"), toldOfAnother()], [undefined, false]);
  await press("Start version 1");
  assert.equal(toldOfAnother(), true);
  isRefused = true;
  await press("Start another");
  assert.deepEqual([button("Start another"), toldOfAnother()], [undefined, false]);
  page.leave();
});

test("a start that is answered after another version was shown leaves its request for the panel that is mounted then", async () => {
  const server = held();
  const { page, button, attempts } = startPage(server.answered);
  await page.settle();
  button("Start version 1")!.onPress!();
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

test("“Start another” takes a second pointer press only half a second after the last, also where a tap comes without a count", async () => {
  const { page, sent, button, press } = startPage();
  await press("Start version 1");
  const click = async (detail: number, timeStamp: number): Promise<void> => {
    button("Start another")!.onClick!({ detail, timeStamp });
    await page.settle();
  };
  await click(1, 10_000);
  await click(1, 10_400);
  assert.equal(sent.length, 2);
  await click(1, 10_600);
  assert.equal(sent.length, 3);
  // A key has no count and waits for nothing.
  await click(0, 10_650);
  assert.equal(sent.length, 4);
  page.leave();
});

test("a quick second click removes no other input, where the row that went has moved it up", async () => {
  const { page } = startPage();
  const rows = (): number => elementsOf(page.result).filter((element) => element["aria-label"]?.startsWith("Remove input") === true).length;
  for (const row of [1, 2]) {
    elementsOf(page.result).find(({ children }) => children === "Add input")!.onPress!();
    await page.settle();
    assert.equal(rows(), row);
  }
  const remove = async (detail: number, timeStamp: number): Promise<void> => {
    const { onClick, onPress } = elementsOf(page.result).find((element) => element["aria-label"] === "Remove input 1")!;
    if (onClick !== undefined) onClick({ detail, timeStamp });
    else onPress!();
    await page.settle();
  };
  await remove(1, performance.now() + 600);
  await remove(2, performance.now() + 600);
  await remove(1, 0);
  assert.equal(rows(), 1);
  assert.ok(elementsOf(page.result).some(({ children }) => children === "The list had just changed, so this click was not taken. Press again."), "the click is told as not taken");
  await remove(1, performance.now() + 600);
  assert.equal(rows(), 0);
  page.leave();
});
