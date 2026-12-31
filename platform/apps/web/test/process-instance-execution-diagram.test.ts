import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";

import type { CurrentCommittedExecution, StateOpenWait } from "@bpmn-lean/platform-contracts";
import { createElement, isValidElement } from "react";
import type { ComponentType, ReactElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { transformWithEsbuild } from "vite";

import { pageOf } from "./hook-page.ts";
import type { WaitNotes } from "../src/instance-waits.tsx";
import { openWaitKey } from "../src/process-instance-position-identity.ts";

const diagramSource = await readFile(
  new URL("../src/process-instance-execution-diagram.tsx", import.meta.url),
  "utf8",
);
const markerCss = await readFile(
  new URL("../src/definition-diagram.module.css", import.meta.url),
  "utf8",
);
const runnableDiagramSource = diagramSource
  .replace(
    'import { DefinitionDiagram } from "./definition-diagram.tsx";',
    `let capturedHighlight;
     function DefinitionDiagram({ highlight }) {
       capturedHighlight = highlight;
       return null;
     }
     export function readCapturedHighlight() {
       return capturedHighlight;
     }`,
  )
  .replace('import { CalledDiagram } from "./called-diagram.tsx";', "export function CalledDiagram() { return null; }")
  .replace(
    'import { BpmnDiagramMarkerKind } from "./bpmn-viewer-contract.ts";',
    'const BpmnDiagramMarkerKind = { Current: "current" };',
  )
  .replace(
    /import \{\s*calledPositions,\s*displayOccurrence,\s*openWaitKey,\s*\} from "\.\/process-instance-position-identity\.ts";/u,
    `import { calledPositions } from ${JSON.stringify(new URL("../src/process-instance-position-identity.ts", import.meta.url).href)};
     const displayOccurrence = (id) => JSON.stringify(id);
     const openWaitKey = (wait) => JSON.stringify(wait);`,
  )
  .replace(
    'import styles from "./process-instance-execution-diagram.module.css";',
    "const styles = new Proxy({}, { get: (_target, key) => String(key) });",
  );
const transformedDiagram = await transformWithEsbuild(
  runnableDiagramSource,
  "process-instance-execution-diagram.tsx",
  { format: "esm", jsx: "automatic", loader: "tsx" },
);
const diagramModule = await import(
  `data:text/javascript;base64,${Buffer.from(transformedDiagram.code
    .replaceAll('"react/jsx-runtime"', JSON.stringify(import.meta.resolve("react/jsx-runtime")))
    .replaceAll('"@bpmn-lean/platform-ui-kit"', JSON.stringify(import.meta.resolve("@bpmn-lean/platform-ui-kit")))
    .replaceAll('"react"', JSON.stringify(import.meta.resolve("react"))))
    .toString("base64")}`
) as Readonly<{
  ProcessInstanceExecutionDiagram: ComponentType<Readonly<{
    api: { getCalledDefinition(): Promise<never>; getPresentation(): Promise<never> };
    current: CurrentCommittedExecution;
    definition: never;
    waitNotes?: WaitNotes;
  }>>;
  CalledDiagram: ComponentType;
  readCapturedHighlight(): Readonly<{
    elementIds: readonly string[];
    markerKind: "current";
  }> | undefined;
}>;

const diagramApi = { async getCalledDefinition(): Promise<never> { throw new Error("unused"); }, async getPresentation(): Promise<never> { throw new Error("unused"); } };
const diagramDefinition = {} as never;

test("open-wait React keys stay collision-free when identity components contain delimiters", () => {
  assert.notEqual(
    openWaitKey(openWait({ processInstanceId: "instance:task", elementId: "child/one" }, "userTask")),
    openWaitKey(openWait({ processInstanceId: "instance", elementId: "task:child/one" }, "userTask")),
  );
  assert.notEqual(
    openWaitKey(openWait({ processInstanceId: "instance", elementId: "Task" }, "userTask")),
    openWaitKey(openWait({ processInstanceId: "instance", elementId: "Task" }, "timer")),
  );
});

test("highlights every open wait of the root instance once, with no token or scope presentation", () => {
  const current = executionCurrent([
    openWait({ processInstanceId: "Instance_Order", elementId: "ServiceTask_ChargeCard" }, "effect"),
    openWait({ processInstanceId: "Instance_Order", elementId: "Task_Review" }, "userTask"),
    openWait({ processInstanceId: "Instance_Order", elementId: "Task_Review" }, "timer"),
  ]);

  const markup = renderToStaticMarkup(createElement(diagramModule.ProcessInstanceExecutionDiagram, {
    api: diagramApi,
    current,
    definition: diagramDefinition,
  }));

  assert.deepEqual(diagramModule.readCapturedHighlight(), {
    elementIds: ["ServiceTask_ChargeCard", "Task_Review"],
    markerKind: "current",
  });
  assert.match(markup, /aria-label="Diagram position guide"/u);
  assert.match(markup, /Open wait/u);
  assert.match(markup, /Task_Review<\/code>, kind <code>timer/u);
  assert.doesNotMatch(markup, /control token|Live scopes/iu);
});

test("puts on each open wait what is noted on it, and below the lists what is noted of the rest", () => {
  const current = executionCurrent([openWait({ processInstanceId: "Instance_Order", elementId: "Remind" }, "timer")]);
  const markup = renderToStaticMarkup(createElement(diagramModule.ProcessInstanceExecutionDiagram, {
    api: diagramApi, current, definition: diagramDefinition, waitNotes: { of: (wait) => `, noted ${wait.id.elementId}`, rest: "1 more" },
  }));
  assert.match(markup, /, noted Remind<\/li>/u);
  assert.ok(markup.indexOf("1 more") > markup.indexOf("Open waits in called instances"), markup);
});

test("says of an instance that stopped that its waits are those of its last state", () => {
  const running = executionCurrent([openWait({ processInstanceId: "Instance_Order", elementId: "Task_Review" }, "userTask")]);
  const markup = (current: CurrentCommittedExecution & Readonly<{ released?: true }>) => renderToStaticMarkup(createElement(diagramModule.ProcessInstanceExecutionDiagram, {
    api: diagramApi, current, definition: diagramDefinition,
  }));
  assert.match(markup({ ...running, stopped: "stoppedByEngine" }), /goes on no more: its open waits are those of its last state/u);
  assert.match(markup({ ...running, released: true }), /The platform follows this Process instance no more: its open waits are those last read\./u);
  assert.doesNotMatch(markup(running), /last state|last read/u);
});

test("marks a wait in a called process of the same file on this diagram, which has its step too", () => {
  const current = executionCurrent([
    openWait({ processInstanceId: "Instance_Order", elementId: "Pack" }, "userTask"),
    { ...openWait({ processInstanceId: "Instance_Called", elementId: "Collect" }, "userTask"), definition: calledDefinition("Payment", null, null) },
  ]);
  const markup = renderToStaticMarkup(createElement(diagramModule.ProcessInstanceExecutionDiagram, { api: diagramApi, current, definition: diagramDefinition }));
  assert.deepEqual(diagramModule.readCapturedHighlight()?.elementIds, ["Pack", "Collect"]);
  assert.doesNotMatch(markup, /<button/u);
});

test("shows a wait in a process of another file in the diagram of that file alone, one file at a time, also under an ID that both files have", () => {
  const [first, newer, credit] = ["a", "b", "c"].map((digit) => digit.repeat(64)) as [string, string, string];
  const at = (own: string, elementId: string, definition: StateOpenWait["definition"]): StateOpenWait => ({ ...openWait({ processInstanceId: own, elementId }, "userTask"), definition });
  const current = executionCurrent([
    at("Instance_Order", "Pack", null),
    at("called-1", "Send", calledDefinition("Payment", 1, first)), at("called-2", "Send", calledDefinition("Payment", 1, first)), at("called-2", "Check", calledDefinition("Payment", 1, first)),
    at("called-3", "Send", calledDefinition("Payment", 2, newer)), at("called-4", "Send", calledDefinition("Credit", 1, credit)),
  ]);
  const props = { api: diagramApi, current, definition: { processId: "Order", version: 3 } as never };
  const markup = renderToStaticMarkup(createElement(diagramModule.ProcessInstanceExecutionDiagram, props)).replaceAll("<!-- -->", "");
  assert.deepEqual(diagramModule.readCapturedHighlight()?.elementIds, ["Pack"], "never the shape that has the same ID here");
  assert.match(markup, /<code>Send<\/code> in the called Process <code>Payment<\/code>, version 2, kind/u);

  const section = pageOf(() => (diagramModule.ProcessInstanceExecutionDiagram as (own: typeof props) => ReactElement)(props));
  const part = elementsOf(section.result).find(({ type }) => typeof type === "function" && type.name === "CalledPositions")!;
  const page = pageOf(() => (part.type as (own: unknown) => ReactElement)(part.props));
  const buttons = () => elementsOf(page.result).filter(({ props: { onPress } }) => onPress !== undefined);
  const labels = () => buttons().map(({ props: { children } }) => (children as readonly unknown[]).flat().map(String).reduce((text, piece) => text + piece));
  const drawn = () => elementsOf(page.result).filter(({ type }) => type === diagramModule.CalledDiagram)
    .map(({ props: { called, highlight, hosting } }) => [called, highlight, hosting]);
  const press = (index: number) => { (buttons()[index]!.props["onPress"] as () => void)(); page.draw(); };
  assert.deepEqual([labels(), drawn()], [["Show the diagram of Payment, version 1", "Show the diagram of Payment, version 2", "Show the diagram of Credit, version 1"], []]);
  press(0);
  assert.deepEqual(drawn(), [[{ processId: "Payment", version: 1, sourceSha256: first }, { elementIds: ["Send", "Check"], markerKind: "current" }, props.definition]]);
  press(2);
  assert.deepEqual(drawn(), [[{ processId: "Credit", version: 1, sourceSha256: credit }, { elementIds: ["Send"], markerKind: "current" }, props.definition]]);
  assert.equal(labels()[2], "Hide the diagram of Credit, version 1");
  press(2);
  assert.deepEqual(drawn(), []);
  page.leave();
  section.leave();
});

test("lists a called-instance open wait without drawing it on this diagram", () => {
  const current = executionCurrent([
    openWait({ processInstanceId: "Instance_Order", elementId: "BoundaryTimer_Fulfilment" }, "timer"),
    {
      ...openWait({ processInstanceId: "Instance_Called", elementId: "CalledTask" }, "userTask"),
      definition: calledDefinition("Fulfilment", 1, "d".repeat(64)),
    },
  ]);

  const markup = renderToStaticMarkup(createElement(diagramModule.ProcessInstanceExecutionDiagram, {
    api: diagramApi,
    current,
    definition: diagramDefinition,
  }));

  assert.deepEqual(diagramModule.readCapturedHighlight(), {
    elementIds: ["BoundaryTimer_Fulfilment"],
    markerKind: "current",
  });
  assert.match(markup, /<code>CalledTask<\/code> in the called Process <code>Fulfilment<\/code>, version 1, kind/u);
  assert.match(markup, /called instance/iu);
});

test("styles only the exact marked BPMN element visual, never descendant elements", () => {
  const markerRules = markerCss.slice(
    markerCss.indexOf(".canvas :global(.djs-shape.bpmn-platform-current"),
    markerCss.indexOf(".canvas :global(.djs-shape.bpmn-platform-incident"),
  );
  assert.match(
    markerRules,
    /\.canvas\s+:global\(\.djs-shape\.bpmn-platform-current > \.djs-visual > :first-child\)/u,
  );
  assert.match(
    markerRules,
    /\.canvas\s+:global\(\.djs-connection\.bpmn-platform-current > \.djs-visual > path\)/u,
  );
  assert.match(
    markerRules,
    /\.canvas\s+:global\(\.djs-connection\.bpmn-platform-current > \.djs-visual > defs > marker > path\)/u,
  );
  assert.doesNotMatch(
    markerRules,
    /:global\(\.bpmn-platform-current\)\s+:global\(\.djs-visual\)/u,
  );
  assert.match(markerRules, /var\(--ui-color-accent\)/u);
  assert.match(markerRules, /var\(--ui-color-accent-soft\)/u);
  assert.doesNotMatch(markerRules, /var\(--ui-color-error\)/u);
  const incidentRules = markerCss.slice(
    markerCss.indexOf(".canvas :global(.djs-shape.bpmn-platform-incident"),
    markerCss.indexOf(".canvas :global(.djs-shape.bpmn-platform-selected"),
  );
  assert.match(incidentRules, /var\(--ui-color-error\)/u);
  assert.doesNotMatch(incidentRules, /fill:\s*var\(--ui-color-error-surface\)/u);
  assert.match(incidentRules, /stroke-width:\s*4px/u);
  const selectedRules = markerCss.slice(
    markerCss.indexOf(".canvas :global(.djs-shape.bpmn-platform-selected"),
    markerCss.indexOf("@container"),
  );
  assert.match(selectedRules, /var\(--ui-color-accent\)/u);
  assert.doesNotMatch(selectedRules, /fill: var\(--ui-color-accent-soft\)/u);
});

type Drawn = ReactElement<Readonly<Record<string, unknown>>>;

/** Every element in what a component drew, itself included. */
function elementsOf(node: unknown): readonly Drawn[] {
  if (Array.isArray(node)) return node.flatMap(elementsOf);
  if (!isValidElement(node)) return [];
  const element = node as Drawn;
  return [element, ...elementsOf(element.props["children"])];
}

const calledDefinition = (key: string, version: number | null, sourceSha256: string | null) =>
  ({ key, version, versionTag: null, deployment: 1, tenant: null, sourceSha256 });

function openWait(
  { processInstanceId, elementId }: Readonly<{ processInstanceId: string; elementId: string }>,
  kind: string,
): StateOpenWait {
  return {
    id: { processInstanceId, elementId, activation: 1 },
    definition: null,
    input: kind === "userTask" ? "command" : null,
    detail: { kind },
  };
}

function executionCurrent(openWaits: readonly StateOpenWait[]): CurrentCommittedExecution {
  return {
    revision: 3,
    state: {
      kind: "state",
      instanceId: "Instance_Order",
      status: "running",
      logicalTimeMs: 0,
      variables: [],
      scopes: [],
      openWaits: [...openWaits],
    },
  };
}
