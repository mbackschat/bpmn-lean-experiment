import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { PublicApiErrorCode } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { transformWithEsbuild } from "vite";

import { DefinitionApiError } from "../src/definitions-api.ts";

const diagramSource = await readFile(
  new URL("../src/definition-diagram.tsx", import.meta.url),
  "utf8",
);
const failureSource = await readFile(new URL("../src/diagram-failure.tsx", import.meta.url), "utf8");
const { code } = await transformWithEsbuild(failureSource, "diagram-failure.tsx", { format: "esm", jsx: "automatic", loader: "tsx" });
const runnable = code.replace('"react/jsx-runtime"', JSON.stringify(import.meta.resolve("react/jsx-runtime")))
  .replace('"./definitions-api.ts"', JSON.stringify(new URL("../src/definitions-api.ts", import.meta.url).href))
  .replace('"@bpmn-lean/platform-contracts"', JSON.stringify(import.meta.resolve("@bpmn-lean/platform-contracts")))
  .replace(/import styles from [^;]+;/u, "const styles = {};");
const { DiagramFailure } = await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Readonly<{ DiagramFailure: ComponentType<Readonly<{ error: unknown }>> }>;

test("a file without a diagram is told in the platform's words and is no alert, which a failure is", () => {
  const told = (error: unknown) => renderToStaticMarkup(createElement(DiagramFailure, { error })).replaceAll("<!-- -->", "");
  assert.equal(told(new DefinitionApiError(404, PublicApiErrorCode.NoDiagram, "The file has no drawing.")), '<p role="status">The file has no drawing.</p>');
  assert.equal(told(new DefinitionApiError(500, PublicApiErrorCode.InternalFailure, "It failed.")), '<p role="alert">Diagram view is unavailable: It failed.</p>');
  assert.equal(told(new TypeError("Failed to fetch")), '<p role="alert">Diagram view is unavailable: Failed to fetch</p>');
});

test("a diagram that failed can be drawn anew, and a file without one offers no other try", () => {
  assert.match(diagramSource, /key=\{`[^`]*:\$\{attempt\}`\}/u);
  assert.match(diagramSource, /renderError === null \|\| hasNoDiagram\(renderError\) \? null : <Button [^>]*onPress=\{onTryAgain\}>Try again<\/Button>/u);
});

const workInboxSource = await readFile(
  new URL("../src/work-inbox-panel.tsx", import.meta.url),
  "utf8",
);
const workDetailSource = await readFile(
  new URL("../src/work-task-detail-workspace.tsx", import.meta.url),
  "utf8",
);

test("definition diagrams fetch resolved presentation instead of admitted source", () => {
  assert.match(diagramSource, /api\.getPresentation\(drawn\)/u);
  assert.doesNotMatch(diagramSource, /api\.getSource\(definition\)/u);
  assert.match(diagramSource, /Source layout/u);
  assert.match(diagramSource, /Generated layout/u);
  assert.match(diagramSource, /Download diagrammed BPMN/u);
  assert.match(diagramSource, /Derived presentation copy, not admitted source/u);
  assert.match(diagramSource, />Process diagram<\/p>/u);
  assert.match(diagramSource, /BPMN process ID: \{definition\.processId\}/u);
  assert.doesNotMatch(diagramSource, /Resolved BPMN presentation/u);
  assert.match(
    diagramSource,
    /downloadDefinitionPresentation\(presentation\)/u,
  );
  assert.match(diagramSource, /highlight\?: DefinitionDiagramHighlight/u);
  assert.match(diagramSource, /viewer\.current\.highlight\(highlightedElementId, markerKind\)/u);
  assert.match(diagramSource, /viewer\.current\.highlightMany\(\s*highlightedElementIds,\s*markerKind/u);
  assert.match(diagramSource, /highlighting \$\{highlight\.elementId\}/u);
});

test("Work keeps a presentation-only definition dependency", () => {
  assert.match(
    workInboxSource,
    /Pick<DefinitionApiClient,\s*"getPresentation">/u,
  );
  assert.match(
    workDetailSource,
    /Pick<DefinitionApiClient,\s*"getPresentation">/u,
  );
  assert.doesNotMatch(workInboxSource, /Pick<DefinitionApiClient,\s*"getSource">/u);
  assert.doesNotMatch(workDetailSource, /Pick<DefinitionApiClient,\s*"getSource">/u);
  assert.match(
    workDetailSource,
    /task\.task\.id\.processInstanceId ===\s*task\.hostingInstance\.processInstanceId/u,
  );
  assert.match(
    workDetailSource,
    /elementId: task\.task\.id\.elementId,\s*markerKind: BpmnDiagramMarkerKind\.Selected/u,
  );
  assert.match(workDetailSource, /called Process whose exact diagram binding is not published/u);
});
