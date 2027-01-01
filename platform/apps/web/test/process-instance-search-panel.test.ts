import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { transformWithEsbuild } from "vite";
import type { ListedInstanceBusinessKeys, PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import type {
  ProcessInstanceSearchPanelProps,
} from "../src/process-instance-search-panel.tsx";
import type {
  ProcessInstanceSearchApi,
} from "../src/process-instance-search-api.ts";

const panelSource = await readFile(
  new URL("../src/process-instance-search-panel.tsx", import.meta.url),
  "utf8",
);
const transformedPanel = await transformWithEsbuild(
  panelSource,
  "process-instance-search-panel.tsx",
  { format: "esm", jsx: "automatic", loader: "tsx" },
);
const runnablePanel = transformedPanel.code
  .replace(
    /import \{\s*ProcessExecutionDetailLoadKind,[\s\S]*?\} from "\.\/process-instance-execution-detail\.tsx";/u,
    `const ProcessExecutionDetailLoadKind = { Failed: "failed" };
     class ProcessExecutionDetailLoader {
       clear(_api, publish) { publish(null); }
       invalidate() {}
       async load() {}
     }
     function ProcessInstanceExecutionDetailBoundary() { return null; }`,
  )
  .replace(
    /import styles from "\.\/process-instance-search-panel\.module\.css";/u,
    "const styles = new Proxy({}, { get: (_target, key) => String(key) });",
  )
  .replaceAll(
    '"react/jsx-runtime"',
    JSON.stringify(import.meta.resolve("react/jsx-runtime")),
  )
  .replaceAll(
    '"@bpmn-lean/platform-ui-kit"',
    JSON.stringify(import.meta.resolve("@bpmn-lean/platform-ui-kit")),
  )
  .replaceAll('"react"', JSON.stringify(import.meta.resolve("react")))
  .replaceAll('"./process-showcase-catalog.ts"', JSON.stringify(new URL("../src/process-showcase-catalog.ts", import.meta.url).href))
  .replaceAll('"./business-key-search.ts"', JSON.stringify(new URL("../src/business-key-search.ts", import.meta.url).href))
  .replaceAll('"./instance-starter.ts"', JSON.stringify(new URL("../src/instance-starter.ts", import.meta.url).href))
  .replaceAll('"./why-missing.ts"', JSON.stringify(new URL("../src/why-missing.ts", import.meta.url).href))
  .replaceAll('"./refused-reading.ts"', JSON.stringify(new URL("../src/refused-reading.ts", import.meta.url).href))
  .replaceAll('"@bpmn-lean/platform-contracts"', JSON.stringify(import.meta.resolve("@bpmn-lean/platform-contracts")))
  .replaceAll('"./process-stop-label.ts"', JSON.stringify(new URL("../src/process-stop-label.ts", import.meta.url).href))
  .replaceAll('"./read-again.ts"', JSON.stringify(new URL("../src/read-again.ts", import.meta.url).href))
  .replaceAll('"./latest-request.ts"', JSON.stringify(new URL("../src/latest-request.ts", import.meta.url).href));
const panelModule = await import(
  `data:text/javascript;base64,${Buffer.from(runnablePanel).toString("base64")}`
) as Readonly<{
  ProcessInstanceSearchPanel: ComponentType<ProcessInstanceSearchPanelProps>;
  UnnamedInstances: ComponentType<Readonly<{ unnamed: number; hasMore: boolean; isFiltered: boolean }>>;
  NothingFound: ComponentType<Readonly<{ request: Readonly<{ processId?: string; businessKey?: string }> }>>;
  ProcessInstanceSearchTable: ComponentType<Readonly<{
    instances: ReadonlyArray<PublicProcessInstanceIdentity>;
    takenUp?: ReadonlySet<string>;
    released?: ReadonlyMap<string, object>;
    keys?: ReadonlyMap<string, ListedInstanceBusinessKeys>;
    starters?: ReadonlyMap<string, string | null | undefined>;
    onOpen?: (instance: PublicProcessInstanceIdentity, row: HTMLButtonElement) => void;
    registerRow?: (processInstanceId: string, row: HTMLButtonElement | null) => void;
  }>>;
  processInstanceSearchRequest(fields: Readonly<{
    processInstanceId: string;
    processId: string;
    version: string;
    sourceSha256: string;
    businessKey?: string;
  }>): unknown;
}>;
const {
  NothingFound,
  UnnamedInstances,
  ProcessInstanceSearchPanel,
  ProcessInstanceSearchTable,
  processInstanceSearchRequest,
} = panelModule;

const instance = {
  processInstanceId: "instance-42",
  definition: {
    processId: "Process_Order",
    version: 3,
    source: {
      kind: "bpmnSource",
      id: "orders.bpmn",
      sha256: "d".repeat(64),
      byteLength: 4096,
      declaredEncoding: "UTF-8",
      decodedAs: "UTF-8",
    },
    semanticProfile: "cib-seven-2.2.0:message-start",
    sourceOverlay: null,
    startCapabilities: {
      messageStarts: [],
      timerStarts: [],
    },
  },
  workflowId: "private-workflow",
  status: "running",
  startedAt: "2026-08-12T12:00:00.000Z",
  ordinal: 42,
} as unknown as PublicProcessInstanceIdentity;

const inertApi: ProcessInstanceSearchApi = {
  async search() {
    return { instances: [], takenUp: [], released: [], nextCursor: null };
  },
  async loadMore() {
    return { instances: [], takenUp: [], released: [], nextCursor: null };
  },
};
const inertExecutionApi = {
  async getComplete() { throw new Error("unused"); },
  async getExport() { throw new Error("unused"); },
  invalidate() {},
};
const inertOperatorAuditApi = {
  async get() { throw new Error("unused"); },
};
const inertDefinitionApi = {
  async getCalledDefinition() { throw new Error("unused"); },
  async getPresentation() { throw new Error("unused"); },
};

test("renders one global confirmed-start search form with only exact filters", () => {
  const html = renderToStaticMarkup(createElement(ProcessInstanceSearchPanel, {
    api: inertApi,
    definitionApi: inertDefinitionApi,
    executionApi: inertExecutionApi,
    incidentApi: { async submitAction() { throw new Error("unused"); }, async listFailingInstances() { throw new Error("unused"); }, async getInstanceWaitingSteps() { throw new Error("unused"); } },
    operatorAuditApi: inertOperatorAuditApi,
    isActive: true,
  }));

  assert.match(html, /Process instances/u);
  assert.match(html, /name="processInstanceId"/u);
  assert.match(html, /name="processId"/u);
  assert.match(html, /type="number"[^>]*min="1"[^>]*name="version"/u);
  assert.match(html, /name="sourceSha256"/u);
  assert.match(html, />Search</u);
  assert.doesNotMatch(html, /business ?key/iu, "nobody sees the field before an answer says that they may");
  assert.doesNotMatch(html, /status|timestamp|origin|workflow|history|task queue|ordinal/iu);
});

test("uses a fixed internal page size while preserving every supplied exact filter", () => {
  assert.deepEqual(processInstanceSearchRequest({
    processInstanceId: "instance-42",
    processId: "Process_Order",
    version: "3",
    sourceSha256: "d".repeat(64),
  }), {
    limit: 2,
    processInstanceId: "instance-42",
    processId: "Process_Order",
    version: 3,
    sourceSha256: "d".repeat(64),
  });
  assert.deepEqual(processInstanceSearchRequest({
    processInstanceId: "",
    processId: "",
    version: "",
    sourceSha256: "",
  }), { limit: 2 });
  assert.deepEqual(processInstanceSearchRequest({ processInstanceId: "", processId: "", version: "", sourceSha256: "", businessKey: " 4711 " }), { limit: 2, businessKey: "4711" });
});

test("renders a summary with optional technical details and no host metadata", () => {
  const html = renderToStaticMarkup(createElement(ProcessInstanceSearchTable, {
    instances: [instance],
  }));

  assert.match(html, /<table[^>]*aria-label="Process instances"/u);
  assert.match(html, /<thead/u);
  assert.match(html, /<tbody/u);
  assert.match(html, /instance-42/u);
  assert.match(html, /Process_Order/u);
  assert.match(html, />3</u);
  assert.match(html, /aria-expanded="false"/u);
  assert.doesNotMatch(html, /orders\.bpmn|d{64}|cib-seven-2\.2\.0:message-start/u);
  assert.doesNotMatch(html, /private-workflow|running|2026-08-12|ordinal/iu);
});

test("renders each distinct returned identity in one row and its exact detail control", () => {
  const second = {
    ...instance,
    processInstanceId: "instance-41",
  };
  const html = renderToStaticMarkup(createElement(ProcessInstanceSearchTable, {
    instances: [instance, second],
  }));

  assert.equal((html.match(/<tr/gu) ?? []).length, 3);
  assert.equal((html.match(/aria-label="View details instance-4[12]"/gu) ?? []).length, 2);
});

test("tells an instance that was found in the engine from one that was started here", () => {
  const html = renderToStaticMarkup(createElement(ProcessInstanceSearchTable, {
    instances: [instance, { ...instance, processInstanceId: "instance-41" }], takenUp: new Set(["instance-41"]),
  }));
  assert.match(html, /<code>instance-41<\/code><p>Found in the engine<\/p>/u);
  assert.equal(html.match(/Found in the engine/gu)?.length, 1);
});

test("marks an instance that an operator released", () => {
  const html = renderToStaticMarkup(createElement(ProcessInstanceSearchTable, {
    instances: [instance, { ...instance, processInstanceId: "instance-41" }], released: new Map([["instance-41", {}]]),
  }));
  assert.match(html, /<code>instance-41<\/code><p>Unknown to Temporal, released<\/p>/u);
  assert.equal(html.match(/Unknown to Temporal/gu)?.length, 1);
});

test("shows the business keys of an instance beneath its ID, and none for one without", () => {
  const html = renderToStaticMarkup(createElement(ProcessInstanceSearchTable, {
    instances: [instance, { ...instance, processInstanceId: "instance-41" }],
    keys: new Map([["instance-41", { processInstanceId: "instance-41", businessKey: "4711", called: { processId: "Items", businessKey: "4711-2" } }]]),
  }));
  assert.match(html, /<code>instance-41<\/code><p[^>]*>Business key · 4711<\/p><p[^>]*>Matched in called process · Items · 4711-2<\/p>/u);
  assert.equal(html.match(/Business key/gu)?.length, 1);
});

test("says who started an instance, that nobody did, or that it is not known, and nothing to who may not see it", () => {
  const ids = ["by-anna", "by-a-date", "earlier", "hidden"];
  const html = renderToStaticMarkup(createElement(ProcessInstanceSearchTable, {
    instances: ids.map((processInstanceId) => ({ ...instance, processInstanceId })),
    starters: new Map<string, string | null | undefined>([["by-anna", "anna"], ["by-a-date", null], ["earlier", undefined]]),
  }));
  assert.match(html, /<code>by-anna<\/code><p[^>]*>Started by · anna<\/p>/u);
  assert.match(html, /<code>by-a-date<\/code><p[^>]*>Begun by a date, a Timer, a Signal or a Message<\/p>/u);
  assert.match(html, /<code>earlier<\/code><p[^>]*>Who started it is not known<\/p>/u);
  assert.doesNotMatch(html, /<code>hidden<\/code><p/u);
});

test("an empty answer to a search by a key gives the reasons below a heading, and one to other filters none", () => {
  const shown = (request: Readonly<{ processId?: string; businessKey?: string }>) => renderToStaticMarkup(createElement(NothingFound, { request }));
  assert.match(shown({ businessKey: "4711", processId: "Items" }),
    /<p>No matches found for this business key and the other filters\.<\/p><p>Process ID applies [^<]*<\/p><div><h3>Why a match might be missing<\/h3><ul><li>/u);
  assert.doesNotMatch(shown({ processId: "Items" }), /<h3>|<li>/u);
});

test("says how many instances the list lacks because the platform cannot read their record, and then never that nothing matches", () => {
  const shown = (unnamed: number, hasMore = false, isFiltered = false) => renderToStaticMarkup(createElement(UnnamedInstances, { unnamed, hasMore, isFiltered }));
  assert.equal(shown(0), "");
  assert.match(shown(1), /1 Process instance is missing here, because the platform cannot read its record\./u);
  assert.match(shown(2), /2 Process instances are missing here, because the platform cannot read their records\./u);
  assert.doesNotMatch(shown(2), /so far/u);
  assert.match(shown(2, true), /So far, 2 Process instances/u);
  assert.match(shown(1, false, true), /1 Process instance may be missing here, because the platform cannot read its record\./u);
});

test("makes each exact public identity an instance-detail selection", () => {
  const html = renderToStaticMarkup(createElement(ProcessInstanceSearchTable, {
    instances: [instance],
    onOpen: () => undefined,
  }));

  assert.match(html, /View details instance-42/u);
  assert.match(html, /<button/u);
});

test("keeps every instance-card value labelled when table headings are hidden", () => {
  const html = renderToStaticMarkup(createElement(ProcessInstanceSearchTable, {
    instances: [instance, { ...instance, processInstanceId: "instance-41" }],
  }));
  for (const label of ["Process", "Instance ID", "Definition version", "Technical details", "Action"]) {
    assert.equal(html.split(`data-label="${label}"`).length - 1, 2, label);
  }
  assert.match(html, /Show.*Technical details/u);
});
