import assert from "node:assert/strict";
import { mkdtemp, mkdir, readFile, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import test from "node:test";

import { assessTemporalPackageBoundary } from "./temporal-package-boundary.ts";

const repositoryRoot = path.resolve(import.meta.dirname, "..");
const fixtureSdkVersion = "9.9.9-fixture";

test("keeps the Temporal host's execution environments and Product 2 inside their boundaries", async () => {
  assert.deepEqual(await assessTemporalPackageBoundary(repositoryRoot), []);
});

test("reports an absent host package and absent environment entries", async () => {
  const root = await mkdtemp(path.join(tmpdir(), "temporal-package-boundary-"));
  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/effect-handlers/package.json: required package manifest is missing",
    "packages/effect-handlers/src/index.ts: handler package entry is missing",
    "packages/effect-handlers/src/temporal.ts: handler package entry is missing",
    "packages/temporal-host/package.json: required package manifest is missing",
    "packages/temporal-host/src/admission-service.ts: admission entry or module is missing",
    "packages/temporal-host/src/client.ts: client entry or module is missing",
    "packages/temporal-host/src/handler-contract.ts: handler-contract entry or module is missing",
    "packages/temporal-host/src/handler-worker.ts: handler-worker entry or module is missing",
    "packages/temporal-host/src/host.ts: host entry or module is missing",
    "packages/temporal-host/src/memory-host.ts: memory-host entry or module is missing",
    "packages/temporal-host/src/process-port.ts: process-port entry or module is missing",
    "packages/temporal-host/src/script-process.ts: script entry or module is missing",
    "packages/temporal-host/src/worker.ts: worker entry or module is missing",
    "packages/temporal-host/src/workflows.ts: workflow entry or module is missing",
  ]);
});

test("accepts the minimal valid host", async () => {
  assert.deepEqual(await assessTemporalPackageBoundary(await createValidHostFixture()), []);
});

test("rejects reading a paged host Query by name outside the host package", async () => {
  const root = await createValidHostFixture();
  await writeSource(root, "src/protocol.ts", 'export const observationQuery = defineQuery<TextPage, [from: number]>("observation");\n');
  const reader = path.join(root, "showcase/demo/test/support.ts");
  await mkdir(path.dirname(reader), { recursive: true });
  await writeFile(reader, [
    'import type { Client } from "@temporalio/client";',
    'const observationQueryName = "observation";',
    'export const read = (handle: ReturnType<Client["workflow"]["getHandle"]>) => handle.query<unknown>(observationQueryName);',
  ].join("\n"));
  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "showcase/demo/test/support.ts: queries the paged host Query observation by name; read through @bpmn-lean/temporal-host/client",
  ]);
  await writeFile(reader, [
    'import { observationOf } from "@bpmn-lean/temporal-host/client";',
    'import type { Client } from "@temporalio/client";',
    'export const read = (handle: ReturnType<Client["workflow"]["getHandle"]>) => observationOf(handle);',
  ].join("\n"));
  assert.deepEqual(await assessTemporalPackageBoundary(root), []);
});

test("rejects unreviewed SDK and workspace dependencies of the host", async () => {
  const root = await createValidHostFixture();
  await writeManifest(path.join(root, "packages/temporal-host/package.json"), {
    name: "@bpmn-lean/temporal-host",
    dependencies: {
      "@bpmn-lean/kernel": "^0.1.0",
      "@bpmn-lean/platform-server": "workspace:*",
      "@temporalio/client": fixtureSdkVersion,
      "@temporalio/interceptors-opentelemetry": fixtureSdkVersion,
    },
  });

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/temporal-host/package.json: @bpmn-lean/kernel must be an exact workspace dependency",
    "packages/temporal-host/package.json: forbidden Temporal SDK dependency @temporalio/interceptors-opentelemetry",
    "packages/temporal-host/package.json: forbidden workspace dependency @bpmn-lean/platform-server",
    "packages/temporal-host/package.json: package must remain private before release packaging exists",
  ]);
});

test("follows relative imports to a Workflow-reachable Node built-in or non-Workflow SDK", async () => {
  const root = await createValidHostFixture();
  await writeSource(root, "src/workflows.ts", 'import { run } from "./workflow-host.js";\n');
  await writeSource(root, "src/workflow-host.ts", [
    'import { proxyActivities } from "@temporalio/workflow";',
    'import { createHash } from "node:crypto";',
    'import { Context } from "@temporalio/activity";',
  ].join("\n"));

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/temporal-host/src/workflow-host.ts: workflow-reachable Node built-in node:crypto",
    "packages/temporal-host/src/workflow-host.ts: workflow-reachable Temporal SDK @temporalio/activity",
  ]);
});

test("rejects test-server reachability from the production client and the engine host", async () => {
  const root = await createValidHostFixture();
  await writeSource(root, "src/client.ts", 'import { Client } from "@temporalio/client";\nimport "./shared.js";\n');
  await writeSource(root, "src/host.ts", 'import "./shared.js";\n');
  await writeSource(root, "src/shared.ts", 'import { TestWorkflowEnvironment } from "@temporalio/testing";\n');

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/temporal-host/src/shared.ts: client-reachable Temporal SDK @temporalio/testing",
    "packages/temporal-host/src/shared.ts: host-reachable Temporal SDK @temporalio/testing",
  ]);
});

test("keeps the ports and the memory host off the Temporal SDK, its types included", async () => {
  const root = await createValidHostFixture();
  await writeSource(root, "src/process-port.ts", 'import type { Steps } from "./steps.js";\n');
  await writeSource(root, "src/memory-host.ts", 'import type { Steps } from "./steps.js";\n');
  await writeSource(root, "src/steps.ts", 'import type { Client } from "@temporalio/client";\n');

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/temporal-host/src/steps.ts: memory-host-reachable Temporal SDK @temporalio/client",
    "packages/temporal-host/src/steps.ts: process-port-reachable Temporal SDK @temporalio/client",
  ]);
});

test("keeps a Workflow off the admission service", async () => {
  const root = await createValidHostFixture();
  await writeSource(root, "src/workflows.ts", 'import "./admission-service.js";\n');

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/temporal-host/src/admission-service.ts: workflow-reachable Node built-in node:worker_threads",
  ]);
});

test("keeps the process of Scripts off the Temporal SDK", async () => {
  const root = await createValidHostFixture();
  await writeSource(root, "src/script-process.ts", 'import "./script-handler.js";\n');
  await writeSource(root, "src/script-handler.ts", 'import vm from "node:vm";\nimport { ApplicationFailure } from "@temporalio/activity";\n');

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/temporal-host/src/script-handler.ts: script-reachable Temporal SDK @temporalio/activity",
  ]);
});

test("keeps Product 2 off the Temporal SDK and the host package", async () => {
  const root = await createValidHostFixture();
  await writeManifest(path.join(root, "platform/foundation/engine-gateway/package.json"), {
    name: "@example/engine-gateway",
    private: true,
    dependencies: { "@bpmn-lean/engine-api": "workspace:*", "@bpmn-lean/temporal-host": "workspace:*" },
    devDependencies: { "@temporalio/testing": fixtureSdkVersion },
  });
  await mkdir(path.join(root, "platform/apps/server/src"), { recursive: true });
  await writeFile(path.join(root, "platform/apps/server/src/direct.ts"), [
    'import { Client } from "@temporalio/client";',
    'import { createProcessHost } from "@bpmn-lean/temporal-host/host";',
    'import type { EngineHost } from "@bpmn-lean/engine-api";',
  ].join("\n"));

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "platform/apps/server/src/direct.ts: forbidden Product 2 Temporal import @bpmn-lean/temporal-host/host",
    "platform/apps/server/src/direct.ts: forbidden Product 2 Temporal import @temporalio/client",
    "platform/foundation/engine-gateway/package.json: forbidden Product 2 Temporal dependency @bpmn-lean/temporal-host",
    "platform/foundation/engine-gateway/package.json: forbidden Product 2 Temporal dependency @temporalio/testing",
  ]);
});

test("keeps the handler contract off Temporal, Node and the engine, and a handlers' Worker off the engine's Workflows and client", async () => {
  const root = await createValidHostFixture();
  await writeSource(root, "src/handler-contract.ts", 'export type { EffectResult } from "./port.js";\n');
  await writeSource(root, "src/port.ts", [
    'import type { Context } from "@temporalio/activity";',
    'import { createHash } from "node:crypto";',
    'import type { State } from "@bpmn-lean/kernel";',
  ].join("\n"));
  await writeSource(root, "src/handler-worker.ts", 'import { serve } from "./serve.js";\n');
  await writeSource(root, "src/serve.ts", [
    'import { Context } from "@temporalio/activity";',
    'import { decode } from "@bpmn-lean/kernel";',
    'import { Client } from "@temporalio/client";',
    'import { sleep } from "@temporalio/workflow";',
  ].join("\n"));

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/temporal-host/src/port.ts: handler-contract-reachable Node built-in node:crypto",
    "packages/temporal-host/src/port.ts: handler-contract-reachable Temporal SDK @temporalio/activity",
    "packages/temporal-host/src/port.ts: handler-contract-reachable workspace package @bpmn-lean/kernel",
    "packages/temporal-host/src/serve.ts: handler-worker-reachable Temporal SDK @temporalio/client",
    "packages/temporal-host/src/serve.ts: handler-worker-reachable Temporal SDK @temporalio/workflow",
  ]);
});

test("keeps the handler package unpublished, at its two entries and with the host as its one dependency", async () => {
  const root = await createValidHostFixture();
  await writeManifest(path.join(root, "packages/effect-handlers/package.json"), {
    name: "@bpmn-lean/effect-handlers",
    exports: { ".": "./dist/index.js", "./internal": "./dist/internal.js", "./temporal": "./dist/temporal.js" },
    dependencies: { "@bpmn-lean/kernel": "workspace:*", "@bpmn-lean/temporal-host": "^0.1.0" },
    peerDependencies: { "@temporalio/activity": fixtureSdkVersion },
  });
  await writeIn(root, "packages/effect-handlers/src/index.ts", 'export { createHandlerWorker } from "@bpmn-lean/temporal-host/handler-worker";\n');
  await writeIn(root, "packages/effect-handlers/src/temporal.ts", 'export * from "./internal.js";\n');
  await writeIn(root, "packages/effect-handlers/src/internal.ts", "export const internal = 1;\n");

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/effect-handlers/package.json: must depend on @bpmn-lean/temporal-host as workspace:* and on nothing else",
    "packages/effect-handlers/package.json: must export . and ./temporal and nothing else",
    "packages/effect-handlers/package.json: package must remain private while the form of a handler's request is open",
    "packages/effect-handlers/src/index.ts: may re-export from @bpmn-lean/temporal-host/handlers alone, not @bpmn-lean/temporal-host/handler-worker",
    "packages/effect-handlers/src/internal.ts: the package has code of its own beside its two entries",
    "packages/effect-handlers/src/temporal.ts: may re-export from @bpmn-lean/temporal-host/handler-worker alone, not ./internal.js",
  ]);
});

test("keeps the host from depending on the handler package in turn", async () => {
  const root = await createValidHostFixture();
  await writeSource(root, "src/unreached.ts", 'import { handlerErrorBudget } from "@bpmn-lean/effect-handlers";\n');
  const manifestPath = path.join(root, "packages/temporal-host/package.json");
  const manifest = JSON.parse(await readFile(manifestPath, "utf8")) as { dependencies: Record<string, string> };
  await writeManifest(manifestPath, { ...manifest, devDependencies: { "@bpmn-lean/effect-handlers": "workspace:*" } });

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/temporal-host/package.json: must not depend on @bpmn-lean/effect-handlers, which depends on it",
    "packages/temporal-host/src/unreached.ts: must not import @bpmn-lean/effect-handlers, which depends on it",
  ]);
});

test("keeps code out of the handler package's entries, and each entry at its own module", async () => {
  const root = await createValidHostFixture();
  await writeIn(root, "packages/effect-handlers/src/index.ts", [
    "/** export const inAComment = 1; */",
    'export { handlerErrorBudget } from "@bpmn-lean/temporal-host/handlers";',
    "export const budgetOf = (): number => 5;",
  ].join("\n"));
  await writeIn(root, "packages/effect-handlers/src/temporal.ts", [
    "// Two doors: export * would do as well.",
    'export {\n  createHandlerWorker,\n  type HandlerWorker,\n} from "@bpmn-lean/temporal-host/handler-worker";',
    'export type * from "@bpmn-lean/temporal-host/handler-worker";',
  ].join("\n"));
  const handlerManifest = path.join(root, "packages/effect-handlers/package.json");
  await writeManifest(handlerManifest, { ...JSON.parse(await readFile(handlerManifest, "utf8")) as object,
    exports: { ".": { types: "./dist/index.d.ts", import: "./dist/temporal.js" }, "./temporal": "./dist/temporal.js" } });
  const hostManifest = path.join(root, "packages/temporal-host/package.json");
  const host = JSON.parse(await readFile(hostManifest, "utf8")) as { exports: object };
  await writeManifest(hostManifest, { ...host, exports: { ...host.exports, "./handlers": "./dist/worker.js" } });

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/effect-handlers/package.json: . must point to dist/index, not ./dist/temporal.js",
    "packages/effect-handlers/src/index.ts: holds code of its own beside what it passes on",
    "packages/temporal-host/package.json: ./handlers must point to dist/handler-contract, not ./dist/worker.js",
  ]);
});

test("keeps handler code to the handler package: nothing else of the engine and no file outside its own package", async () => {
  const root = await createValidHostFixture();
  await writeManifest(path.join(root, "examples/effect-worker/package.json"), {
    name: "@example/effect-worker",
    dependencies: { "@bpmn-lean/effect-handlers": "workspace:*", "@bpmn-lean/temporal-host": "workspace:*" },
    devDependencies: { "@bpmn-lean/kernel": "workspace:*" },
  });
  await writeIn(root, "examples/effect-worker/src/main.ts", [
    'import type { EffectHandler } from "@bpmn-lean/effect-handlers";',
    'import { createHandlerWorker } from "@bpmn-lean/effect-handlers/temporal";',
    'import { handlers } from "./handlers/all.ts";',
    'const { Context } = await import("@bpmn-lean/temporal-host/worker");',
  ].join("\n"));
  await writeIn(root, "examples/effect-worker/src/handlers/all.ts", [
    'import { shared } from "../shared.ts";',
    'import { canonicalJson } from "../../../../packages/temporal-host/src/canonical-json.ts";',
    'import { Context } from "@temporalio/activity";',
  ].join("\n"));

  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "examples/effect-worker/package.json: handler code may depend on @bpmn-lean/effect-handlers alone, not @bpmn-lean/kernel",
    "examples/effect-worker/package.json: handler code may depend on @bpmn-lean/effect-handlers alone, not @bpmn-lean/temporal-host",
    "examples/effect-worker/src/handlers/all.ts: handler code reaches outside its package: ../../../../packages/temporal-host/src/canonical-json.ts",
    "examples/effect-worker/src/main.ts: handler code may import @bpmn-lean/effect-handlers alone, not @bpmn-lean/temporal-host/worker",
  ]);
});

test("lets one module open each kind of connection, so that no process goes past the settings of a secured one", async () => {
  const root = await createValidHostFixture();
  await writeSource(root, "src/host-runtime.ts", 'import { Client, Connection } from "@temporalio/client";\n');
  await writeSource(root, "src/worker-connection.ts", 'import { NativeConnection } from "@temporalio/worker";\n');
  await writeSource(root, "src/sdk-worker.ts", 'import { Worker, type NativeConnection } from "@temporalio/worker";\nimport type { Connection } from "@temporalio/client";\n');
  await writeSource(root, "test/own.ts", 'import { NativeConnection } from "@temporalio/worker";\n');
  assert.deepEqual(await assessTemporalPackageBoundary(root), []);

  await writeSource(root, "src/worker-connection.ts", 'import { NativeConnection } from "@temporalio/worker";\nimport { Connection } from "@temporalio/client";\n');
  await writeSource(root, "src/worker.ts", 'import {\n  Worker, // NativeConnection\n  NativeConnection as Native,\n} from "@temporalio/worker";\n');
  await writeSource(root, "src/all.ts", 'export { Connection } from \'@temporalio/client\';\n');
  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/temporal-host/src/all.ts: only packages/temporal-host/src/host-runtime.ts opens a Connection",
    "packages/temporal-host/src/worker-connection.ts: only packages/temporal-host/src/host-runtime.ts opens a Connection",
    "packages/temporal-host/src/worker.ts: only packages/temporal-host/src/worker-connection.ts opens a NativeConnection",
  ]);
});

test("refuses an import of a whole SDK package, which hides whether it opens a connection", async () => {
  const root = await createValidHostFixture();
  for (const [name, source] of [
    ["star", 'import * as sdk from "@temporalio/worker";'], ["default", 'import sdk from "@temporalio/client";'],
    ["both", "import sdk, { type Client } from '@temporalio/client';"], ["later", 'const { NativeConnection } = await import("@temporalio/worker");'],
    ["pass", 'export * from "@temporalio/client";'],
  ] as const) await writeSource(root, `src/${name}.ts`, `${source}\n`);
  assert.deepEqual(await assessTemporalPackageBoundary(root), ["both", "default", "later", "pass", "star"].map((name) =>
    `packages/temporal-host/src/${name}.ts: must import @temporalio/${name === "later" || name === "star" ? "worker" : "client"} by the names it uses`));
});

test("refuses a Worker and a client without a connection, for which the SDK opens one to this computer in the clear", async () => {
  const root = await createValidHostFixture();
  await writeSource(root, "src/sdk-worker.ts", 'import { Worker } from "@temporalio/worker";\nclass Own extends Worker {}\nexport const open = (options) => Own.create(options);\n');
  await writeSource(root, "src/client.ts", 'import { Client } from "@temporalio/client";\nnew Client({ connection, namespace });\nnew Client({\n  ...options, connection: other,\n});\n');
  await writeSource(root, "src/own.ts", 'import { ScheduleClient } from "./client.js";\nnew ScheduleClient(client);\n');
  assert.deepEqual(await assessTemporalPackageBoundary(root), []);

  await writeSource(root, "src/other.ts", 'import { Client, WorkflowClient } from "@temporalio/client";\nimport { Worker } from "@temporalio/worker";\nWorker.create({ taskQueue });\nnew Client({ namespace });\n');
  await writeSource(root, "src/part.ts", 'import { WorkflowClient } from "@temporalio/client";\nnew WorkflowClient();\n');
  assert.deepEqual(await assessTemporalPackageBoundary(root), [
    "packages/temporal-host/src/other.ts: must give a client its connection first",
    "packages/temporal-host/src/other.ts: must open a Worker by openWorker of packages/temporal-host/src/sdk-worker.ts, which asks for a connection",
    "packages/temporal-host/src/part.ts: must give a client its connection first",
  ]);
});

async function createValidHostFixture(): Promise<string> {
  const root = await mkdtemp(path.join(tmpdir(), "temporal-package-boundary-"));
  await writeManifest(path.join(root, "packages/temporal-host/package.json"), {
    name: "@bpmn-lean/temporal-host",
    private: true,
    exports: { "./handlers": "./dist/handler-contract.js", "./handler-worker": "./dist/handler-worker.js" },
    dependencies: {
      "@bpmn-lean/kernel": "workspace:*",
      "@temporalio/client": fixtureSdkVersion,
      "@temporalio/testing": fixtureSdkVersion,
      "@temporalio/worker": fixtureSdkVersion,
      "@temporalio/workflow": fixtureSdkVersion,
    },
  });
  await writeSource(root, "src/workflows.ts", 'import { defineQuery } from "@temporalio/workflow";\n');
  await writeSource(root, "src/client.ts", 'import { Client } from "@temporalio/client";\n');
  await writeSource(root, "src/host.ts", 'import { createClient } from "./client.js";\n');
  await writeSource(root, "src/worker.ts", 'import { Worker } from "@temporalio/worker";\nimport { fileURLToPath } from "node:url";\n');
  await writeSource(root, "src/process-port.ts", "export interface ProcessHost {}\n");
  await writeSource(root, "src/admission-service.ts", 'import { Worker } from "node:worker_threads";\n');
  await writeSource(root, "src/script-process.ts", 'import { decode } from "@bpmn-lean/kernel";\n');
  await writeSource(root, "src/memory-host.ts", 'import type { ProcessHost } from "./process-port.js";\n');
  await writeSource(root, "src/handler-contract.ts", "export const handlerErrorBudget = 5;\n");
  await writeSource(root, "src/handler-worker.ts", 'import { Worker } from "@temporalio/worker";\nimport { decode } from "@bpmn-lean/kernel";\n');
  await writeManifest(path.join(root, "packages/effect-handlers/package.json"), {
    name: "@bpmn-lean/effect-handlers",
    private: true,
    exports: { ".": "./dist/index.js", "./temporal": "./dist/temporal.js" },
    dependencies: { "@bpmn-lean/temporal-host": "workspace:*" },
  });
  await writeIn(root, "packages/effect-handlers/src/index.ts", 'export { handlerErrorBudget } from "@bpmn-lean/temporal-host/handlers";\n');
  await writeIn(root, "packages/effect-handlers/src/temporal.ts", 'export { createHandlerWorker } from "@bpmn-lean/temporal-host/handler-worker";\n');
  return root;
}

async function writeSource(root: string, relativePath: string, source: string): Promise<void> {
  await writeIn(root, path.join("packages/temporal-host", relativePath), source);
}

async function writeIn(root: string, relativePath: string, source: string): Promise<void> {
  const filePath = path.join(root, relativePath);
  await mkdir(path.dirname(filePath), { recursive: true });
  await writeFile(filePath, source);
}

async function writeManifest(filePath: string, manifest: unknown): Promise<void> {
  await mkdir(path.dirname(filePath), { recursive: true });
  await writeFile(filePath, `${JSON.stringify(manifest, null, 2)}\n`);
}
