/**
 * Locks that the Workflow bundle reads the built-ins it uses from closure parameters bound once, not from the sandbox's
 * global (`worker.ts`, `bindBuiltIns`), and never binds a global the SDK replaces per Workflow. The guard is structural:
 * the cost it prevents is CPU time, which no unit test measures reliably.
 */
import assert from "node:assert/strict";
import { Script } from "node:vm";
import { test } from "node:test";

import { bindBuiltIns, boundBuiltIns, loadWorkflowBundle } from "@bpmn-lean/temporal-host/worker";

/** The globals `@temporalio/workflow` 1.21.0 replaces in each Workflow's context (`lib/global-overrides.js`). */
const replacedBySdk = ["Date", "FinalizationRegistry", "WeakRef", "clearTimeout", "setTimeout"];

test("the Workflow bundle binds the built-ins it reads once, around the whole bundle", async () => {
  const { code } = await loadWorkflowBundle();
  assert.ok(code.startsWith(`var __TEMPORAL__;\n(function (${boundBuiltIns}) {`));
  assert.ok(/\n\}\)\([^)]*\);\n\/\/# sourceMappingURL=[^\n]*\n?$/.test(code));
  assert.doesNotThrow(() => new Script(code));
});

test("no bound built-in is a global the SDK replaces per Workflow", () => {
  assert.deepEqual(boundBuiltIns.split(", ").filter((name) => replacedBySdk.includes(name)), []);
});

test("a bundle of an unexpected shape is refused, never run unbound", () => {
  assert.throws(() => bindBuiltIns({ code: "(() => {})();\n", sourceMap: "" }), /unexpected Workflow bundle shape/);
});
