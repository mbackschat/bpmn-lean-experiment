import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { admissionReachFindings, moduleNames } from "./kernel-guards-admission.ts";

test("no Workflow reaches the kernel's admission, and nothing that serves callers admits in its own process", () => {
  assert.deepEqual(admissionReachFindings(), []);
});

/** A small repository in the shape of ours: a kernel, the Temporal host and a server that uses it. */
const clean: Readonly<Record<string, string>> = {
  "packages/kernel/package.json": JSON.stringify({ name: "@bpmn-lean/kernel", exports: {
    ".": { import: "./dist/index.js" }, "./admission": { import: "./dist/admission-registry.js" } } }),
  "packages/kernel/src/index.ts": 'export { runScenario, runStep } from "./run.js";\nexport { decode } from "./il/codec.js";\n',
  "packages/kernel/src/il/codec.ts": "export const decode = (json: unknown): unknown => json;\n",
  "packages/kernel/src/run.ts": 'import { admit } from "./admission-registry.js";\nconst stepped = (program: Program) => program;\n' +
    "export function runStep(program: Program) {\n  return stepped(program);\n}\nexport function runScenario(program: Program) {\n  return admit(program);\n}\n",
  "packages/kernel/src/admission-registry.ts": 'import * as Closure from "./admission/flow/closure.js";\n' +
    "export function admit(program: Program) {\n  return Closure.closed(program);\n}\nexport const isScript = (format: string): boolean => format === 'js';\n",
  "packages/kernel/src/admission/flow/closure.ts": "export function closed(program: Program) {\n  return null;\n}\n",
  "packages/temporal-host/package.json": JSON.stringify({ name: "@bpmn-lean/temporal-host", exports: {
    "./workflow": { import: "./dist/workflows.js" }, "./worker": { import: "./dist/worker.js" }, "./testing": { import: "./dist/testing.js" } } }),
  "packages/temporal-host/src/kernel-port.ts": 'import { decode, runStep } from "@bpmn-lean/kernel";\nexport const port = {\n  decode, step: runStep,\n};\n',
  "packages/temporal-host/src/workflows.ts": 'import { port } from "./kernel-port.js";\nexport async function runProcess(program: unknown) {\n  return port.step(port.decode(program));\n}\n',
  // It starts its process by a URL, and what the process's file holds is reached by nobody.
  "packages/temporal-host/src/worker.ts": 'import type { Answer } from "./admission-process.js";\nexport const entry = new URL("./admission-process.js", import.meta.url);\n',
  "packages/temporal-host/src/admission-process.ts": 'import { admit } from "@bpmn-lean/kernel/admission";\nadmit(JSON.parse(""));\n',
  "packages/temporal-host/src/testing.ts": 'import { runScenario } from "@bpmn-lean/kernel";\nexport const run = runScenario;\n',
  "platform/apps/server/package.json": JSON.stringify({ name: "@bpmn-lean/server" }),
  "platform/apps/server/src/main.ts": 'import { entry } from "@bpmn-lean/temporal-host/worker";\nimport { isScript } from "@bpmn-lean/kernel/admission";\nisScript(entry.href);\n',
};

/** The findings of the small repository with `changed` files. */
function findings(changed: Readonly<Record<string, string>>): string[] {
  const root = mkdtempSync(path.join(tmpdir(), "admission-reach-"));
  try {
    for (const [relative, text] of Object.entries({ ...clean, ...changed })) {
      mkdirSync(path.dirname(path.join(root, relative)), { recursive: true });
      writeFileSync(path.join(root, relative), text);
    }
    return admissionReachFindings(root);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

test("a tree whose admission runs in its process and in the tests alone is clean", () => {
  assert.deepEqual(findings({}), []);
});

test("a Workflow is refused the admission through the host's port, inside a kernel function and by a namespace, however it is named", () => {
  assert.deepEqual(findings({ "packages/temporal-host/src/kernel-port.ts":
    'import { decode, runStep } from "@bpmn-lean/kernel";\nimport { admit as judge } from "@bpmn-lean/kernel/admission";\nexport const port = {\n  decode, step: runStep, check: judge,\n};\n' }),
  ["G4 packages/temporal-host/src/kernel-port.ts: a Workflow reaches the kernel's admission: runProcess > port > admit"]);
  assert.deepEqual(findings({ "packages/kernel/src/run.ts": 'import * as Registry from "./admission-registry.js";\nconst stepped = (program: Program) => Registry.admit(program);\n' +
    "export function runStep(program: Program) {\n  return stepped(program);\n}\nexport const runScenario = null;\n" }),
  ["G4 packages/kernel/src/run.ts: a Workflow reaches the kernel's admission: runProcess > port > runStep > stepped > admit"]);
  // The walk itself, past the admission's own entry, is as costly.
  assert.deepEqual(findings({ "packages/kernel/src/index.ts": 'export { runScenario, runStep } from "./run.js";\nexport { closed as decode } from "./admission/flow/closure.js";\n' }),
    ["G4 packages/temporal-host/src/kernel-port.ts: a Workflow reaches the kernel's admission: runProcess > port > closed"]);
});

test("what serves callers is refused an admission it calls itself, through the kernel's runner or through a test's tool, and not a question that takes no program", () => {
  assert.deepEqual(findings({ "platform/apps/server/src/main.ts": 'import { admit } from "@bpmn-lean/kernel/admission";\nadmit(null as never);\n' }),
    ["G4 platform/apps/server/src/main.ts: what serves callers reaches the kernel's admission: main.ts > admit"]);
  assert.deepEqual(findings({ "platform/apps/server/src/main.ts": 'import { run } from "@bpmn-lean/temporal-host/testing";\nexport const serve = () => run(null as never);\n' }),
    ["G4 packages/kernel/src/run.ts: what serves callers reaches the kernel's admission: serve > run > runScenario > admit"]);
});

test("a module's statements are read by their first word, and types, keys and members name nothing", () => {
  const names = moduleNames([
    'import type { A } from "./a.js";', 'import { type B, c as d } from "./b.js";', 'import * as E from "./e.js";', 'export { f as g } from "./f.js";', 'export * from "./h.js";',
    "export async function one() {", "  return two;", "}", "const { two, three } = make();", "export type Four = 4;", "export const enum Five { Six }", "start();", "",
  ].join("\n"));
  assert.deepEqual([...names.imported], [["d", { specifier: "./b.js", name: "c" }], ["E", { specifier: "./e.js", name: "*" }]]);
  assert.deepEqual([...names.exported], [["g", { specifier: "./f.js", name: "f" }]]);
  assert.deepEqual(names.passedOn, ["./h.js"]);
  assert.deepEqual([...names.declared.keys()], ["", "one", "two", "three", "Five"]);
  assert.deepEqual(names.declared.get("")!.map(({ text }) => text), ["start", "(", ")", ";"]);
});

test("what a Workflow reaches holds no import( by which it could load the admission past this guard, and any other code may", () => {
  const loading = 'const check = await import("@bpmn-lean/kernel/admission");\n';
  assert.deepEqual(findings({ "packages/temporal-host/src/workflows.ts":
    `import { port } from "./kernel-port.js";\nexport async function runProcess(program: unknown) {\n  ${loading}  return port.step(check.admit(program));\n}\n` }),
  ["G4 packages/temporal-host/src/workflows.ts: a Workflow reaches an import( that this guard cannot follow: runProcess"]);
  assert.deepEqual(findings({ "packages/temporal-host/src/kernel-port.ts":
    `import { decode, runStep } from "@bpmn-lean/kernel";\nasync function later() {\n  ${loading}  return check;\n}\nexport const port = {\n  decode, step: runStep, later,\n};\n` }),
  ["G4 packages/temporal-host/src/kernel-port.ts: a Workflow reaches an import( that this guard cannot follow: runProcess > port > later"]);
  assert.deepEqual(findings({ "packages/temporal-host/src/worker.ts": 'export const entry = new URL(import.meta.url);\nexport const load = () => import("./testing.js");\n' }), []);
});
