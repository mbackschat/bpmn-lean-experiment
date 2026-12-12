import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { consumerSources, hostSurfaceFindings } from "./kernel-guards-host.ts";

test("consumers import only the contract types and the host interface", () => {
  assert.deepEqual(hostSurfaceFindings(), []);
});

test("the host clause reads every consumer package and the platform", () => {
  const files = consumerSources().map((file) => path.relative(process.cwd(), file).split(path.sep).join("/"));
  for (const consumer of ["packages/temporal-host/src/", "packages/engine-api/src/", "platform/"]) {
    assert.ok(files.some((file) => file.startsWith(consumer)), `read no source under ${consumer}`);
  }
});

test("the host clause fails a kernel internal, a function taking the hooks record in any position, a deep path and a subpath, and admits the surface", () => {
  const root = mkdtempSync(path.join(tmpdir(), "host-surface-"));
  const write = (file: string, text: string): void => {
    mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
    writeFileSync(path.join(root, file), text);
  };
  try {
    write("packages/kernel/src/index.ts", [
      'export { hooks } from "./registry.js";',
      'export { step } from "./step.js";',
      'export { recorded, InputTag, type State } from "./state.js";',
      'export { hostView, recordedFailure } from "./host.js";',
      'export { elementHeader } from "./il/types.js";',
      'export { messageReceivers, publicationFormRefusal } from "./population/messages.js";',
      'export { integerBound } from "./hooks.js";',
      "",
    ].join("\n"));
    write("packages/kernel/src/registry.ts", "export const hooks: Hooks = {};\n");
    write("packages/kernel/src/step.ts", "export function step(hooks: Hooks, program: Program): Outcome { return null; }\n");
    write("packages/kernel/src/state.ts", "export enum InputTag { Start }\nexport function recorded(failure: Failure): R { return failure; }\n");
    write("packages/kernel/src/host.ts", 'export function hostView(program: Program): View { return null; }\nexport { recorded as recordedFailure } from "./state.js";\n');
    write("packages/kernel/src/il/types.ts", "export function elementHeader(element: Element): Header { return element; }\n");
    write("packages/kernel/src/population/messages.ts", [
      "export function messageReceivers(\n  program: Program,\n  rules: Readonly<Hooks>,\n): R { return null; }",
      "export function publicationFormRefusal(publication: Publication): R { return null; }",
      "",
    ].join("\n"));
    write("packages/kernel/src/hooks.ts", "export const integerBound = 1;\n");
    write("packages/temporal-host/src/port.ts", [
      "import {",
      "  hooks, step, recorded, integerBound, messageReceivers, missing,",
      "  hostView, recordedFailure, elementHeader, publicationFormRefusal, InputTag, type State,",
      '} from "@bpmn-lean/kernel";',
      'import { runStep } from "@bpmn-lean/kernel/testing";',
      'import type { Hooks } from "../../kernel/src/hooks.ts";',
      "// import { hooks } from \"@bpmn-lean/kernel\";",
      'export { integerBound as bound } from "@bpmn-lean/kernel";',
      "",
    ].join("\n"));
    write("packages/temporal-host/test/port.test.ts", 'import { hooks } from "@bpmn-lean/kernel";\n');
    write("packages/bpmn-source/src/wire.ts", 'import { hooks } from "@bpmn-lean/kernel";\n');
    write("platform/apps/server/src/start.ts", 'import { step } from "@bpmn-lean/kernel";\n');
    assert.deepEqual(hostSurfaceFindings(root), [
      "G4 packages/temporal-host/src/port.ts:1: hooks comes from registry, outside the host surface",
      "G4 packages/temporal-host/src/port.ts:1: step takes the hooks record, which only the run layer supplies",
      "G4 packages/temporal-host/src/port.ts:1: recorded comes from state, outside the host surface",
      "G4 packages/temporal-host/src/port.ts:1: integerBound comes from hooks, outside the host surface",
      "G4 packages/temporal-host/src/port.ts:1: messageReceivers takes the hooks record, which only the run layer supplies",
      "G4 packages/temporal-host/src/port.ts:1: missing is no name the kernel index exports",
      "G4 packages/temporal-host/src/port.ts:5: imports @bpmn-lean/kernel/testing; a consumer reaches the kernel through @bpmn-lean/kernel alone",
      "G4 packages/temporal-host/src/port.ts:6: imports ../../kernel/src/hooks.ts; a consumer reaches the kernel through @bpmn-lean/kernel alone",
      "G4 packages/temporal-host/src/port.ts:8: integerBound comes from hooks, outside the host surface",
      "G4 platform/apps/server/src/start.ts:1: step takes the hooks record, which only the run layer supplies",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});
