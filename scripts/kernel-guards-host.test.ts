import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { admissionCallerFindings, consumerSources, hostSurfaceFindings, javaRunnerFindings } from "./kernel-guards-host.ts";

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
      'export { hostView, hostStep, hostRun, hostTyped, recordedFailure } from "./host.js";',
      'export { elementHeader } from "./il/types.js";',
      'export { messageReceivers, publicationFormRefusal } from "./population/messages.js";',
      'export { integerBound } from "./hooks.js";',
      "",
    ].join("\n"));
    write("packages/kernel/src/registry.ts", "export const hooks: Hooks = {};\n");
    write("packages/kernel/src/step.ts", "export function step(hooks: Hooks, program: Program): Outcome { return null; }\n");
    write("packages/kernel/src/state.ts", "export enum InputTag { Start }\nexport function recorded(failure: Failure): R { return failure; }\n");
    write("packages/kernel/src/host.ts", [
      "export function hostView(program: Program): View { return null; }",
      "export const hostStep = (rules: Hooks, program: Program): View => null;",
      "export function hostRun(program: Program, pick: (view: View) => boolean = (view) => true, rules: Readonly<Hooks>): View { return null; }",
      "export const hostTyped: (rules: Hooks) => View = run;",
      'export { recorded as recordedFailure } from "./state.js";',
      "",
    ].join("\n"));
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
      "  hostView, hostStep, hostRun, hostTyped, recordedFailure, elementHeader, publicationFormRefusal, InputTag, type State,",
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
      "G4 packages/temporal-host/src/port.ts:1: hostStep takes the hooks record, which only the run layer supplies",
      "G4 packages/temporal-host/src/port.ts:1: hostRun takes the hooks record, which only the run layer supplies",
      "G4 packages/temporal-host/src/port.ts:1: hostTyped takes the hooks record, which only the run layer supplies",
      "G4 packages/temporal-host/src/port.ts:5: imports @bpmn-lean/kernel/testing; a consumer reaches the kernel through @bpmn-lean/kernel alone",
      "G4 packages/temporal-host/src/port.ts:6: imports ../../kernel/src/hooks.ts; a consumer reaches the kernel through @bpmn-lean/kernel alone",
      "G4 packages/temporal-host/src/port.ts:8: integerBound comes from hooks, outside the host surface",
      "G4 platform/apps/server/src/start.ts:1: step takes the hooks record, which only the run layer supplies",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("the engine API and the platform admit no program in their caller's thread", () => {
  assert.deepEqual(admissionCallerFindings(), []);
});

test("the admission clause fails an admission outside the admission thread and the host's port, never a type", () => {
  const root = mkdtempSync(path.join(tmpdir(), "admission-callers-"));
  try {
    const write = (relative: string, text: string): void => {
      mkdirSync(path.dirname(path.join(root, relative)), { recursive: true });
      writeFileSync(path.join(root, relative), text);
    };
    const admitting = 'import { admit, admitAll, type AdmissionReport } from "@bpmn-lean/kernel";\n';
    write("packages/temporal-host/src/admission-thread.ts", admitting);
    write("packages/temporal-host/src/kernel-port.ts", admitting);
    write("packages/temporal-host/src/admission-service.ts", 'import type { AdmissionReport } from "@bpmn-lean/kernel";\n');
    write("packages/engine-api/src/definition.ts", admitting);
    write("platform/apps/server/src/main.ts", 'export { admitLocated as located } from "@bpmn-lean/kernel";\n');
    assert.deepEqual(admissionCallerFindings(root), [
      "G4 packages/engine-api/src/definition.ts:1: admit admits a program in its caller's thread",
      "G4 packages/engine-api/src/definition.ts:1: admitAll admits a program in its caller's thread",
      "G4 platform/apps/server/src/main.ts:1: admitLocated admits a program in its caller's thread",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("the CIB runner's Java imports no kernel", () => {
  assert.deepEqual(javaRunnerFindings(), []);
});

test("the Java clause fails a kernel package import and a kernel path in a string or a text block, never in a comment, and fails on no Java", () => {
  const root = mkdtempSync(path.join(tmpdir(), "java-runner-"));
  try {
    assert.match(javaRunnerFindings(root).join("\n"), /G4: read no runners\/<name>\/src Java sources/u);
    const directory = path.join(root, "runners", "oracle", "src", "test", "java", "org", "example");
    mkdirSync(directory, { recursive: true });
    writeFileSync(path.join(directory, "Probe.java"), [
      "package org.example;",
      "import static java.util.Map.entry;",
      "import org.bpmnlean.kernel.Il;",
      "// import org.bpmnlean.kernel.State; reads packages/kernel/src/state.ts",
      "/** As `kernelRun` counts (`packages/kernel/src/run.ts`). */",
      "class Probe {",
      '  Path dist = Path.of("packages/kernel/dist/index.js");',
      '  String url = "https://example.org/a // b"; char quote = \'"\';',
      '  String block = """',
      "    ./.lake/build/bin/kernelRun",
      '    """;',
      "}",
      "",
    ].join("\n"));
    assert.deepEqual(javaRunnerFindings(root), [
      "G4 runners/oracle/src/test/java/org/example/Probe.java:3: imports org.bpmnlean.kernel.Il; the CIB runner imports no kernel",
      "G4 runners/oracle/src/test/java/org/example/Probe.java:7: names packages/kernel; the CIB runner imports no kernel",
      "G4 runners/oracle/src/test/java/org/example/Probe.java:10: names .lake; the CIB runner imports no kernel",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});
