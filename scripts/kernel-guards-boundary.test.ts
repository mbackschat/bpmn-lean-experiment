/**
 * Guards 1 and 2 at the boundary (scripts/kernel-guards-boundary.ts): each rule seeded in a fixture tree, and the tree.
 */
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { after, test } from "node:test";

import { loadTree, type KernelTree } from "./kernel-guard-scan.ts";
import { boundaryDispatchFindings, boundaryOwners, vocabularyLiteralFindings } from "./kernel-guards-boundary.ts";

const roots: string[] = [];
after(() => { for (const root of roots) rmSync(root, { recursive: true, force: true }); });

const kernelPort = `import { InputTag, WorkTag } from "@bpmn-lean/kernel";
import { assertNever } from "./host-machine.js";
export function route(input) {
  switch (input.tag) {
    case InputTag.Start: return 1;
    case InputTag.Deliver: return 2;
  }
  return assertNever(input);
}
export function script(work) {
  switch (work.tag) {
    case WorkTag.Script: return work.payload;
    case WorkTag.User: return null;
  }
  return assertNever(work);
}
`;

const populationPort = `import { CommandTag } from "@bpmn-lean/kernel";
export function commandId(command) {
  switch (command.tag) {
    case CommandTag.Publish: return 1;
    case CommandTag.Broadcast: return 2;
  }
  return assertNever(command);
}
`;

const cleanFiles: Readonly<Record<string, string>> = {
  "scripts/kernel-dispatch.lean": `def owners : List (Name × List Name) := [
  (\`Kernel.Input, [\`Kernel.Step]),
  (\`Kernel.Work, [\`Kernel.Feature.Work]),
  (\`Kernel.Population.Command, [\`Kernel.Population])]
`,
  "packages/kernel/src/state/wait.ts": `export enum InputTag { Start = "start", Deliver = "deliver" }\nexport enum FailureTag { Rejected = "rejected", Unsupported = "unsupported" }\n`,
  "packages/kernel/src/il/types/work.ts": `export enum WorkTag { User = "user", Script = "script" }\n`,
  "packages/kernel/src/population/contract.ts": `export enum CommandTag { Publish = "publish", Broadcast = "broadcast" }\n`,
  "packages/temporal-host/src/kernel-port.ts": kernelPort,
  "packages/temporal-host/src/population-port.ts": populationPort,
  "packages/temporal-host/src/host-machine.ts": "export function assertNever(value: never): never { throw new Error(String(value)); }\n",
  "platform/apps/web/src/view.tsx": "export const view = (row) => row.kind === \"done\";\n",
};

function fixture(overrides: Readonly<Record<string, string | null>> = {}): KernelTree {
  const root = mkdtempSync(path.join(tmpdir(), "kernel-guard-boundary-"));
  roots.push(root);
  for (const [file, text] of Object.entries({ ...cleanFiles, ...overrides })) {
    if (text === null) continue;
    mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
    writeFileSync(path.join(root, file), text);
  }
  return loadTree(root);
}

test("the boundary owners pass a clean fixture, and an empty one fails", () => {
  assert.deepEqual(boundaryDispatchFindings(fixture()), []);
  assert.notDeepEqual(boundaryDispatchFindings(fixture(Object.fromEntries(Object.keys(cleanFiles).map((file) => [file, null])))), []);
});

test("guard 1 fails a guarded type matched at the boundary outside its package's owner, in the host and the platform", () => {
  const findings = boundaryDispatchFindings(fixture({
    "packages/temporal-host/src/routes.ts": `import { InputTag } from "@bpmn-lean/kernel";
export function again(input) {
  switch (input.tag) {
    case InputTag.Start: return 1;
    case InputTag.Deliver: return 2;
  }
  return assertNever(input);
}
export const started = (input) => input.tag === InputTag.Start;
// guard-exception(1): a seeded justification excuses the table below
export const table: Record<InputTag, number> = { start: 1, deliver: 2 };
`,
    "packages/temporal-host/src/population-port.ts": `${populationPort}export const delivered = (input) => input.tag !== InputTag.Deliver;\n`,
    "platform/modules/work/src/tasks.ts": "export const user = (work) => WorkTag.User === work.tag;\nexport const table: Record<CommandTag, number> = {};\n",
  }));
  assert.deepEqual([...findings].sort(), [
    "G1 packages/temporal-host/src/population-port.ts:9: compares guarded InputTag member outside its owner",
    "G1 packages/temporal-host/src/routes.ts:3: switch on guarded InputTag outside its owner",
    "G1 packages/temporal-host/src/routes.ts:9: compares guarded InputTag member outside its owner",
    "G1 platform/modules/work/src/tasks.ts:1: compares guarded WorkTag member outside its owner",
    "G1 platform/modules/work/src/tasks.ts:2: Record table over guarded CommandTag outside its owner",
  ]);
});

test("guard 2 fails a boundary switch over any kernel enum with a default or no assertNever, and an owner's equality test", () => {
  const findings = boundaryDispatchFindings(fixture({
    "packages/temporal-host/src/population-port.ts": `${populationPort}export function failed(failure) {
  switch (failure.tag) {
    case FailureTag.Rejected: return 1;
    default: return null;
  }
}
export const published = (command) => command.tag !== CommandTag.Publish;
`,
    "packages/engine-api/src/failure.ts": "export function code(failure) {\n  switch (failure.tag) {\n    case FailureTag.Unsupported: return 1;\n  }\n  return null;\n}\n",
  }));
  assert.deepEqual([...findings].sort(), [
    "G2 packages/engine-api/src/failure.ts:2: switch over FailureTag does not end in assertNever",
    "G2 packages/temporal-host/src/population-port.ts:10: switch over FailureTag does not end in assertNever",
    "G2 packages/temporal-host/src/population-port.ts:10: switch over FailureTag has a default arm",
    "G2 packages/temporal-host/src/population-port.ts:15: equality test on guarded CommandTag member inside its owner",
  ]);
});

test("guard 1 fails a missing boundary owner and a second owner of every guarded type in one package", () => {
  assert.match(boundaryDispatchFindings(fixture({ "packages/temporal-host/src/kernel-port.ts": null })).join("\n"),
    /G1: read no boundary owner packages\/temporal-host\/src\/kernel-port\.ts \(the host's input mapper\)/u);
  const second = [...boundaryOwners, { module: "packages/temporal-host/src/host-machine.ts", role: "a second mapper", types: null }];
  assert.match(boundaryDispatchFindings(fixture(), second).join("\n"), /G1: packages\/temporal-host names 2 boundary owners/u);
});

test("the tree passes guards 1 and 2 at the boundary", () => {
  assert.deepEqual(boundaryDispatchFindings(loadTree()), []);
});

test("guard 1 fails a guarded vocabulary value matched as a string against a kernel tag outside its owners", () => {
  const findings = vocabularyLiteralFindings(fixture({
    "packages/kernel/src/feature/flow.ts": "export const waits = (work) => String(work.tag) === \"user\";\n",
    "platform/modules/work/src/tasks.ts": "export function kind(work) {\n  switch (work.tag as string) {\n    case \"script\": return 1;\n  }\n  return 0;\n}\nexport const typed = (value) => typeof value === \"user\";\n",
  }));
  assert.deepEqual(findings, [
    "G1 packages/kernel/src/feature/flow.ts:1: string literal \"user\" matches a guarded Work tag outside its owner",
    "G1 platform/modules/work/src/tasks.ts:3: string literal \"script\" matches a guarded Work tag outside its owner",
  ]);
});

test("the tree passes guard 1's narrow vocabulary-literal reading", () => {
  assert.deepEqual(vocabularyLiteralFindings(loadTree()), []);
});
