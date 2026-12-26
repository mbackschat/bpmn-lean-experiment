/**
 * Guard 16's support modules (`unitPairingFindings` in scripts/kernel-guards-pairing.ts): a module a kernel unit test
 * imports by a relative path, transitively, answers to the test's rule; scripts/kernel-guards.test.ts holds the rest.
 */
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { loadTree } from "./kernel-guard-scan.ts";
import { reachesPairedHelper, unitPairingFindings } from "./kernel-guards-pairing.ts";

test("guard 16 follows a unit test's relative imports and holds each support module to the test's rule", () => {
  const root = mkdtempSync(path.join(tmpdir(), "unit-pairing-support-"));
  try {
    for (const [file, text] of Object.entries({
      "packages/kernel/src/il/types.ts": 'export enum ElementTag { Task = "task" }\n',
      "packages/kernel/test/lean-paired.ts": 'import * as kernel from "@bpmn-lean/kernel";\nexport { ElementTag } from "@bpmn-lean/kernel";\n',
      "packages/kernel/test/flow.test.ts": 'import { ElementTag } from "./lean-paired.ts";\nimport { rows } from "./support/rows.ts";\n',
      "packages/kernel/test/support/rows.ts": 'import { step } from "../../src/step.ts";\nexport const rows = step;\n',
      "packages/differential/test/unit.test.ts": 'import { programOf } from "./support.ts";\nimport { timed } from "./marked.js";\n',
      "packages/differential/test/support.ts": 'import { decodeProgram } from "./program.ts";\nexport const programOf = decodeProgram;\n',
      "packages/differential/test/program.ts": 'import type { Program } from "@bpmn-lean/kernel";\nimport { decodeProgram } from "@bpmn-lean/kernel";\nexport { decodeProgram };\n',
      "packages/differential/test/marked.ts": [
        "// guard-exception(16): harness: times the harness's own loader and asserts no kernel answer",
        'import { step } from "@bpmn-lean/kernel";',
        "export const timed = step;",
        "",
      ].join("\n"),
      "packages/differential/test/oracle.integration-test.ts": 'import { run } from "./oracle.ts";\n',
      "packages/differential/test/oracle.ts": 'import { step } from "@bpmn-lean/kernel";\nexport const run = step;\n',
    })) {
      mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
      writeFileSync(path.join(root, file), text);
    }
    assert.deepEqual(unitPairingFindings(loadTree(root)).sort(), [
      "G16 packages/differential/test/program.ts:2: reaches the TypeScript kernel outside packages/kernel/test/lean-paired.ts, so Lean never answers its cases",
      "G16 packages/kernel/test/support/rows.ts:1: reaches the TypeScript kernel outside packages/kernel/test/lean-paired.ts, so Lean never answers its cases",
    ]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("the tree's kernel unit tests and their support modules reach the kernel only through the Lean-paired helper", () => {
  assert.deepEqual(unitPairingFindings(loadTree()), []);
});

test("a differential unit test reaches the Lean-paired helper through its support modules' relative imports, never through text", () => {
  const root = mkdtempSync(path.join(tmpdir(), "unit-pairing-reach-"));
  try {
    const files: Readonly<Record<string, string>> = {
      "packages/kernel/test/lean-paired.ts": 'export { ElementTag } from "@bpmn-lean/kernel";\n',
      "packages/differential/test/direct.test.ts": 'import { ElementTag } from "../../kernel/test/lean-paired.ts";\n',
      "packages/differential/test/routed.test.ts": 'import { programOf } from "./support.js";\n',
      "packages/differential/test/support.ts": 'export { programOf } from "./deeper.ts";\n',
      "packages/differential/test/deeper.ts": 'import { decodeProgram } from "../../kernel/test/lean-paired.ts";\nexport const programOf = decodeProgram;\n',
      "packages/differential/test/named.test.ts": '// not "../../kernel/test/lean-paired.ts"\nexport const helper = "../../kernel/test/lean-paired.ts";\n',
      "packages/differential/test/apart.test.ts": 'import { step } from "@bpmn-lean/kernel";\nimport { other } from "./other.ts";\n',
      "packages/differential/test/other.ts": "export const other = 1;\n",
    };
    for (const [file, text] of Object.entries(files)) {
      mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
      writeFileSync(path.join(root, file), text);
    }
    const reaching = Object.keys(files).filter((file) => file.endsWith(".test.ts"))
      .filter((file) => reachesPairedHelper(root, file, files[file] ?? "")).sort();
    assert.deepEqual(reaching, ["packages/differential/test/direct.test.ts", "packages/differential/test/routed.test.ts"]);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});
