/**
 * Guard 11's clause for the kept Double (`keptDoubleCastFindings` in scripts/kernel-guards-placement.ts): who may state
 * that a Double is one a value may hold (CIB-LIM-0014), seeded in fixture trees, and the tree itself.
 */
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { loadTree } from "./kernel-guard-scan.ts";
import { keptDoubleCastFindings } from "./kernel-guards-placement.ts";

/** The maker's own cast and a listed decoder's, which every fixture tree holds. */
const admitted: Readonly<Record<string, string>> = {
  "packages/kernel/src/il/types/expression.ts": "export function keptDouble(bits) { return kept ? bits as KeptDouble : null; }\n",
  "packages/temporal-host/src/kernel-port.ts": "export const decode = (json) => decodeState(fromWire(json) as WireState);\n",
};

function findings(files: Readonly<Record<string, string>>): string[] {
  const root = mkdtempSync(path.join(tmpdir(), "kept-double-"));
  try {
    for (const [file, text] of Object.entries(files)) {
      mkdirSync(path.dirname(path.join(root, file)), { recursive: true });
      writeFileSync(path.join(root, file), text);
    }
    return keptDoubleCastFindings(loadTree(root));
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

test("guard 11's kept-Double clause admits the maker's cast and the listed decoders", () => {
  assert.deepEqual(findings(admitted), []);
});

test("guard 11's kept-Double clause rejects a cast and a decoder elsewhere", () => {
  assert.match(findings({
    ...admitted,
    "packages/kernel/src/feature/data.ts": "export const negated = (bits) => ({ tag, bits: (bits ^ sign) as KeptDouble });\n",
    "packages/temporal-host/src/population-port.ts": "const decode = (wire) => fromWire(wire) as State;\nconst raw = (bits) => bits as unknown as KeptDouble;\n",
    "packages/temporal-host/src/population-carry.ts": "export const carried = (wire) => fromWire(wire) as Carried;\n",
  }).join("\n"), /feature\/data\.ts:1: casts to KeptDouble[\s\S]*population-carry\.ts:1: rebuilds a stored object[\s\S]*population-port\.ts:2: casts to KeptDouble/u);
});

test("guard 11's kept-Double clause fails on an empty tree", () => {
  assert.notDeepEqual(findings({}), []);
});

test("the tree passes guard 11's kept-Double clause", () => {
  assert.deepEqual(keptDoubleCastFindings(loadTree()), []);
});
