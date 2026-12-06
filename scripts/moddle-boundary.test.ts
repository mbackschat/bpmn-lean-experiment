import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdir, mkdtemp, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import test from "node:test";

import { assessModdleBoundary } from "./moddle-boundary.ts";

const repositoryRoot = path.resolve(import.meta.dirname, "..");

const trackedFiles = (): readonly string[] =>
  execFileSync("git", ["ls-files", "--cached", "--others", "--exclude-standard", "-z"], { cwd: repositoryRoot, encoding: "utf8" })
    .split("\0").filter((file) => file.length > 0);

/** A temporary repository holding `files`, each path relative to its root. */
async function fixture(files: Readonly<Record<string, string>>): Promise<string> {
  const root = await mkdtemp(path.join(tmpdir(), "moddle-boundary-"));
  for (const [file, content] of Object.entries(files)) {
    await mkdir(path.dirname(path.join(root, file)), { recursive: true });
    await writeFile(path.join(root, file), content);
  }
  return root;
}

test("keeps bpmn-moddle and moddle inside the reader and the definition projection", async () => {
  assert.deepEqual(await assessModdleBoundary(repositoryRoot, trackedFiles()), []);
});

test("reports a moddle import outside the owners, in every import form", async () => {
  const files = {
    "packages/kernel/src/static.ts": 'import BpmnModdle from "bpmn-moddle";\n',
    "packages/kernel/src/types.ts": 'import type { Element } from "moddle";\n',
    "packages/kernel/src/dynamic.ts": 'export const load = () => import("moddle-xml/dist/index.js");\n',
    "showcase/app/required.cjs": 'const moddle = require("bpmn-moddle");\n',
    "packages/bpmn-source/src/reader.ts": 'import BpmnModdle from "bpmn-moddle";\n',
    "packages/kernel/src/unrelated.ts": 'import { moddleOwners } from "./moddle-owners.js";\n',
  };
  assert.deepEqual(await assessModdleBoundary(await fixture(files), Object.keys(files)), [
    "packages/kernel/src/dynamic.ts: imports moddle-xml/dist/index.js",
    "packages/kernel/src/static.ts: imports bpmn-moddle",
    "packages/kernel/src/types.ts: imports moddle",
    "showcase/app/required.cjs: imports bpmn-moddle",
  ]);
});

test("reports a package manifest outside the owners that declares a moddle package", async () => {
  const files = {
    "packages/kernel/package.json": JSON.stringify({ dependencies: { "bpmn-moddle": "10.0.0" }, devDependencies: { moddle: "7.0.0" } }),
    "platform/foundation/bpmn-definition-projection/package.json": JSON.stringify({ dependencies: { "bpmn-moddle": "10.0.0" } }),
  };
  assert.deepEqual(await assessModdleBoundary(await fixture(files), Object.keys(files)), [
    "packages/kernel/package.json: dependencies declares bpmn-moddle",
    "packages/kernel/package.json: devDependencies declares moddle",
  ]);
});
