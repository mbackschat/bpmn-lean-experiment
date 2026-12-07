import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { extensionOptionFindings, repositoryExtensionOptionFindings } from "./extension-option-readers.ts";

test("only admission, the option types and the codec read a structural-MUST extension option", () => {
  assert.deepEqual(repositoryExtensionOptionFindings(), []);
});

test("a planted runtime read of an extension option is reported", () => {
  const register = readFileSync("docs/CIB-BPMN-RELATION-REGISTER.md", "utf8");
  const planted = { path: "packages/kernel/src/feature/flow.ts", text: "const ends = program.options.levelEnd === LevelEnd.Implicit;" };
  assert.deepEqual(extensionOptionFindings([planted], register), ["packages/kernel/src/feature/flow.ts:1 reads levelEnd"]);
});

test("an extension option its register entry no longer selects is reported", () => {
  const register = readFileSync("docs/CIB-BPMN-RELATION-REGISTER.md", "utf8").replace("`GatewayFlows.passThrough`", "`GatewayFlows.x`");
  assert.ok(extensionOptionFindings([], register).includes("CIB-EXT-0057 does not select `GatewayFlows.passThrough`"));
});
