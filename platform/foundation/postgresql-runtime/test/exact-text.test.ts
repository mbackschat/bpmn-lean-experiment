import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

test("stored text is read back exactly, U+FEFF first, in the middle and alone", () => {
  for (const text of ["\uFEFFx", "x\uFEFFy", "\uFEFF", "\uFEFF\uFEFF", "x\u0000y", "", "😀"]) {
    assert.equal(decodeExactText(Buffer.from(text, "utf8")), text);
  }
});

test("malformed UTF-8 is refused, never replaced", () => {
  assert.throws(() => decodeExactText(Uint8Array.of(0xef, 0xbb)), TypeError);
});
