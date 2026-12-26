/**
 * The guard scans' tokenizers (`tokenizeTypeScript`, `tokenizeLean` in scripts/kernel-guard-scan.ts): what reaches the
 * code stream, and the line each token and comment is read at, which every guard's finding and exception mark relies on.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { tokenizeLean, tokenizeTypeScript } from "./kernel-guard-scan.ts";

test("the tokenizers keep comments, strings and regular expressions out of the code stream", () => {
  const typeScript = tokenizeTypeScript('const a = /x"y/u; // not "code"\nconst b = `t${ "s" }`; /* switch */ const c = "default:";\n');
  assert.deepEqual(typeScript.tokens.filter((token) => token.kind === "word").map((token) => token.text), ["const", "a", "const", "b", "const", "c"]);
  assert.match(typeScript.comments.get(1) ?? "", /not "code"/u);
  const lean = tokenizeLean('/- theorem -/ def Kernel.Step.step (x : Nat) := x -- decide\n#eval ".unsupported"\n');
  assert.ok(lean.tokens.some((token) => token.text === "Kernel.Step.step"));
  assert.ok(!lean.tokens.some((token) => token.text === "theorem" || token.text === "decide"));
});

test("the TypeScript tokenizer ends a quote or a regular expression at its line's end, so JSX text keeps the line count", () => {
  const jsx = tokenizeTypeScript("const view = <p>\n  Don't <b>go</b>\n</p>;\nconst after = \"after\";\n");
  assert.deepEqual(jsx.tokens.filter((token) => token.text === "after").map((token) => [token.kind, token.line]), [["word", 4], ["string", 4]]);
});
