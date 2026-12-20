/**
 * Guard 16's source half for the kernel unit tests (docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation,
 * #108): a kernel unit test reaches the TypeScript kernel only through `packages/kernel/test/lean-paired.ts`, which
 * records every case it runs for `packages/differential/test/kernel-unit-pairing.integration-test.ts` to replay against
 * the Lean kernel. Any other test file may import kernel types only; the helper may re-export kernel enums, which carry
 * no behavior, and nothing else. A test that reached the kernel past the helper would check TypeScript behavior Lean
 * never sees. The kernel's unit tests are every test file of `packages/kernel/test` and the unit tests (`*.test.ts`) of
 * `packages/differential/test`, whose integration tests are the oracle and run both kernels themselves.
 *
 * A differential unit test whose case no `kernelRun --batch` entry can replay may reach the kernel past the helper under
 * a `guard-exception(16): <class>: <reason>` comment on the statement's line or in the comment block right above it, of
 * one of three classes, each with a citation the scan checks: `harness`, a test of the harness that asserts no kernel
 * answer; `invariant-check <code>`, a defensive check against a contract-violating hook, `<code>` a row of
 * `docs/kernel/INVARIANT-CHECK-REGISTER.md`; `lean-law <Lean.Name>`, an internal function whose Lean declaration under
 * `Kernel` states the same function. Any other mark, or one in `packages/kernel/test`, excuses nothing.
 */
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";

import { emptyInputFinding, leanDeclarations, typeScriptEnums, type KernelTree } from "./kernel-guard-scan.ts";

export const pairedHelper = "packages/kernel/test/lean-paired.ts";

/** A module specifier that reaches the TypeScript kernel: the package, or its sources or build by path. */
const kernelSpecifier = String.raw`(?:@bpmn-lean/kernel(?:/[^"']*)?|[^"']*(?:packages/kernel|\.\.)/(?:src|dist)/[^"']*)`;
const staticStatement = new RegExp(String.raw`^[ \t]*(import|export)\b([^;]*?)\bfrom\s*["']${kernelSpecifier}["']`, "gmu");
const dynamicReach = new RegExp(String.raw`\b(?:import|require)\s*\(\s*["']${kernelSpecifier}["']`, "gu");

const lineOf = (text: string, index: number): number => text.slice(0, index).split("\n").length;

/** Block and line comments blanked, so a statement quoted in prose is no statement; line numbers stay. */
const withoutComments = (text: string): string =>
  text.replace(/\/\*[\s\S]*?\*\//gu, (comment) => comment.replace(/[^\n]/gu, " ")).replace(/(^|[^:"'])\/\/[^\n]*/gu, "$1");

const invariantRegister = "docs/kernel/INVARIANT-CHECK-REGISTER.md";

/**
 * The `guard-exception(16)` mark excusing the statement at `line` (1-based) of `lines`: on that line or in the `//`
 * comment block right above it; `null` when there is none, else `"ok"` or why the mark excuses nothing.
 */
function markVerdict(lines: readonly string[], line: number, registered: (code: string) => boolean, declared: (name: string) => boolean):
  string | null {
  const candidates = [lines[line - 1] ?? ""];
  for (let at = line - 2; at >= 0 && /^\s*\/\//u.test(lines[at] ?? ""); at -= 1) candidates.push(lines[at] ?? "");
  const mark = candidates.map((text) => /\/\/.*guard-exception\(16\):\s*(.*)$/u.exec(text)?.[1]).find((found) => found !== undefined);
  if (mark === undefined) return null;
  const [, kind = "", cited = "", reason = ""] = /^(harness|invariant-check|lean-law)\b\s*(\S*?):\s*(.*)$/u.exec(mark.trim()) ?? [];
  if (kind === "" || reason.trim().length < 10) {
    return `carries a malformed guard-exception(16) mark: "<class>: <reason>", the class harness, invariant-check <code> or lean-law <Lean.Name>`;
  }
  const citation = cited.replace(/^`|`$/gu, "");
  if (kind === "harness") return citation === "" ? "ok" : `cites ${citation}, but a harness mark cites nothing`;
  if (kind === "invariant-check") {
    return registered(citation) ? "ok" : `cites invariant check "${citation}", which ${invariantRegister} has no row for`;
  }
  return declared(citation) ? "ok" : `cites Lean law ${citation}, which no Lean declaration under Kernel carries`;
}

/** A kernel unit test: a test file of `packages/kernel/test`, or a unit test of `packages/differential/test`. */
const isUnitTest = (file: string): boolean =>
  /^packages\/kernel\/test\/[^/]+\.ts$/u.test(file) || /^packages\/differential\/test\/[^/]+\.test\.ts$/u.test(file);

export function unitPairingFindings(tree: KernelTree): string[] {
  const tests = tree.testFiles.filter(({ file }) => isUnitTest(file));
  if (!tests.some(({ file }) => file.startsWith("packages/kernel/test/"))) return [emptyInputFinding(16, "kernel unit test")];
  if (!tests.some(({ file }) => file.startsWith("packages/differential/test/"))) {
    return [emptyInputFinding(16, "unit test of packages/differential/test")];
  }
  if (!tests.some(({ file }) => file === pairedHelper)) return [emptyInputFinding(16, pairedHelper)];
  const enums = typeScriptEnums(tree.typeScript);
  const registerPath = path.join(tree.root, invariantRegister);
  const register = existsSync(registerPath) ? readFileSync(registerPath, "utf8") : "";
  const registered = (code: string): boolean => code !== "" && register.split("\n").some((row) => row.startsWith(`| \`${code}\` |`));
  let declarations: ReadonlySet<string> | null = null;
  const declared = (name: string): boolean => {
    declarations ??= new Set(tree.lean.flatMap((source) => leanDeclarations(source.tokens).map((declaration) => declaration.qualified)));
    return name.startsWith("Kernel.") && declarations.has(name);
  };
  const findings: string[] = [];
  for (const { file, text } of tests) {
    const code = withoutComments(text);
    const lines = text.split("\n");
    /** The finding for a reach at `line`, `null` when a well-formed mark of a differential unit test excuses it. */
    const reach = (line: number, what: string): string | null => {
      const verdict = markVerdict(lines, line, registered, declared);
      if (verdict === "ok" && file.startsWith("packages/differential/test/")) return null;
      const why = verdict === null || verdict === "ok" ? "" : `, and ${verdict}`;
      return `G16 ${file}:${line}: ${what}${verdict === "ok" ? ", and a kernel unit test takes no guard-exception(16) mark" : why}`;
    };
    for (const match of code.matchAll(dynamicReach)) {
      const found = reach(lineOf(code, match.index), "reaches the kernel by a dynamic import");
      if (found !== null) findings.push(found);
    }
    for (const match of code.matchAll(staticStatement)) {
      const [, keyword, clause = ""] = match;
      const at = `G16 ${file}:${lineOf(code, match.index)}`;
      const body = clause.trim();
      if (keyword === "import" && /^type\b/u.test(body)) continue;
      if (file !== pairedHelper) {
        const found = reach(lineOf(code, match.index), `reaches the TypeScript kernel outside ${pairedHelper}, so Lean never answers its cases`);
        if (found !== null) findings.push(found);
        continue;
      }
      if (keyword === "import" && /^\*\s+as\s+\w+$/u.test(body)) continue;
      const names = keyword === "export" ? /^\{([^}]*)\}$/u.exec(body)?.[1] : undefined;
      const exported = names?.split(",").map((name) => name.trim()).filter((name) => name !== "");
      const behavior = exported === undefined ? [body] : exported.filter((name) => !enums.has(name));
      if (behavior.length > 0) findings.push(`${at}: the helper passes on ${behavior.join(", ")}, which is no kernel enum`);
    }
  }
  return findings;
}
