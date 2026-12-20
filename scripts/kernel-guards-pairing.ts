/**
 * Guard 16's source half for the kernel unit tests (docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation,
 * #108): a kernel unit test reaches the TypeScript kernel only through `packages/kernel/test/lean-paired.ts`, which
 * records every case it runs for `packages/differential/test/kernel-unit-pairing.integration-test.ts` to replay against
 * the Lean kernel. Any other test file may import kernel types only; the helper may re-export kernel enums, which carry
 * no behavior, and nothing else. A test that reached the kernel past the helper would check TypeScript behavior Lean
 * never sees. The kernel's unit tests are every test file of `packages/kernel/test` and the unit tests (`*.test.ts`) of
 * `packages/differential/test`, whose integration tests are the oracle and run both kernels themselves, and every module
 * a unit test imports by a relative path, transitively, so a support module cannot carry a test's reach. A reach is a
 * static or literal dynamic import of a kernel specifier, a computed import whose argument holds one or a string naming
 * `kernel/dist`, and any other string naming `kernel/dist`, which a computed import could load.
 *
 * A differential unit test whose case no `kernelRun --batch` entry can replay may reach the kernel past the helper under
 * a `guard-exception(16): <class>: <reason>` comment on the reach's line or in the comment block right above it, of one
 * of three classes, each with a citation the scan checks: `harness`, a test of the harness that asserts no kernel answer;
 * `dynamic-only <code>`, a mutant hook driving the kernel into a runtime refusal no admitted model reaches, `<code>` a
 * code guard 20 classifies at a `dynamic-only` site; `lean-law <Lean.Name>`, an internal function or a behavior no
 * admitted model reaches, named by the Lean definition or law under `Kernel` that states it. Any other mark, or one in
 * `packages/kernel/test`, excuses nothing.
 */
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";

import { emptyInputFinding, leanDeclarations, tokenizeTypeScript, TokenKind, typeScriptEnums, type KernelTree, type Token } from "./kernel-guard-scan.ts";
import { dynamicOnlyCodes } from "./kernel-guards-refusal.ts";

export const pairedHelper = "packages/kernel/test/lean-paired.ts";

/** A module specifier that reaches the TypeScript kernel: the package, or its sources or build by path. */
const kernelSpecifier = String.raw`(?:@bpmn-lean/kernel(?:/[^"']*)?|[^"']*(?:packages/kernel|\.\./kernel|\.\.)/(?:src|dist)/[^"']*)`;
const staticStatement = new RegExp(String.raw`^[ \t]*(import|export)\b([^;]*?)\bfrom\s*["']${kernelSpecifier}["']`, "gmu");
const dynamicReach = new RegExp(String.raw`\b(?:import|require)\s*\(\s*["']${kernelSpecifier}["']`, "gu");
const specifierOnly = new RegExp(String.raw`^${kernelSpecifier}$`, "u");
const namesKernel = (text: string): boolean => specifierOnly.test(text) || text.includes("kernel/dist");

/**
 * The computed reaches of a test's tokens: an `import(` or `require(` whose argument is no lone string and holds a
 * string naming the kernel, and any other string naming `kernel/dist`. A lone string argument is the literal reaches'
 * (`dynamicReach`), and a module specifier the static statements'.
 */
function computedReaches(tokens: readonly Token[]): { line: number; what: string }[] {
  const reaches: { line: number; what: string }[] = [];
  const claimed = new Set<number>();
  tokens.forEach((token, at) => {
    const call = token.kind === TokenKind.Word && (token.text === "import" || token.text === "require") && tokens[at + 1]?.text === "(";
    if (!call || tokens[at - 1]?.text === ".") return;
    let end = at + 2;
    for (let depth = 1; end < tokens.length; end += 1) {
      const text = tokens[end]?.kind === TokenKind.Punct ? tokens[end]?.text : "";
      if (text === "(") depth += 1;
      else if (text === ")" && --depth === 0) break;
    }
    for (let k = at + 2; k < end; k += 1) claimed.add(k);
    if (end === at + 3 && tokens[at + 2]?.kind === TokenKind.String) return;
    const strings = tokens.slice(at + 2, end).filter((inner) => inner.kind === TokenKind.String);
    if (strings.some((inner) => namesKernel(inner.text))) reaches.push({ line: token.line, what: "reaches the kernel by a computed import" });
  });
  tokens.forEach((token, at) => {
    if (token.kind !== TokenKind.String || claimed.has(at) || !token.text.includes("kernel/dist") || tokens[at - 1]?.text === "from") return;
    reaches.push({ line: token.line, what: "names the built kernel, which a computed import can load" });
  });
  return reaches;
}

const lineOf = (text: string, index: number): number => text.slice(0, index).split("\n").length;

/** Block and line comments blanked, so a statement quoted in prose is no statement; line numbers stay. */
const withoutComments = (text: string): string =>
  text.replace(/\/\*[\s\S]*?\*\//gu, (comment) => comment.replace(/[^\n]/gu, " ")).replace(/(^|[^:"'])\/\/[^\n]*/gu, "$1");

/**
 * The `guard-exception(16)` mark excusing the statement at `line` (1-based) of `lines`: on that line or in the `//`
 * comment block right above it; `null` when there is none, else `"ok"` or why the mark excuses nothing.
 */
function markVerdict(lines: readonly string[], line: number, dynamicOnly: (code: string) => boolean, declared: (name: string) => boolean):
  string | null {
  const candidates = [lines[line - 1] ?? ""];
  for (let at = line - 2; at >= 0 && /^\s*\/\//u.test(lines[at] ?? ""); at -= 1) candidates.push(lines[at] ?? "");
  const mark = candidates.map((text) => /\/\/.*guard-exception\(16\):\s*(.*)$/u.exec(text)?.[1]).find((found) => found !== undefined);
  if (mark === undefined) return null;
  const [, kind = "", cited = "", reason = ""] = /^(harness|dynamic-only|lean-law)\b\s*(\S*?):\s*(.*)$/u.exec(mark.trim()) ?? [];
  if (kind === "" || reason.trim().length < 10) {
    return `carries a malformed guard-exception(16) mark: "<class>: <reason>", the class harness, dynamic-only <code> or lean-law <Lean.Name>`;
  }
  const citation = cited.replace(/^`|`$/gu, "");
  if (kind === "harness") return citation === "" ? "ok" : `cites ${citation}, but a harness mark cites nothing`;
  if (kind === "dynamic-only") {
    return dynamicOnly(citation) ? "ok" : `cites runtime refusal "${citation}", which guard 20 classifies at no dynamic-only site`;
  }
  return declared(citation) ? "ok" : `cites Lean law ${citation}, which no Lean declaration under Kernel carries`;
}

/**
 * The modules `starts` import by a relative specifier, transitively, each read once: a module `admits` refuses is neither
 * listed nor followed. A specifier that names the kernel is a reach, never a local module; one that resolves to no file
 * is skipped, as the type checker reports it.
 */
export function localImportClosure(
  root: string, starts: ReadonlyArray<Readonly<{ file: string; text: string }>>, admits: (file: string) => boolean,
): { file: string; text: string }[] {
  const texts = new Map(starts.map(({ file, text }) => [file, text]));
  const found = new Map<string, { file: string; text: string }>();
  const queue = starts.map(({ file, text }) => ({ file, text }));
  for (let next = queue.shift(); next !== undefined; next = queue.shift()) {
    for (const match of withoutComments(next.text).matchAll(localSpecifier)) {
      const specifier = match[1] ?? match[2] ?? "";
      if (specifierOnly.test(specifier)) continue;
      const joined = path.posix.normalize(path.posix.join(path.posix.dirname(next.file), specifier)).replace(/\.js$/u, ".ts");
      const file = [joined, `${joined}.ts`].find((candidate) => /\.tsx?$/u.test(candidate) && existsSync(path.join(root, candidate)));
      if (file === undefined || found.has(file) || !admits(file)) continue;
      const module = { file, text: texts.get(file) ?? readFileSync(path.join(root, file), "utf8") };
      found.set(file, module);
      queue.push(module);
    }
  }
  return [...found.values()].sort((left, right) => (left.file < right.file ? -1 : left.file > right.file ? 1 : 0));
}

/** The support modules of the unit tests `tests`: a support module's reach is its importing test's, so it answers to the
 * same rule. The kernel's sources and the unit tests themselves are no support module. */
const supportModules = (root: string, tests: ReadonlyArray<Readonly<{ file: string; text: string }>>): { file: string; text: string }[] =>
  localImportClosure(root, tests, (file) => !file.startsWith("packages/kernel/src/") && !isUnitTest(file));

/**
 * Whether the test `file` (repository-relative, `text` its source) imports `pairedHelper`, itself or through its relative
 * imports, transitively: the pairing replay selects a differential unit test by it, as guard 16 reads a support module's
 * reach as its test's.
 */
export function reachesPairedHelper(root: string, file: string, text: string): boolean {
  return localImportClosure(root, [{ file, text }], (module) => !module.startsWith("packages/kernel/src/"))
    .some((module) => module.file === pairedHelper);
}

/** A relative module specifier of a static or side-effect import, a re-export, or a literal dynamic import or `require`. */
const localSpecifier = /(?:\bfrom\s*|^[ \t]*import\s*)["'](\.{1,2}\/[^"']+)["']|\b(?:import|require)\s*\(\s*["'](\.{1,2}\/[^"']+)["']\s*\)/gmu;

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
  let dynamic: ReadonlySet<string> | null = null;
  const dynamicOnly = (code: string): boolean => (dynamic ??= dynamicOnlyCodes(tree)).has(code);
  let declarations: ReadonlySet<string> | null = null;
  const declared = (name: string): boolean => {
    declarations ??= new Set(tree.lean.flatMap((source) => leanDeclarations(source.tokens).map((declaration) => declaration.qualified)));
    return name.startsWith("Kernel.") && declarations.has(name);
  };
  const findings: string[] = [];
  for (const { file, text } of [...tests, ...supportModules(tree.root, tests)]) {
    const code = withoutComments(text);
    const lines = text.split("\n");
    /** The finding for a reach at `line`, `null` when a well-formed mark of a differential unit test excuses it. */
    const reach = (line: number, what: string): string | null => {
      const verdict = markVerdict(lines, line, dynamicOnly, declared);
      if (verdict === "ok" && file.startsWith("packages/differential/test/")) return null;
      const why = verdict === null || verdict === "ok" ? "" : `, and ${verdict}`;
      return `G16 ${file}:${line}: ${what}${verdict === "ok" ? ", and a kernel unit test takes no guard-exception(16) mark" : why}`;
    };
    for (const match of code.matchAll(dynamicReach)) {
      const found = reach(lineOf(code, match.index), "reaches the kernel by a dynamic import");
      if (found !== null) findings.push(found);
    }
    for (const { line, what } of computedReaches(tokenizeTypeScript(text).tokens)) {
      const found = reach(line, what);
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
