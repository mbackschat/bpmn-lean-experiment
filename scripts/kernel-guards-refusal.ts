/**
 * Admission refusal tests (guard 12), refusal parity (guard 20) and shape sufficiency (guard 21) of
 * docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation.
 *
 * Guard 21 has two halves. {@link rowFixtureFindings} needs no build and runs in the fast suite; the decoders of
 * {@link shapeSufficiencyFindings} are parameters because a TypeScript decode needs the built kernel and a Lean decode
 * `kernelRun --decode`, so `packages/differential/test/row-fixtures.integration-test.ts` runs them in the oracle's lane.
 * The fixtures are generated (`scripts/row-fixtures.ts`).
 */
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";

import { landedStages } from "./shape-ledger.ts";

import {
  closeOf,
  emptyInputFinding,
  finding,
  isJustified,
  isLeanExecutable,
  leanDeclarations,
  optionRecord,
  optionsFile,
  TokenKind,
  typeScriptEnums,
  type KernelTree,
  type Source,
  type Token,
} from "./kernel-guard-scan.ts";

type RefusalCode = Readonly<{ code: string; source: Source; line: number }>;

/**
 * The IL modules that own a type's refusal codes, which every admission site of the type returns through one total
 * function (`UnreadExpression.refusal`, `unreadExpressionRefusal`), so their codes are admission codes too.
 */
export const refusalOwnerFiles: ReadonlyArray<string> = ["Kernel/IL/Types/Expression.lean", "packages/kernel/src/il/types/expression.ts"];

function isAdmissionModule(file: string): boolean {
  return /^Kernel\/Admission\//u.test(file) || /^packages\/kernel\/src\/admission\//u.test(file) || refusalOwnerFiles.includes(file);
}

/** `Kernel.AdmissionRegistry`'s pair, whose program-level checks return admission codes beside the admission modules'. */
export function isAdmissionRegistry(file: string): boolean {
  return file === "Kernel/AdmissionRegistry.lean" || file === "packages/kernel/src/admission-registry.ts";
}

/** Every stable code a Lean or TypeScript admission module, or the modules `scanned` selects, can return. */
export function admissionCodes(tree: KernelTree, scanned: (file: string) => boolean = isAdmissionModule): RefusalCode[] {
  const codes: RefusalCode[] = [];
  for (const source of [...tree.lean, ...tree.typeScript]) {
    if (!scanned(source.file)) continue;
    const { tokens } = source;
    for (let i = 0; i < tokens.length; i += 1) {
      const token = tokens[i];
      if (token?.kind !== TokenKind.String || !/^[a-zA-Z][\w-]*(?:[.-][\w-]+)+$/u.test(token.text)) continue;
      codes.push({ code: token.text, source, line: token.line });
    }
  }
  return codes;
}

export function readerCodes(tree: KernelTree): RefusalCode[] {
  const refusal = typeScriptEnums(tree.reader).get("ReadRefusalCode");
  if (refusal === undefined) return [];
  const source = tree.reader.find((candidate) => candidate.file === refusal.file);
  if (source === undefined) return [];
  return [...refusal.members.values()].map((code) => ({ code, source, line: refusal.line }));
}

/** A reader code's prefixes that mark a parse, preservation or unknown-source refusal (ARCHITECTURE-SPEC guard 12). */
const readerPrefixes: ReadonlyArray<string> = ["source.", "parser.", "reader.unknown"];

/**
 * Guard 12's reader-code scan: `bpmn-source` refuses only parse, preservation and unknown source, so every
 * `ReadRefusalCode` value begins `source.`, `parser.` or `reader.unknown`, or is also an admission code (a shape the
 * reader cannot carry that admission names alike). Any other is a semantic refusal the reader took from admission.
 */
export function readerCodeFindings(tree: KernelTree): string[] {
  const codes = readerCodes(tree);
  if (codes.length === 0) return [emptyInputFinding(12, "reader refusal codes")];
  const admitted = new Set(admissionCodes(tree).map(({ code }) => code));
  if (admitted.size === 0) return [emptyInputFinding(12, "admission refusal codes")];
  return codes.flatMap(({ code, source }) => {
    const line = source.tokens.find((token) => token.kind === TokenKind.String && token.text === code)?.line ?? 0;
    return readerPrefixes.some((prefix) => code.startsWith(prefix)) || admitted.has(code) || isJustified(source, line, 12)
      ? []
      : [finding(12, source, line, `reader code ${code} is semantic: it is neither a source, parser or unknown refusal nor an admission code`)];
  });
}

export const codecFiles: ReadonlyArray<string> = ["Kernel/IL/Codec.lean", "packages/kernel/src/il/codec.ts"];

/** The strict-decoding codes (`codec.*`) the Lean and TypeScript IL codecs declare. */
export function codecCodes(tree: KernelTree): RefusalCode[] {
  return [...tree.lean, ...tree.typeScript].filter((source) => codecFiles.includes(source.file)).flatMap((source) =>
    source.tokens.flatMap((token) =>
      token.kind === TokenKind.String && /^codec\.[A-Za-z]+$/u.test(token.text) ? [{ code: token.text, source, line: token.line }] : []));
}

/** Guard 12: every admission, reader and strict-decoding refusal code appears, quoted, in a test or test fixture. */
export function refusalTestFindings(tree: KernelTree): string[] {
  const codes = [...admissionCodes(tree), ...readerCodes(tree), ...codecCodes(tree)];
  if (codes.length === 0) return [emptyInputFinding(12, "admission or reader refusal codes")];
  if (tree.testFiles.length === 0) return [emptyInputFinding(12, "test files")];
  const corpus = tree.testFiles.map(({ text }) => text).join("\n");
  const seen = new Set<string>();
  return codes.flatMap(({ code, source, line }) => {
    if (seen.has(code)) return [];
    seen.add(code);
    return corpus.includes(`"${code}"`) || isJustified(source, line, 12) ? [] : [finding(12, source, line, `refusal code ${code} has no refusal test`)];
  });
}

/** A runtime `unsupported` site whose code the scan reads as a literal: a construction, a raising helper's call or a
 * code function's string. */
type RuntimeRefusal = Readonly<{ code: string; source: Source; line: number }>;

/** A construction whose code is not a literal: `parameter` is a raising helper's own parameter, `computed` an expression
 * that names a code function. */
type CodeSourceSite = Readonly<{ source: Source; line: number; kind: "parameter" | "computed"; declaration: string;
  parameterIndex: number; argument: readonly Token[] }>;

type UnsupportedScan = Readonly<{ literals: RuntimeRefusal[]; codeSources: CodeSourceSite[]; findings: string[] }>;

/** The IL codecs and the runner modules: a code they construct is decoded from the wire or encoded to it, never raised. */
function isWireModule(file: string): boolean {
  return /^Kernel\/(?:IL\/Codec|Run)(?:\.lean$|\/)/u.test(file) || /^packages\/kernel\/src\/(?:il\/codec|run)(?:\.ts$|\/)/u.test(file);
}

const leanAtomEnds = new Set(["then", "else", "with", "do", "fun", "if", "match", "let", "have", "pure", "return"]);

/** Explicit binder names of the Lean declaration starting at `tokenStart`, in order (implicit and instance binders skipped). */
function leanParameters(tokens: readonly Token[], declaration: Readonly<{ name: string; tokenStart: number }>): string[] {
  let i = tokens.findIndex((token, k) => k >= declaration.tokenStart && token.text === declaration.name) + 1;
  const names: string[] = [];
  while (i > 0 && ["(", "{", "[", "⦃"].includes(tokens[i]?.text ?? "")) {
    const close = closeOf(tokens, i);
    if (tokens[i]?.text === "(") {
      const group = tokens.slice(i + 1, close - 1);
      const colon = group.findIndex((token) => token.text === ":");
      names.push(...group.slice(0, colon < 0 ? group.length : colon).filter((token) => token.kind === TokenKind.Word).map((token) => token.text));
    }
    i = close;
  }
  return names;
}

type TypeScriptFunction = Readonly<{ name: string; index: number; parameters: readonly string[]; bodyStart: number; bodyEnd: number }>;

/** `function f(…)` and `const f = (…) =>` declarations of a TypeScript source, with parameter names and body token span. */
function typeScriptFunctions(tokens: readonly Token[]): TypeScriptFunction[] {
  const functions: TypeScriptFunction[] = [];
  tokens.forEach((token, i) => {
    const declared = token.text === "function" || (token.text === "const" && tokens[i + 2]?.text === "=");
    const name = tokens[i + 1];
    if (!declared || name?.kind !== TokenKind.Word) return;
    let open = token.text === "function" ? i + 2 : i + 3;
    if (tokens[open]?.text === "<") while (open < tokens.length && tokens[open]?.text !== ">") open += 1;
    if (tokens[open]?.text === ">") open += 1;
    if (tokens[open]?.text !== "(" || tokens[open]?.line !== token.line) return;
    const close = closeOf(tokens, open);
    const parameters: string[] = [];
    let depth = 0;
    for (let k = open + 1; k < close - 1; k += 1) {
      const text = tokens[k]?.text ?? "";
      if (["(", "[", "{", "<"].includes(text)) depth += 1;
      if ([")", "]", "}", ">"].includes(text)) depth -= 1;
      const previous = tokens[k - 1]?.text ?? "";
      if (depth === 0 && tokens[k]?.kind === TokenKind.Word && (k === open + 1 || previous === "," || previous === "...") && text !== "readonly") parameters.push(text);
    }
    const brace = tokens.findIndex((candidate, k) => k >= close && (candidate.text === "{" || candidate.text === "=>"));
    const bodyStart = tokens[brace]?.text === "{" ? brace : brace + 1;
    const bodyEnd = tokens[bodyStart]?.text === "{" ? closeOf(tokens, bodyStart) : bodyStart + 1;
    functions.push({ name: name.text, index: i, parameters, bodyStart, bodyEnd });
  });
  return functions;
}

/** Split a call's argument group (the `(` at `open`) at its top-level commas. */
function typeScriptArguments(tokens: readonly Token[], open: number): Token[][] {
  const close = closeOf(tokens, open);
  const args: Token[][] = [[]];
  let depth = 0;
  for (let k = open + 1; k < close - 1; k += 1) {
    const token = tokens[k];
    if (token === undefined) break;
    if (["(", "[", "{"].includes(token.text)) depth += 1;
    if ([")", "]", "}"].includes(token.text)) depth -= 1;
    if (depth === 0 && token.text === ",") args.push([]);
    else args.at(-1)?.push(token);
  }
  return args.filter((arg) => arg.length > 0);
}

/** The arguments of a Lean application whose head is `tokens[head]`: the atoms and bracket groups on its line. */
function leanArguments(tokens: readonly Token[], head: number): Token[][] {
  const args: Token[][] = [];
  let k = head + 1;
  while (k < tokens.length && tokens[k]?.line === tokens[head]?.line) {
    const token = tokens[k];
    if (token === undefined) break;
    if (["(", "⟨", "["].includes(token.text)) {
      const close = closeOf(tokens, k);
      args.push(tokens.slice(k, close));
      k = close;
      continue;
    }
    if (token.kind === TokenKind.Punct || leanAtomEnds.has(token.text)) break;
    args.push([token]);
    k += 1;
  }
  return args;
}

function enclosingLean(source: Source, index: number) {
  return leanDeclarations(source.tokens).find((declaration) => declaration.tokenStart <= index && index < declaration.tokenEnd);
}

/** Classify a non-literal Lean construction's code: a pass-through of a code an earlier pattern on its line bound, the
 * enclosing declaration's own parameter, or a computed expression. */
function leanCodeSource(source: Source, at: number, findings: string[], sites: CodeSourceSite[]): void {
  const { tokens } = source;
  const token = tokens[at];
  const next = tokens[at + 1];
  if (token === undefined || next === undefined || next.text === "_") return;
  const line = token.line;
  const sameLine = (k: number): boolean => tokens[k]?.line === line;
  if (next.kind === TokenKind.Word && !next.text.includes(".")) {
    let before = at - 1;
    let pattern = false;
    while (before >= 0 && sameLine(before)) { if (tokens[before]?.text === "|") pattern = true; before -= 1; }
    let after = at + 2;
    let arrow = false;
    while (after < tokens.length && sameLine(after)) { if (tokens[after]?.text === "=>") arrow = true; after += 1; }
    if (pattern && arrow) return;
    for (let k = at - 1; k >= 0 && sameLine(k); k -= 1) {
      if ((tokens[k]?.text ?? "").endsWith("unsupported") && tokens[k + 1]?.text === next.text) return;
    }
    const declaration = enclosingLean(source, at);
    const index = declaration === undefined ? -1 : leanParameters(tokens, declaration).indexOf(next.text);
    if (declaration !== undefined && index >= 0) {
      sites.push({ source, line, kind: "parameter", declaration: declaration.name, parameterIndex: index, argument: [next] });
      return;
    }
    if (!isWireModule(source.file)) findings.push(finding(20, source, line, `runtime unsupported code ${next.text} is neither a literal, a matched code nor a parameter`));
    return;
  }
  if (isWireModule(source.file)) return;
  const argument = next.text === "(" ? tokens.slice(at + 1, closeOf(tokens, at + 1)) : [next];
  sites.push({ source, line, kind: "computed", declaration: "", parameterIndex: -1, argument });
}

/** The code argument of a TypeScript construction at `Unsupported` (`tokens[at]`), or `null` where the occurrence is a
 * case label, comparison, record key or type. */
function typeScriptConstruction(tokens: readonly Token[], at: number): Token[] | null | "unknown" {
  const [p5, p4, p3, next] = [tokens[at - 5]?.text, tokens[at - 4]?.text, tokens[at - 3]?.text, tokens[at + 1]?.text];
  if (p3 === "case" || p3 === "===" || p3 === "!==" || next === "===" || next === "!==") return null;
  if (p3 === "[" && next === "]") return null;
  if (p3 === "|" || next === ";" || next === "|" || (p3 === ":" && p5 === "readonly")) return null;
  let callee = at - 4;
  if (tokens[callee]?.text === ">") while (callee > 0 && tokens[callee]?.text !== "<") callee -= 1;
  if (tokens[callee]?.text === "<") callee -= 1;
  if (p3 === "(" && tokens[callee]?.text === "failed" && next === ",") return typeScriptArguments(tokens, at - 3)[1] ?? [];
  if (p3 === ":" && p4 === "tag" && p5 === "{" && next === ",") return objectCode(tokens, at + 2);
  return "unknown";
}

/** The value of a `code` property starting at `tokens[at]`, its shorthand included. */
function objectCode(tokens: readonly Token[], at: number): Token[] {
  if (tokens[at]?.text !== "code") return [];
  if (tokens[at + 1]?.text !== ":") return [tokens[at] as Token];
  const value: Token[] = [];
  let depth = 0;
  for (let k = at + 2; k < tokens.length; k += 1) {
    const token = tokens[k] as Token;
    if (depth === 0 && (token.text === "," || token.text === "}")) break;
    if (["(", "[", "{"].includes(token.text)) depth += 1;
    if ([")", "]", "}"].includes(token.text)) depth -= 1;
    value.push(token);
  }
  return value;
}

function typeScriptCodeSource(source: Source, at: number, argument: readonly Token[], findings: string[], sites: CodeSourceSite[]): RuntimeRefusal | null {
  const { tokens } = source;
  const line = tokens[at]?.line ?? 0;
  const [first] = argument;
  if (argument.length === 1 && first?.kind === TokenKind.String) return { code: first.text, source, line };
  if (isWireModule(source.file)) return null;
  const words = argument.map((token) => token.text);
  if (argument.length >= 3 && words.at(-1) === "code" && words.at(-2) === ".") {
    const window = tokens.filter((token) => token.line <= line && token.line >= line - 3);
    if (window.some((token, k) => token.text.toLowerCase() === "unsupported" && window[k - 1]?.text === ".")) return null;
  }
  if (argument.length === 1 && first?.kind === TokenKind.Word) {
    const enclosing = typeScriptFunctions(tokens).filter((candidate) => candidate.index < at).at(-1);
    const index = enclosing?.parameters.indexOf(first.text) ?? -1;
    if (enclosing !== undefined && index >= 0) {
      sites.push({ source, line, kind: "parameter", declaration: enclosing.name, parameterIndex: index, argument });
      return null;
    }
  }
  if (argument.some((token, k) => token.kind === TokenKind.Word && argument[k + 1]?.text === "(")) {
    sites.push({ source, line, kind: "computed", declaration: "", parameterIndex: -1, argument });
    return null;
  }
  findings.push(finding(20, source, line, `runtime unsupported code ${words.join("")} is neither a literal, a matched code, a parameter nor a code function's answer`));
  return null;
}

/**
 * Every runtime `unsupported` construction of both kernels. Lean: a name ending in `unsupported` (`.unsupported`,
 * `Failure.unsupported`, `Halt.unsupported`) applied to its code. TypeScript: `failed(<Tag>.Unsupported, code)`, the
 * object literal `{ tag: <Tag>.Unsupported, code }` and JUEL's stop `{ unsupported: true, code }`; any other use of a
 * `<Tag>.Unsupported` member than a case label, comparison, record key or type is a finding, so a new construction form
 * cannot pass unseen. A `Laws` or `Proofs` module names outcomes and never answers one, so it is not read; the IL codecs
 * and the runner modules only decode or encode a code, so their non-literal constructions are not read either.
 */
function unsupportedScan(tree: KernelTree): UnsupportedScan {
  const literals: RuntimeRefusal[] = [];
  const codeSources: CodeSourceSite[] = [];
  const findings: string[] = [];
  for (const source of tree.lean.filter((lean) => isLeanExecutable(lean.file))) {
    const { tokens } = source;
    tokens.forEach((token, i) => {
      if (token.kind !== TokenKind.Word || !(token.text === ".unsupported" || token.text.endsWith(".unsupported"))) return;
      if (["def", "abbrev"].includes(tokens[i - 1]?.text ?? "")) return;
      const next = tokens[i + 1];
      if (next?.kind === TokenKind.String) literals.push({ code: next.text, source, line: token.line });
      else leanCodeSource(source, i, findings, codeSources);
    });
  }
  for (const source of tree.typeScript) {
    const { tokens } = source;
    tokens.forEach((token, i) => {
      let argument: Token[] | null | "unknown" = null;
      if (token.text === "Unsupported" && tokens[i - 1]?.text === "." && tokens[i - 2]?.kind === TokenKind.Word) argument = typeScriptConstruction(tokens, i);
      else if (token.text === "unsupported" && tokens[i + 1]?.text === ":" && tokens[i + 2]?.text === "true" && tokens[i + 3]?.text === ",") argument = objectCode(tokens, i + 4);
      if (argument === null) return;
      if (argument === "unknown") {
        if (!isWireModule(source.file)) findings.push(finding(20, source, token.line, `unrecognized use of ${tokens[i - 2]?.text}.Unsupported: neither a construction, a case, a comparison nor a type`));
        return;
      }
      const literal = typeScriptCodeSource(source, i, argument, findings, codeSources);
      if (literal !== null) literals.push(literal);
    });
  }
  return { literals, codeSources, findings };
}

function leanModuleOf(file: string): string {
  return file.replace(/\.lean$/u, "").replaceAll("/", ".");
}

/** `file` and the executable Lean modules that import it, directly or through others. */
function leanImporters(tree: KernelTree, file: string): Source[] {
  const sources = tree.lean.filter((lean) => isLeanExecutable(lean.file));
  const imports = new Map(sources.map((source) => [source.file, source.tokens.flatMap((token, i) =>
    token.text === "import" && source.tokens[i + 1]?.kind === TokenKind.Word ? [source.tokens[i + 1]?.text ?? ""] : [])]));
  const reached = new Set([leanModuleOf(file)]);
  for (let grown = true; grown;) {
    grown = false;
    for (const source of sources) {
      const module = leanModuleOf(source.file);
      if (!reached.has(module) && (imports.get(source.file) ?? []).some((imported) => reached.has(imported))) { reached.add(module); grown = true; }
    }
  }
  return sources.filter((source) => reached.has(leanModuleOf(source.file)));
}

/** `file` and the TypeScript modules that import `name` from it. */
function typeScriptImporters(tree: KernelTree, file: string, name: string): Source[] {
  return tree.typeScript.filter((source) => source.file === file || source.tokens.some((token, i) => {
    if (token.text !== "import") return false;
    const from = source.tokens.findIndex((candidate, k) => k > i && candidate.text === "from");
    const specifier = source.tokens[from + 1];
    if (specifier?.kind !== TokenKind.String || !source.tokens.slice(i, from).some((candidate) => candidate.text === name)) return false;
    return path.posix.join(path.posix.dirname(source.file), specifier.text).replace(/\.js$/u, ".ts") === file;
  }));
}

/** The literal codes the callers of a raising helper pass at its code parameter; a call passing anything else is a finding. */
function helperCalls(tree: KernelTree, site: CodeSourceSite, findings: string[]): RuntimeRefusal[] {
  const { source, declaration: name, parameterIndex } = site;
  const calls: RuntimeRefusal[] = [];
  const unseen = (at: Source, line: number, why: string): void => {
    findings.push(finding(20, at, line, `a call of the raising helper ${name} ${why}, so the guard cannot see its code`));
  };
  if (source.file.endsWith(".lean")) {
    // A helper named like the constructor (`Halt.unsupported`) is called through the very names the scan reads.
    if (name === "unsupported" || name.endsWith(".unsupported")) return [];
    for (const caller of leanImporters(tree, source.file).filter((importer) => !isWireModule(importer.file))) {
      caller.tokens.forEach((token, i) => {
        if (token.kind !== TokenKind.Word || (token.text !== name && !(token.text.endsWith(`.${name}`) && !token.text.startsWith(".")))) return;
        if (["def", "abbrev"].includes(caller.tokens[i - 1]?.text ?? "")) return;
        const argument = leanArguments(caller.tokens, i)[parameterIndex];
        if (argument?.length === 1 && argument[0]?.kind === TokenKind.String) calls.push({ code: argument[0].text, source: caller, line: token.line });
        else unseen(caller, token.line, "passes no literal code");
      });
    }
    return calls;
  }
  for (const caller of typeScriptImporters(tree, source.file, name)) {
    const { tokens } = caller;
    let importEnd = -1;
    tokens.forEach((token, i) => {
      if (token.text === "import") importEnd = tokens.findIndex((candidate, k) => k > i && candidate.text === "from");
      if (i <= importEnd || token.text !== name || token.kind !== TokenKind.Word) return;
      if ([".", "function", "const", "readonly"].includes(tokens[i - 1]?.text ?? "")) return;
      if (tokens[i + 1]?.text === ":" && ["{", ","].includes(tokens[i - 1]?.text ?? "")) return;
      let open = i + 1;
      if (tokens[open]?.text === "<") while (open < tokens.length && tokens[open]?.text !== ">") open += 1;
      if (tokens[open]?.text === ">") open += 1;
      if (tokens[open]?.text !== "(") { unseen(caller, token.line, "is a reference, not a call"); return; }
      const argument = typeScriptArguments(tokens, open)[parameterIndex];
      if (argument?.length === 1 && argument[0]?.kind === TokenKind.String) calls.push({ code: argument[0].text, source: caller, line: token.line });
      else unseen(caller, token.line, "passes no literal code");
    });
  }
  return calls;
}

/** The string literals of the code function `name` (a Lean declaration whose qualified name ends with it, or a
 * TypeScript function of that name) when the site's argument applies it; `null` when it does not resolve. */
function codeFunctionCodes(tree: KernelTree, site: CodeSourceSite, name: string): RuntimeRefusal[] | null {
  const last = name.slice(name.lastIndexOf(".") + 1);
  if (site.source.file.endsWith(".lean")) {
    if (!site.argument.some((token) => token.kind === TokenKind.Word && (token.text === last || token.text.endsWith(`.${last}`)))) return null;
    const found = tree.lean.filter((lean) => isLeanExecutable(lean.file)).flatMap((source) => leanDeclarations(source.tokens)
      .filter((declaration) => declaration.qualified === name || declaration.qualified.endsWith(`.${name}`))
      .map((declaration) => ({ source, start: declaration.tokenStart, end: declaration.tokenEnd })));
    if (found.length !== 1) return null;
    const [{ source, start, end }] = found as [{ source: Source; start: number; end: number }];
    return source.tokens.slice(start, end).flatMap((token) => (token.kind === TokenKind.String ? [{ code: token.text, source, line: token.line }] : []));
  }
  if (!site.argument.some((token) => token.text === name)) return null;
  const found = tree.typeScript.flatMap((source) => typeScriptFunctions(source.tokens).filter((candidate) => candidate.name === name).map((fn) => ({ source, fn })));
  if (found.length !== 1) return null;
  const [{ source, fn }] = found as [{ source: Source; fn: TypeScriptFunction }];
  return source.tokens.slice(fn.bodyStart, fn.bodyEnd).flatMap((token) => (token.kind === TokenKind.String ? [{ code: token.text, source, line: token.line }] : []));
}

/** `message.nameExpression` and `message-name-expression` are one shape: runtime and admission spell codes apart. */
function normalizeCode(code: string): string {
  return code.replace(/[-._]/gu, "").toLowerCase();
}

type Mark = Readonly<{ label: string | null; reason: string }>;

const markPattern = /dynamic-only(?:\(([^)]*)\))?:(.*)$/iu;

/** The nearest mark on a site's line or in the comment block directly above it. */
function markAt(source: Source, line: number): Mark | null {
  for (let at = line; at === line || source.comments.has(at); at -= 1) {
    const match = markPattern.exec(source.comments.get(at) ?? "");
    if (match !== null) return { label: match[1]?.trim() ?? null, reason: (match[2] ?? "").replace(/-\/\s*$|\*\/\s*$/u, "").trim() };
  }
  return null;
}

/** The AD5 classes of a dynamic-only code (docs/REWRITE-2-PROPOSAL.md, AD5). */
export const dynamicOnlyClasses: ReadonlyArray<string> = ["capacity", "extension", "interpretation", "mechanism"];

/** The owners a mark may name: the register's entry headings and the stage keys of PLAN's stage table; `landed` are the
stages that have landed, which owe nothing, so a mark naming one promises work no plan carries. */
function owners(root: string): Readonly<{ register: Set<string>; stages: Set<string>; landed: Set<string> }> {
  const read = (file: string): string => (existsSync(path.join(root, file)) ? readFileSync(path.join(root, file), "utf8") : "");
  const register = new Set([...read("docs/CIB-BPMN-RELATION-REGISTER.md").matchAll(/^#{2,4} (CIB-(?:INT|EXT|LIM|DEV|CFG|OP|AGR)-\d{4})\b/gmu)].map((match) => match[1] ?? ""));
  const stages = new Set<string>();
  let inTable = false;
  for (const row of read("docs/PLAN.md").split("\n")) {
    if (/^\| Stage \| Content/u.test(row)) { inTable = true; continue; }
    if (!inTable) continue;
    if (!row.startsWith("|")) break;
    const key = /^\| ([A-Z][0-9A-Za-z]*)\b/u.exec(row)?.[1];
    if (key !== undefined) stages.add(key);
  }
  return { register, stages, landed: landedStages(read("docs/PLAN.md")) };
}

type Classified = Readonly<{ code: string; source: Source; line: number; dynamicClass: string; owner: string | null }>;

/** The checks of one dynamic-only literal site's mark: a class, an owner where the class needs one, and the owner resolves. */
function classifySite(site: RuntimeRefusal, known: ReturnType<typeof owners>, findings: string[]): Classified | null {
  const { code, source, line } = site;
  const fail = (why: string): null => { findings.push(finding(20, source, line, `runtime unsupported "${code}" ${why}`)); return null; };
  const mark = markAt(source, line);
  if (mark === null) return fail("has no admission refusal and no dynamic-only mark");
  if (mark.reason === "") return fail("has a dynamic-only mark with no reason");
  if (mark.label === null) return fail("has a dynamic-only mark with no class: dynamic-only(<class>[ <owner>]): <reason>");
  const [dynamicClass = "", owner = null, ...rest] = mark.label.split(/\s+/u);
  if (dynamicClass === "via") return fail("is a literal code, so its mark gives a class, not a via");
  if (!dynamicOnlyClasses.includes(dynamicClass)) return fail(`has a dynamic-only mark with the unknown class ${dynamicClass}`);
  if (rest.length > 0) return fail(`has a dynamic-only mark with more than a class and an owner: ${mark.label}`);
  if (owner === null) return dynamicClass === "capacity" ? { code, source, line, dynamicClass, owner } : fail(`is ${dynamicClass} and its mark names no owner`);
  const stage = /^PLAN:(\S+)$/u.exec(owner)?.[1];
  if (stage !== undefined && known.landed.has(stage)) return fail(`names the owner ${owner}, a stage that has landed`);
  const resolved = stage === undefined ? known.register.has(owner) : known.stages.has(stage);
  return resolved ? { code, source, line, dynamicClass, owner } : fail(`names the owner ${owner}, which is neither a register entry nor a PLAN stage`);
}

type DynamicOnlyAnalysis = Readonly<{ findings: string[]; classified: Classified[]; constructions: number }>;

function dynamicOnlyAnalysis(tree: KernelTree): DynamicOnlyAnalysis {
  const scan = unsupportedScan(tree);
  const findings = [...scan.findings];
  const sites = [...scan.literals];
  for (const site of scan.codeSources) {
    const mark = markAt(site.source, site.line);
    const via = /^via\s+(\S+)$/u.exec(mark?.label ?? "")?.[1];
    const expected = site.kind === "parameter" ? site.declaration : via;
    if (mark === null || mark.reason === "" || via === undefined || via !== expected) {
      const name = site.kind === "parameter" ? `the raising helper ${site.declaration}` : "the code function it applies";
      findings.push(finding(20, site.source, site.line, `runtime unsupported with a non-literal code needs a dynamic-only(via <name>): <reason> mark naming ${name}`));
      continue;
    }
    const codes = site.kind === "parameter" ? helperCalls(tree, site, findings) : codeFunctionCodes(tree, site, via);
    if (codes === null) findings.push(finding(20, site.source, site.line, `the code function ${via} does not resolve to one declaration that the site applies`));
    else sites.push(...codes);
  }
  const unique = [...new Map(sites.map((site) => [`${site.source.file}:${site.line}:${site.code}`, site])).values()];
  const admitted = new Set(admissionCodes(tree).map(({ code }) => normalizeCode(code)));
  const known = owners(tree.root);
  const classified = unique.filter(({ code }) => !admitted.has(normalizeCode(code))).flatMap((site) => classifySite(site, known, findings) ?? []);
  const byCode = new Map<string, Classified[]>();
  for (const site of classified) byCode.set(site.code, [...(byCode.get(site.code) ?? []), site]);
  for (const [code, group] of byCode) {
    const classes = [...new Set(group.map((site) => site.dynamicClass))];
    if (classes.length <= 1) continue;
    const [first] = group as [Classified];
    findings.push(finding(20, first.source, first.line, `"${code}" has one class per code, but its sites say ${group.map((site) => `${site.dynamicClass} (${site.source.file}:${site.line})`).join(", ")}`));
  }
  return { findings, classified, constructions: sites.length + scan.codeSources.length };
}

/**
 * Guard 20: a static shape never fails mid-run, so every runtime `unsupported` code has an admission refusal or is
 * marked at its site `dynamic-only(<class>[ <owner>]): <reason>`, AD5's inventory living in the marks themselves.
 *
 * - `<class>` is `capacity`, `extension`, `interpretation` or `mechanism`, one per code across every site of both
 *   kernels. `<owner>`, optional only for `capacity`, is a register entry heading (`CIB-LIM-0010`) or `PLAN:<stage>`,
 *   where `<stage>` is the first word of a first-column cell of PLAN's stage table (`| A3 value domain |` gives `A3`).
 * - A construction whose code is no literal names its code source in `dynamic-only(via <name>): <reason>`, so the codes
 *   it raises stay visible. When the code is the enclosing declaration's own parameter, `<name>` is that raising helper
 *   (`limit`, `copy`), whose every call, found in its module and the modules importing it, must pass a literal there;
 *   each call is a site. Otherwise `<name>` is the code function the code expression applies (`contestCode`,
 *   `Code.dynamic`), and each string literal of its body is a site, marked where it is written. A code matched from
 *   another `unsupported` and raised again (`| .unsupported code => .error (.unsupported code)`, or TypeScript's
 *   `x.code` under a `.Unsupported` test within three lines) needs no mark: its literal is a site where it was raised.
 * - The trap: a mark is the nearest one on the site's line or in the comment block directly above, so a block that
 *   carries two marks gives each site the one closest to it.
 */
export function refusalParityFindings(tree: KernelTree): string[] {
  const scan = unsupportedScan(tree);
  if (scan.literals.length === 0) return [emptyInputFinding(20, "runtime unsupported codes")];
  if (admissionCodes(tree).length === 0) return [emptyInputFinding(20, "admission refusal codes")];
  return dynamicOnlyAnalysis(tree).findings;
}

/** The runtime `unsupported` codes guard 20 classifies at a `dynamic-only` site, which guard 16's `dynamic-only` marks cite. */
export function dynamicOnlyCodes(tree: KernelTree): ReadonlySet<string> {
  return new Set(dynamicOnlyAnalysis(tree).classified.map((site) => site.code));
}

/** Guard 20's report: the dynamic-only inventory, one line per code with its class, owners and site count. */
export function dynamicOnlyReport(tree: KernelTree): string[] {
  const { classified } = dynamicOnlyAnalysis(tree);
  const codes = new Map<string, { dynamicClass: string; owners: Set<string>; sites: number }>();
  for (const site of classified) {
    const entry = codes.get(site.code) ?? { dynamicClass: site.dynamicClass, owners: new Set<string>(), sites: 0 };
    if (site.owner !== null) entry.owners.add(site.owner);
    entry.sites += 1;
    codes.set(site.code, entry);
  }
  const counts = dynamicOnlyClasses.map((dynamicClass) => `${dynamicClass} ${[...codes.values()].filter((entry) => entry.dynamicClass === dynamicClass).length}`);
  const rank = (dynamicClass: string): number => dynamicOnlyClasses.indexOf(dynamicClass);
  const lines = [...codes].sort(([a, x], [b, y]) => rank(x.dynamicClass) - rank(y.dynamicClass) || (a < b ? -1 : a > b ? 1 : 0))
    .map(([code, entry]) => `dynamic-only ${code}: ${entry.dynamicClass} ${[...entry.owners].sort().join(", ") || "-"} (${entry.sites} sites)`);
  return [`dynamic-only codes: ${codes.size} (${counts.join(", ")})`, ...lines];
}

export const orderTableFiles: readonly [string, string] = ["Kernel/Admission/Profile.lean", "packages/kernel/src/admission/profile.ts"];

/** The code of `unclaimed`, in both tables: what refuses a value beside `orderInvariant` that has no code of its own. */
const unclaimedCode = "profile.branchSchedule.orderInvariant";

/** The fields whose values every schedule admits, for the reason `orderClasses` states. */
const everySchedule: ReadonlySet<string> = new Set(["branchSchedule", "abnormalScopeEnd", "interruptedScopeEnd"]);

/** The refusal code an entry's tokens give: its own string, the shared one it names as `unclaimed`, or `null`. */
const orderCode = (entry: readonly Token[]): string | null =>
  entry.find((token) => token.kind === TokenKind.String)?.text ?? (entry.some((token) => token.text === "unclaimed") ? unclaimedCode : null);

/** One entry of the run-order table: the option field and value it selects, and its refusal code, `null` for a value
 * admitted under every schedule (`everySchedule`). */
type OrderEntry = Readonly<{ field: string; value: string; code: string | null; line: number }>;

/** The entries of `orderClasses` in the Lean admission module: each `⟨(·.<field> == .<value>), …⟩` (or `matches` for a
 * value with arguments), or, for a guarded type no equality may test, `⟨(match ·.<field> with | … | .<value> => true …),
 * …⟩`, its value the one alternative answering `true`; its code the string it carries. */
function leanOrderEntries(source: Source): OrderEntry[] | null {
  const table = leanDeclarations(source.tokens).find((declaration) => declaration.name === "orderClasses");
  if (table === undefined) return null;
  const entries: OrderEntry[] = [];
  const tokens = source.tokens.slice(table.tokenStart, table.tokenEnd);
  for (let i = 0; i < tokens.length; i += 1) {
    if (tokens[i]?.text !== "⟨") continue;
    const close = closeOf(tokens, i);
    const entry = tokens.slice(i, close);
    const dotted = entry.filter((token) => token.kind === TokenKind.Word && token.text.startsWith("."));
    const selected = entry.some((token) => token.text === "match")
      ? entry.find((token, k) => token.text.startsWith(".") && entry[k + 1]?.text === "=>" && entry[k + 2]?.text === "true")
      : dotted[1];
    entries.push({ field: dotted[0]?.text.slice(1) ?? "", value: selected?.text.slice(1) ?? "", code: orderCode(entry),
      line: tokens[i]?.line ?? table.line });
    i = close - 1;
  }
  return entries;
}

/** The entries of the TypeScript `orderClasses`: each `selected.<field>[.tag] === <Enum>.<Member>`, or, for a guarded type
 * no equality may test, a `switch (selected.<field>)` whose `case <Enum>.<Member>: return true` names it; the member read
 * as the enum's wire value. */
function typeScriptOrderEntries(source: Source, tree: KernelTree): OrderEntry[] | null {
  const tokens = source.tokens;
  const at = tokens.findIndex((token, i) => token.text === "orderClasses" && tokens[i - 1]?.text === "const");
  if (at < 0) return null;
  const assign = tokens.findIndex((token, i) => i > at && token.text === "=");
  const open = tokens.findIndex((token, i) => i > assign && token.text === "[");
  const enums = typeScriptEnums(tree.typeScript);
  const entries: OrderEntry[] = [];
  const list: readonly Token[] = tokens.slice(open, closeOf(tokens, open));
  for (let i = 1; i < list.length; i += 1) {
    if (list[i]?.text !== "{") continue;
    const close = closeOf(list, i);
    const entry = list.slice(i, close);
    const read = entry.findIndex((token, k) => token.text === "selected" && entry[k + 1]?.text === ".");
    const compare = entry.findIndex((token) => token.text === "===");
    const chosen = entry.findIndex((token, k) => token.text === "case" && entry[k + 4]?.text === ":" && entry[k + 5]?.text === "return" &&
      entry[k + 6]?.text === "true");
    const named = compare >= 0 ? compare + 1 : chosen >= 0 ? chosen + 1 : -1;
    const member = named < 0 ? undefined : enums.get(entry[named]?.text ?? "")?.members.get(entry[named + 2]?.text ?? "");
    entries.push({ field: entry[read + 2]?.text ?? "", value: member ?? "", code: orderCode(entry), line: list[i]?.line ?? 0 });
    i = close - 1;
  }
  return entries;
}

/**
 * The run-order table guard (DC28; guard 12's admission refusals): the Lean `orderClasses` classifies every non-default
 * value of every enumerated `ProfileOptions` field exactly once, names no field, value or default the option record does
 * not have, refuses each outside `everySchedule` beside `orderInvariant`, under `profile.<field>.<value>.orderInvariant`
 * or the shared `unclaimed`, and the TypeScript table transcribes it entry by entry. So no new option value reaches the
 * order checks, which read the standards options only.
 */
export function orderClassFindings(tree: KernelTree): string[] {
  const record = optionRecord(tree);
  if (record.length === 0) return [emptyInputFinding(12, "ProfileOptions enumerated fields")];
  const [leanFile, typeScriptFile] = orderTableFiles;
  const lean = tree.lean.find((source) => source.file === leanFile);
  const leanEntries = lean === undefined ? null : leanOrderEntries(lean);
  if (lean === undefined || leanEntries === null || leanEntries.length === 0) return [emptyInputFinding(12, `orderClasses in ${leanFile}`)];
  const typeScript = tree.typeScript.find((source) => source.file === typeScriptFile);
  const typeScriptEntries = typeScript === undefined ? null : typeScriptOrderEntries(typeScript, tree);
  if (typeScript === undefined || typeScriptEntries === null) return [emptyInputFinding(12, `orderClasses in ${typeScriptFile}`)];
  const findings: string[] = [];
  const fields = new Map(record.map((field) => [field.name, field]));
  const seen = new Set<string>();
  for (const entry of leanEntries) {
    const field = fields.get(entry.field);
    const key = `${entry.field}.${entry.value}`;
    if (field === undefined) findings.push(finding(12, lean, entry.line, `orderClasses names ${entry.field}, no enumerated ProfileOptions field`));
    else if (!field.values.includes(entry.value)) findings.push(finding(12, lean, entry.line, `orderClasses names ${key}, no value of ${entry.field}`));
    else if (field.default === entry.value) findings.push(finding(12, lean, entry.line, `orderClasses classifies ${key}, the standards reading`));
    if (seen.has(key)) findings.push(finding(12, lean, entry.line, `orderClasses classifies ${key} twice`));
    seen.add(key);
    if (entry.code === null && !everySchedule.has(entry.field)) {
      findings.push(finding(12, lean, entry.line, `orderClasses admits ${key} under orderInvariant, which no order check or argument covers`));
    }
    if (entry.code !== null && entry.code !== unclaimedCode && entry.code !== `profile.${key}.orderInvariant`) {
      findings.push(finding(12, lean, entry.line, `orderClasses refuses ${key} as ${entry.code}, not profile.${key}.orderInvariant`));
    }
  }
  for (const field of record) {
    for (const value of field.values) {
      if (value !== field.default && !seen.has(`${field.name}.${value}`)) {
        findings.push(finding(12, { file: optionsFile }, field.line, `ProfileOptions.${field.name} value ${value} has no entry in orderClasses`));
      }
    }
  }
  const render = (entry: OrderEntry): string => `${entry.field}.${entry.value} ${entry.code ?? "under every schedule"}`;
  const width = Math.max(leanEntries.length, typeScriptEntries.length);
  for (let i = 0; i < width; i += 1) {
    const [want, got] = [leanEntries[i], typeScriptEntries[i]];
    if (want !== undefined && got !== undefined && render(want) === render(got)) continue;
    findings.push(finding(12, typeScript, got?.line ?? 0,
      `orderClasses entry ${i + 1} is ${got === undefined ? "missing" : render(got)}, Lean's is ${want === undefined ? "absent" : render(want)}`));
  }
  return findings;
}

/** The stable row IDs of the coverage target, discovered from its table rows. */
export function coverageRows(root: string): string[] {
  const file = path.join(root, "docs", "PRACTICAL-CIB7-COVERAGE-TARGET.md");
  if (!existsSync(file)) return [];
  return [...readFileSync(file, "utf8").matchAll(/^\| `(PC-[A-Z]+-\d+)` \|/gmu)].map((match) => match[1] ?? "");
}

export type TraceabilityEntry = Readonly<{
  /** A file name under `packages/kernel/test/fixtures/rows/`, or `n/a` for a row that reads no IL. */
  fixture: string;
  /** The IL members the row reads (`Type.member`, suffixes `+` and `~` dropped). */
  ilFields: ReadonlyArray<string>;
}>;

/** Row to traceability entry, from the row table's first three columns. */
export function traceabilityEntries(root: string): Map<string, TraceabilityEntry> {
  const file = path.join(root, "docs", "kernel", "ROW-TRACEABILITY-MAP.md");
  if (!existsSync(file)) return new Map();
  return new Map([...readFileSync(file, "utf8").matchAll(/^\| (PC-[A-Z]+-\d+) \| ([^|\s]+) \| ([^|]*)\|/gmu)]
    .map((match) => [match[1] ?? "", {
      fixture: match[2] ?? "",
      ilFields: (match[3] ?? "").split(",").map((token) => token.trim().replace(/[+~]+$/u, "")).filter((token) => /^\w+\.\w+$/u.test(token)),
    }]));
}

/** The absolute path of a row fixture named in the traceability table. */
export function rowFixturePath(root: string, fixture: string): string {
  return path.join(root, "packages", "kernel", "test", "fixtures", "rows", fixture);
}

/** Every object key and every string the JSON text holds: Lean's derived encoding writes a structure field as a key and a
 * constructor as a key or, when it has no arguments, as a string. */
function encodedNames(json: unknown, names: Set<string> = new Set()): Set<string> {
  if (typeof json === "string") names.add(json);
  else if (Array.isArray(json)) for (const item of json) encodedNames(item, names);
  else if (typeof json === "object" && json !== null) {
    for (const [key, value] of Object.entries(json)) {
      names.add(key);
      encodedNames(value, names);
    }
  }
  return names;
}

/**
 * The traced IL members a row fixture's JSON does not carry. A member counts as carried when its name is a key or a
 * string anywhere in the fixture, so the check is by name, not by type: it stops a generic program standing in for a
 * row, and the strict decoders stop a name the codec does not know. It proves no more. `Type.member` is not checked
 * against `Type`, since the encoding carries no type tags and a typed check would walk the IL schema; a generic member
 * name (`id`, `name`, `kind`, `mode`, `code`, `incoming`) is carried by almost any program, and an element identifier
 * that happens to equal a member name counts as that member.
 */
export function missingTracedFields(fixtureText: string, ilFields: ReadonlyArray<string>): string[] {
  const names = encodedNames(JSON.parse(fixtureText));
  return ilFields.filter((field) => !names.has(field.slice(field.lastIndexOf(".") + 1)));
}

export type RowDecoders = Readonly<{
  typeScript: (fixture: string) => string | null;
  lean: (fixture: string) => string | null;
}>;

/**
 * Guard 21 without a build: every coverage row has a traceability entry and, unless it reads no IL, a fixture that
 * parses as JSON and carries every IL member its entry traces.
 */
export function rowFixtureFindings(root: string): string[] {
  const rows = coverageRows(root);
  if (rows.length === 0) return [emptyInputFinding(21, "coverage target rows")];
  const entries = traceabilityEntries(root);
  if (entries.size === 0) return [emptyInputFinding(21, "traceability entries")];
  return rows.flatMap((row) => {
    const entry = entries.get(row);
    if (entry === undefined) return [`G21 ${row}: no traceability entry`];
    if (entry.fixture === "n/a") return [];
    const fixture = rowFixturePath(root, entry.fixture);
    if (!existsSync(fixture)) return [`G21 ${row}: fixture ${entry.fixture} is missing`];
    let missing: string[];
    try {
      missing = missingTracedFields(readFileSync(fixture, "utf8"), entry.ilFields);
    } catch (error) {
      return [`G21 ${row}: fixture ${entry.fixture} is not JSON: ${error instanceof Error ? error.message : String(error)}`];
    }
    return missing.length === 0 ? [] : [`G21 ${row}: fixture ${entry.fixture} carries no ${missing.join(", ")}`];
  });
}

/** The row fixtures guard 21 decodes: those its traceability entries name and the repository holds. */
export function existingRowFixtures(root: string): string[] {
  return [...new Set([...traceabilityEntries(root).values()]
    .filter(({ fixture }) => fixture !== "n/a")
    .map(({ fixture }) => rowFixturePath(root, fixture)))]
    .filter((fixture) => existsSync(fixture));
}

/** Guard 21: {@link rowFixtureFindings}, and every row fixture decodes strictly in both kernels. */
export function shapeSufficiencyFindings(root: string, decoders: RowDecoders): string[] {
  const entries = traceabilityEntries(root);
  const decodeFindings = coverageRows(root).flatMap((row) => {
    const entry = entries.get(row);
    if (entry === undefined || entry.fixture === "n/a") return [];
    const fixture = rowFixturePath(root, entry.fixture);
    if (!existsSync(fixture)) return [];
    return [["TypeScript", decoders.typeScript(fixture)], ["Lean", decoders.lean(fixture)]].flatMap(([kernel, error]) =>
      error === null ? [] : [`G21 ${row}: fixture ${entry.fixture} does not decode in the ${String(kernel)} kernel: ${String(error)}`]);
  });
  return [...rowFixtureFindings(root), ...decodeFindings];
}
