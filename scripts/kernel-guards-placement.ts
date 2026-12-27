/**
 * Source scans for bounded wire numbers (guard 11), proof placement (guard 6), shape (guard 9), single entry (guard 13),
 * discovery by convention (guard 14), the kernel's option and derivation limits (guard 15) and justified rules (guard 24) of
 * docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation, plus the size reports of guard 10.
 */
import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";

import {
  closeOf,
  emptyInputFinding,
  finding,
  isJustified,
  isLeanExecutable,
  leanDeclarations,
  leanInductives,
  TokenKind,
  tokenizeTypeScript,
  type KernelTree,
  type LeanDeclaration,
  type Source,
  type Token,
} from "./kernel-guard-scan.ts";

const kernelPrefix = "packages/kernel/src/";

const reductionTactics = new Set(["decide", "native_decide", "cbv"]);

/** The commands that evaluate a finite example inside a module, which runs in the runner instead. */
const exampleCommands = new Set(["eval", "guard", "reduce", "guard_msgs"]);

/**
 * One past the last argument of the `mk` application at `at`: each following word or bracketed group, up to any other
 * token or a line that starts at column 0, where the next command begins.
 */
const sourceLines = new WeakMap<Source, readonly string[]>();

function applicationEnd(source: Source, at: number): number {
  const { tokens } = source;
  const lines = sourceLines.get(source) ?? source.text.split("\n");
  sourceLines.set(source, lines);
  let k = at + 1;
  for (;;) {
    const token = tokens[k];
    if (token === undefined || /^\S/u.test(lines[token.line - 1] ?? "") && token.line !== tokens[at]?.line) return k;
    if (token.kind === TokenKind.Punct && (token.text === "(" || token.text === "⟨" || token.text === "[" || token.text === "{")) k = closeOf(tokens, k);
    else if (token.kind === TokenKind.Word && token.text !== "with" && token.text !== "at") k += 1;
    else return k;
  }
}
/** Keywords that let a definition escape Lean's termination and kernel checks; only the IL codecs may use `partial`. */
const totalityEscapes = new Set(["partial", "unsafe", "implemented_by"]);
const engineWord = /^(?:Kernel\.)?(?:Step|Run|Registry|AdmissionRegistry)\./u;

function featureFamily(file: string): string | null {
  return /^Kernel\/Feature\/([^/.]+)/u.exec(file)?.[1] ?? null;
}

/** `Kernel/Laws/Flow.lean` to `Flow`: the only module allowed to open that feature's bodies. */
function lawsFamily(file: string): string | null {
  return /^Kernel\/Laws\/([^/.]+)/u.exec(file)?.[1] ?? null;
}

function bodyMentionsEngine(tokens: readonly Token[], declaration: LeanDeclaration): boolean {
  return tokens.slice(declaration.tokenStart, declaration.tokenEnd).some((token) => token.kind === TokenKind.Word && engineWord.test(token.text));
}

/** The IL codecs read arbitrary JSON, whose depth no structural recursion bounds; `Step` and every other module stay total. */
function isIlCodec(file: string): boolean {
  return /^Kernel\/IL\/Codec(?:\.lean$|\/)/u.test(file);
}

/** True when the declaration carries an implementation, a `:=` outside every bracket group (a binder default is not one). */
function hasImplementation(tokens: readonly Token[], declaration: LeanDeclaration): boolean {
  for (let i = declaration.tokenStart; i < declaration.tokenEnd; i += 1) {
    const token = tokens[i];
    if (token?.kind !== TokenKind.Punct) continue;
    if (token.text === ":=") return true;
    if (token.text === "(" || token.text === "[" || token.text === "{" || token.text === "⟨") i = closeOf(tokens, i) - 1;
  }
  return false;
}

/**
 * Guard 6: proofs stay in `Laws` and `Proofs`, nothing reduces the engine, and no Lean module outside the IL codecs
 * declares `partial`, `unsafe`, `@[implemented_by]` or `opaque … :=`, so `Step` stays pure and total.
 */
export function proofPlacementFindings(tree: KernelTree): string[] {
  if (tree.lean.length === 0) return [emptyInputFinding(6, "Lean kernel modules")];
  const findings: string[] = [];
  const featureBodies = new Map<string, string>();
  for (const source of tree.lean) {
    const family = featureFamily(source.file);
    if (family === null) continue;
    for (const declaration of leanDeclarations(source.tokens)) {
      if (declaration.kind === "def" && declaration.name !== "") featureBodies.set(declaration.name, family);
    }
  }
  if (featureBodies.size === 0) findings.push(emptyInputFinding(6, "feature declarations under Kernel/Feature"));
  for (const source of tree.lean) {
    const { tokens } = source;
    const executable = isLeanExecutable(source.file);
    const ownLaws = lawsFamily(source.file);
    const report = (line: number, message: string): void => {
      if (!isJustified(source, line, 6)) findings.push(finding(6, source, line, message));
    };
    if (!isIlCodec(source.file)) {
      for (const token of tokens) {
        if (token.kind === TokenKind.Word && totalityEscapes.has(token.text)) report(token.line, `${token.text} outside the IL codecs`);
      }
    }
    for (const declaration of leanDeclarations(tokens)) {
      if (declaration.kind === "opaque" && !isIlCodec(source.file) && hasImplementation(tokens, declaration)) {
        report(declaration.line, "opaque definition outside the IL codecs");
      }
      if (executable && (declaration.kind === "theorem" || declaration.kind === "lemma")) {
        report(declaration.line, `${declaration.kind} ${declaration.name} in an executable module`);
      }
      const body = tokens.slice(declaration.tokenStart, declaration.tokenEnd);
      const engine = bodyMentionsEngine(tokens, declaration);
      for (const [index, token] of body.entries()) {
        if (token.kind !== TokenKind.Word) continue;
        // `decide (a < b)` is the Bool coercion an executable may use; only the argumentless tactic reduces.
        if (token.text === "decide" && (body[index + 1]?.text === "(" || body[index + 1]?.text === "<|")) continue;
        if (reductionTactics.has(token.text) && executable) report(token.line, `${token.text} in an executable module`);
        if ((reductionTactics.has(token.text) || token.text === "rfl") && engine) {
          report(token.line, `${token.text} reduces Step, Run or a registry in ${declaration.name}`);
        }
      }
    }
    for (let i = 0; i < tokens.length; i += 1) {
      const token = tokens[i];
      if (token === undefined) continue;
      const opensFeature = (name: string): void => {
        const segments = name.split(".");
        // The scan resolves names lexically and sees no `open`: a qualifier through `Admission` names an admission body,
        // which `Laws.Admission.<F>` opens (KD4), even where a feature body shares its last segment (`startInterrupts`).
        if (segments.slice(0, -1).includes("Admission")) return;
        const bare = segments.at(-1) ?? name;
        const family = featureBodies.get(bare);
        if (family !== undefined && family !== ownLaws) report(token.line, `opens feature body ${bare} of ${family} outside Laws.${family}`);
      };
      if (token.text === "unfold") {
        for (let k = i + 1; tokens[k]?.line === token.line && tokens[k]?.kind === TokenKind.Word; k += 1) opensFeature(tokens[k]?.text ?? "");
      }
      if (token.text === "simp" || token.text === "simp_all") {
        let open = i + 1;
        if (tokens[open]?.text === "only") open += 1;
        if (tokens[open]?.text === "[") {
          const close = closeOf(tokens, open);
          for (const inner of tokens.slice(open + 1, close - 1)) if (inner.kind === TokenKind.Word) opensFeature(inner.text);
        }
      }
      if (token.kind === TokenKind.Punct && (token.text === "{" || token.text === "[")) {
        const close = closeOf(tokens, i);
        const lastLine = tokens[close - 1]?.line ?? token.line;
        if (lastLine - token.line + 1 > 50) report(token.line, `literal spans ${lastLine - token.line + 1} lines, above 50; finite examples run in the runner`);
      }
      // An anonymous-constructor or `mk` literal is one too, unless a tactic block makes it a proof term.
      const constructed = token.text === "⟨" ? closeOf(tokens, i) : token.kind === TokenKind.Word && (token.text === "mk" || token.text.endsWith(".mk")) ? applicationEnd(source, i) : null;
      if (constructed !== null) {
        const lastLine = tokens[constructed - 1]?.line ?? token.line;
        const proof = tokens.slice(i, constructed).some((inner) => inner.kind === TokenKind.Word && inner.text === "by");
        if (lastLine - token.line + 1 > 50 && !proof) report(token.line, `literal spans ${lastLine - token.line + 1} lines, above 50; finite examples run in the runner`);
      }
      if (token.text === "#" && tokens[i + 1]?.line === token.line && exampleCommands.has(tokens[i + 1]?.text ?? "")) {
        report(token.line, `#${tokens[i + 1]?.text} in a kernel module; finite examples run in the runner`);
      }
    }
  }
  return findings;
}

const patternPrefixes = new Set(["|", "fun", "λ", "let", "have", "obtain", "with", "intro", "rintro", "rcases"]);

function binders(tokens: readonly Token[], open: number): number {
  const close = closeOf(tokens, open);
  let count = 1;
  let depth = 0;
  for (let k = open + 1; k < close - 1; k += 1) {
    const text = tokens[k]?.text ?? "";
    if (tokens[k]?.kind === TokenKind.Punct && (text === "(" || text === "[" || text === "{" || text === "⟨")) depth += 1;
    if (tokens[k]?.kind === TokenKind.Punct && (text === ")" || text === "]" || text === "}" || text === "⟩")) depth -= 1;
    if (depth === 0 && text === ",") count += 1;
  }
  return count;
}

/**
 * The binders of an explicit `mk` pattern whose constructor token is at `at`: each word or bracketed group up to the
 * `=>` of a match or `cases` arm or the `:=` of a `let` or `obtain` pattern, or up to the `)` closing a parenthesized
 * pattern; `null` where no such end follows, as for a constructor declared `| mk (field : T)`.
 */
function mkBinders(tokens: readonly Token[], at: number, parenthesized: boolean): number | null {
  let count = 0;
  for (let k = at + 1; k < tokens.length; k += 1) {
    const token = tokens[k];
    if (token === undefined) return null;
    if (token.text === "=>" || token.text === ":=") return count;
    if (token.text === ")") return parenthesized ? count : null;
    if (token.kind === TokenKind.Word) count += 1;
    else if (token.text === "(" || token.text === "⟨" || token.text === "[" || token.text === "{") {
      count += 1;
      k = closeOf(tokens, k) - 1;
    } else return null;
  }
  return null;
}

/** The members of the TypeScript object type opened at `open`, by name, split at a top-level `;` or `,`. */
function objectMembers(tokens: readonly Token[], open: number): string[] {
  const close = closeOf(tokens, open) - 1;
  const members: string[] = [];
  let expectMember = true;
  let angles = 0;
  for (let k = open + 1; k < close; k += 1) {
    const token = tokens[k];
    if (token === undefined) break;
    if (token.kind === TokenKind.Punct && (token.text === "(" || token.text === "[" || token.text === "{")) {
      k = closeOf(tokens, k) - 1;
      continue;
    }
    if (token.text === "<") angles += 1;
    if (token.text === ">") angles -= 1;
    if (angles === 0 && (token.text === ";" || token.text === ",")) expectMember = true;
    else if (expectMember && token.kind === TokenKind.Word && token.text !== "readonly") {
      members.push(token.text);
      expectMember = false;
    }
  }
  return members;
}

/**
 * Guard 9: no anonymous-constructor or explicit `mk` pattern above four binders; no IL constructor beyond a header and
 * a payload, a Lean constructor by its arguments and a TypeScript variant (`{ tag; … }`) by its members beside the tag.
 */
export function shapeLimitFindings(tree: KernelTree): string[] {
  if (tree.lean.length === 0) return [emptyInputFinding(9, "Lean kernel modules")];
  const findings: string[] = [];
  for (const source of tree.lean) {
    const { tokens } = source;
    for (let i = 0; i < tokens.length; i += 1) {
      const text = tokens[i]?.text ?? "";
      const previous = tokens[i - 1]?.text ?? "";
      const line = tokens[i]?.line ?? 0;
      if (text === "⟨") {
        if (!patternPrefixes.has(previous)) continue;
        const count = binders(tokens, i);
        if (count > 4 && !isJustified(source, line, 9)) findings.push(finding(9, source, line, `anonymous-constructor pattern with ${count} binders, above 4`));
        continue;
      }
      if (!(text === "mk" || text.endsWith(".mk")) || tokens[i]?.kind !== TokenKind.Word) continue;
      const parenthesized = previous === "(" && patternPrefixes.has(tokens[i - 2]?.text ?? "");
      if (!patternPrefixes.has(previous) && !parenthesized) continue;
      const count = mkBinders(tokens, i, parenthesized);
      if (count !== null && count > 4 && !isJustified(source, line, 9)) findings.push(finding(9, source, line, `explicit ${text} pattern with ${count} binders, above 4`));
    }
  }
  const typeScriptIl = tree.typeScript.filter((source) => source.file === "packages/kernel/src/il/types.ts" || source.file.startsWith("packages/kernel/src/il/types/"));
  let variants = 0;
  for (const source of typeScriptIl) {
    const { tokens } = source;
    for (let i = 0; i < tokens.length; i += 1) {
      if (tokens[i]?.text !== "{") continue;
      const first = tokens[i + 1]?.text === "readonly" ? i + 2 : i + 1;
      if (tokens[first]?.text !== "tag" || tokens[first + 1]?.text !== ":") continue;
      variants += 1;
      const others = objectMembers(tokens, i).filter((member) => member !== "tag");
      const line = tokens[i]?.line ?? 0;
      if (others.length > 2 && !isJustified(source, line, 9)) {
        let tag = "";
        for (let k = first + 2; tokens[k] !== undefined && tokens[k]?.text !== ";" && tokens[k]?.text !== ","; k += 1) tag += tokens[k]?.text ?? "";
        findings.push(finding(9, source, line, `variant ${tag} has ${others.length} fields beside its tag (${others.join(", ")}), more than a header and a payload`));
      }
    }
  }
  if (variants === 0) findings.push(emptyInputFinding(9, "tagged variants in packages/kernel/src/il/types.ts"));
  const ilFiles = tree.lean.filter((source) => source.file === "Kernel/IL/Types.lean" || source.file.startsWith("Kernel/IL/Types/"));
  if (!ilFiles.some((source) => source.file === "Kernel/IL/Types.lean")) return [...findings, emptyInputFinding(9, "Kernel/IL/Types.lean")];
  const shapes = ilFiles.map((il) => [il, leanInductives(il)] as const);
  if (shapes.every(([, inductives]) => inductives.size === 0)) findings.push(emptyInputFinding(9, "inductives in Kernel/IL/Types.lean"));
  for (const [il, inductives] of shapes) {
    for (const [name, constructors] of inductives) {
      for (const constructor of constructors) {
        if (constructor.fields > 2 && !isJustified(il, constructor.line, 9)) {
          findings.push(finding(9, il, constructor.line, `constructor ${name}.${constructor.name} has ${constructor.fields} fields, more than a header and a payload`));
        }
      }
    }
  }
  return findings;
}

export type FunctionSpan = Readonly<{ file: string; name: string; line: number; lines: number }>;

function typeScriptFunctions(source: Source): FunctionSpan[] {
  const { tokens } = source;
  const spans: FunctionSpan[] = [];
  for (let i = 0; i < tokens.length; i += 1) {
    if (tokens[i]?.text !== "function" || tokens[i + 1]?.kind !== TokenKind.Word) continue;
    let k = i + 2;
    while (k < tokens.length && tokens[k]?.text !== "(") k += 1;
    k = closeOf(tokens, k);
    while (k < tokens.length && tokens[k]?.text !== "{" && tokens[k]?.text !== ";") {
      if (tokens[k]?.text === "(" || tokens[k]?.text === "[") k = closeOf(tokens, k);
      else k += 1;
    }
    if (tokens[k]?.text !== "{") continue;
    const close = closeOf(tokens, k);
    spans.push({ file: source.file, name: tokens[i + 1]?.text ?? "", line: tokens[i]?.line ?? 0, lines: (tokens[close - 1]?.line ?? 0) - (tokens[i]?.line ?? 0) + 1 });
  }
  return spans;
}

/** Guard 10's reports: every Lean declaration and TypeScript function above the given line count. */
export function longFunctions(tree: KernelTree, limit = 80): FunctionSpan[] {
  const lean = tree.lean.flatMap((source) => leanDeclarations(source.tokens)
    .filter((declaration) => declaration.kind === "def")
    .map((declaration) => ({ file: source.file, name: declaration.qualified, line: declaration.line, lines: declaration.endLine - declaration.line + 1 })));
  return [...lean, ...tree.typeScript.flatMap(typeScriptFunctions)].filter((span) => span.lines > limit);
}

const secondEvaluatorNames = /^(?:step|evaluate|evaluator|interpret|interpreter)$/u;
const programModeNames = /^(?:is|has|uses?)\w*(?:Mode|Definitions?|Profile)$|programMode|executionMode|modeOf/iu;

/** Guard 13: one step function, called by `Population`; no program-mode predicate; no second evaluator. */
export function singleEntryFindings(tree: KernelTree): string[] {
  const findings: string[] = [];
  if (tree.lean.length === 0 || tree.typeScript.length === 0) return [emptyInputFinding(13, "kernel modules")];
  const expectEntry = (source: Source | undefined, label: string, declared: (source: Source) => number, calls: (source: Source) => boolean, population: Source | undefined): void => {
    if (source === undefined || declared(source) !== 1) findings.push(`G13: ${label} does not declare exactly one step function`);
    if (population === undefined || !calls(population)) findings.push(`G13: ${label} population does not call the step function`);
  };
  const leanStep = tree.lean.find((source) => source.file === "Kernel/Step.lean");
  const leanPopulation = tree.lean.find((source) => source.file === "Kernel/Population.lean");
  expectEntry(leanStep, "Kernel.Step", (source) => leanDeclarations(source.tokens).filter((declaration) => declaration.name === "step").length,
    (source) => source.tokens.some((token) => token.text === "Step.step"), leanPopulation);
  const tsStep = tree.typeScript.find((source) => source.file === `${kernelPrefix}step.ts`);
  const tsPopulation = tree.typeScript.find((source) => source.file === `${kernelPrefix}population.ts`);
  expectEntry(tsStep, "step.ts", (source) => source.tokens.filter((token, index) => token.text === "step" && source.tokens[index - 1]?.text === "function").length,
    (source) => source.tokens.some((token, index) => token.text === "step" && source.tokens[index + 1]?.text === "("), tsPopulation);
  const secondEvaluatorHome = (file: string, name: string): boolean => {
    if (name === "step") return file === "Kernel/Step.lean" || file === `${kernelPrefix}step.ts`;
    return file === "Kernel/Feature/Data.lean" || file === `${kernelPrefix}feature/data.ts`;
  };
  for (const source of tree.lean) {
    for (const declaration of leanDeclarations(source.tokens)) {
      const bare = declaration.name.split(".").at(-1) ?? declaration.name;
      if (declaration.kind !== "def" && declaration.kind !== "abbrev") continue;
      if (secondEvaluatorNames.test(bare) && !secondEvaluatorHome(source.file, bare) && !isJustified(source, declaration.line, 13)) {
        findings.push(finding(13, source, declaration.line, `second entry or evaluator ${declaration.name}`));
      }
      if (programModeNames.test(bare) && !isJustified(source, declaration.line, 13)) {
        findings.push(finding(13, source, declaration.line, `program-mode predicate ${declaration.name}`));
      }
    }
  }
  for (const source of tree.typeScript) {
    const { tokens } = source;
    for (let i = 0; i < tokens.length; i += 1) {
      if (tokens[i]?.text !== "function" || tokens[i + 1]?.kind !== TokenKind.Word) continue;
      const name = tokens[i + 1]?.text ?? "";
      const line = tokens[i]?.line ?? 0;
      if (secondEvaluatorNames.test(name) && !secondEvaluatorHome(source.file, name) && !isJustified(source, line, 13)) {
        findings.push(finding(13, source, line, `second entry or evaluator ${name}`));
      }
      if (programModeNames.test(name) && !isJustified(source, line, 13)) findings.push(finding(13, source, line, `program-mode predicate ${name}`));
    }
  }
  return findings;
}

/**
 * Guard 13's dynamic-code clause (K1; the promise register's "generated TypeScript is never authoritative"): the
 * TypeScript kernel and the Temporal host run no code built at run time, so a model can never become a second evaluator
 * as generated source. A generated program would need `eval`, the `Function` constructor, an `import()` or `require()`
 * of a computed specifier, or `node:vm`; each is a finding unless a `guard-exception(13)` comment justifies the site.
 */
export function dynamicCodeFindings(tree: KernelTree): string[] {
  if (tree.typeScript.length === 0 || tree.host.length === 0) return [emptyInputFinding(13, "TypeScript kernel or host modules")];
  const findings: string[] = [];
  for (const source of [...tree.typeScript, ...tree.host]) {
    const { tokens } = source;
    const report = (index: number, message: string): void => {
      const line = tokens[index]?.line ?? 0;
      if (!isJustified(source, line, 13)) findings.push(finding(13, source, line, message));
    };
    for (let i = 0; i < tokens.length; i += 1) {
      const token = tokens[i];
      if (token === undefined) continue;
      const member = tokens[i - 1]?.text === "." || tokens[i - 1]?.text === "?.";
      const calls = tokens[i + 1]?.text === "(";
      const literalArgument = tokens[i + 2]?.kind === TokenKind.String && tokens[i + 3]?.text === ")";
      // `globalThis.eval` and its aliases reach the same evaluator as a bare `eval`; any other `.eval` is a method.
      const globalMember = member && ["globalThis", "global", "window", "self"].includes(tokens[i - 2]?.text ?? "");
      if (token.kind === TokenKind.Word && token.text === "eval" && (!member || globalMember)) report(i, "eval runs source built at run time");
      if (token.kind === TokenKind.Word && !member) {
        // Called, or passed on as a value (`Reflect.construct(Function, ...)`); an enum member named Function is neither.
        if (token.text === "Function" && (calls || [",", ")"].includes(tokens[i + 1]?.text ?? ""))) report(i, "Function constructs code from a string");
        if ((token.text === "import" || token.text === "require") && calls && !literalArgument) {
          report(i, `${token.text}() of a computed specifier loads code chosen at run time`);
        }
      }
      const specifier = ["from", "import"].includes(tokens[i - 1]?.text ?? "") ||
        (tokens[i - 1]?.text === "(" && ["import", "require"].includes(tokens[i - 2]?.text ?? ""));
      if (token.kind === TokenKind.String && (token.text === "node:vm" || (token.text === "vm" && specifier))) {
        report(i, "node:vm compiles source at run time");
      }
    }
  }
  return findings;
}

/** The first token of the member chain that ends just before `at` (words, `.`, `?.`, and balanced calls and indexes). */
function chainStart(tokens: readonly Token[], at: number, floor: number): number {
  let i = at - 1;
  while (i >= floor) {
    const text = tokens[i]?.text;
    if (text === ")" || text === "]") {
      const open = text === ")" ? "(" : "[";
      let depth = 0;
      while (i >= floor) {
        if (tokens[i]?.text === text) depth += 1;
        if (tokens[i]?.text === open) depth -= 1;
        if (depth === 0) break;
        i -= 1;
      }
      i -= 1;
      continue;
    }
    if (tokens[i]?.kind === TokenKind.Word || text === "." || text === "?.") { i -= 1; continue; }
    break;
  }
  return i + 1;
}

/** One past the last token of the member chain that starts at `at`. */
function chainEnd(tokens: readonly Token[], at: number, ceiling: number): number {
  let i = at;
  while (i < ceiling) {
    const text = tokens[i]?.text;
    if (text === "(" || text === "[") { i = closeOf(tokens, i) + 1; continue; }
    if (tokens[i]?.kind === TokenKind.Word || text === "." || text === "?.") { i += 1; continue; }
    break;
  }
  return i;
}

/**
 * Guard 11's decoder clause (K1; ARCHITECTURE-SPEC "codecs decode through lookup tables that return a refusal code"):
 * a TypeScript decoder (a codec-layer module, or any `...FromJson` function) reads a wire kind through a table whose
 * miss is the refusal, never a `case` on a string literal or a comparison of a `kind` with one. A table typed by the
 * kind's enum is checked complete by the compiler, which a `switch` over a plain string never is.
 */
export function codecTableFindings(tree: KernelTree): string[] {
  if (tree.typeScript.length === 0) return [emptyInputFinding(11, "TypeScript kernel modules")];
  const findings: string[] = [];
  const codecLayer = (file: string): boolean => file === `${kernelPrefix}il/codec.ts` || file.startsWith(`${kernelPrefix}il/codec/`);
  for (const source of tree.typeScript) {
    const { tokens } = source;
    const scopes: Array<readonly [number, number]> = codecLayer(source.file) ? [[0, tokens.length]] : [];
    for (let i = 0; i < tokens.length; i += 1) {
      if (tokens[i]?.text !== "function" || !/FromJson$/u.test(tokens[i + 1]?.text ?? "")) continue;
      const open = tokens.findIndex((token, index) => index > i && token.text === "{");
      if (open !== -1) scopes.push([open, closeOf(tokens, open)]);
    }
    const reported = new Set<number>();
    const tables = new Set(tokens.flatMap((token, index) => token.text === "const" && tokens[index + 1]?.kind === TokenKind.Word ? [tokens[index + 1]?.text ?? ""] : []));
    for (const [from, to] of scopes) {
      for (let i = from; i < to; i += 1) {
        const token = tokens[i];
        if (token === undefined || reported.has(i)) continue;
        if (token.text === "case" && tokens[i + 1]?.kind === TokenKind.String) {
          reported.add(i);
          if (!isJustified(source, token.line, 11)) findings.push(finding(11, source, token.line, `case "${tokens[i + 1]?.text}" decodes a wire kind by switch, not by table`));
        }
        if (token.text === "===" || token.text === "!==") {
          // The literal may stand on either side; the other side is a member chain such as `kind`, `kind.value` or
          // `kindOf(json).value`, and it names a kind when one of its words does.
          const [literal, chain] = tokens[i + 1]?.kind === TokenKind.String
            ? [tokens[i + 1], tokens.slice(chainStart(tokens, i, from), i)]
            : tokens[i - 1]?.kind === TokenKind.String ? [tokens[i - 1], tokens.slice(i + 1, chainEnd(tokens, i + 1, to))] : [undefined, []];
          if (literal !== undefined && chain.some((part) => part.kind === TokenKind.Word && /^kind/iu.test(part.text))) {
            reported.add(i);
            if (!isJustified(source, token.line, 11)) findings.push(finding(11, source, token.line, `compares kind with "${literal.text}" instead of a table lookup`));
          }
        }
        // `Object.hasOwn(table, key) ? table[key]` over a `const` of this module with a computed key is a plain object
        // read as a table; a string key is a field read, and a parameter is a JSON value read by member name.
        if (token.text === "Object" && tables.has(tokens[i + 4]?.text ?? "") && tokens[i + 1]?.text === "." && tokens[i + 2]?.text === "hasOwn" && tokens[i + 3]?.text === "(" &&
          tokens[i + 4]?.kind === TokenKind.Word && tokens[i + 5]?.text === "," && tokens[i + 6]?.kind === TokenKind.Word &&
          tokens[i + 7]?.text === ")" && tokens[i + 8]?.text === "?" && tokens[i + 9]?.text === tokens[i + 4]?.text && tokens[i + 10]?.text === "[") {
          reported.add(i);
          if (!isJustified(source, token.line, 11)) findings.push(finding(11, source, token.line, `reads ${tokens[i + 4]?.text ?? ""} through a plain object instead of kindTable`));
        }
      }
    }
  }
  return findings;
}

/** The one module that may cast to `KeptDouble`, and the host modules that cast whole stored objects `fromWire` rebuilt. */
const keptDoubleMaker = `${kernelPrefix}il/types/expression.ts`;
const storedObjectDecoders: ReadonlyArray<string> = ["wire-codec.ts", "kernel-port.ts", "population-port.ts"].map((name) => `packages/temporal-host/src/${name}`);

/**
 * Guard 11's clause for the kept Double (CIB-LIM-0014): a cast states without a check that a Double is one a value may
 * hold, so `as KeptDouble` stands only beside `keptDouble`, which checks it, and only the listed decoders cast what
 * `fromWire` rebuilt, whose Doubles it checks. A backstop: a cast of a whole object under another name escapes it.
 */
export function keptDoubleCastFindings(tree: KernelTree): string[] {
  if (tree.typeScript.length === 0 || tree.host.length === 0) return [emptyInputFinding(11, "TypeScript kernel or host modules")];
  return [...tree.typeScript, ...tree.host].flatMap((source) => source.tokens.flatMap((token, index) => {
    if (isJustified(source, token.line, 11)) return [];
    const next = source.tokens[index + 1]?.text;
    if (token.text === "as" && next === "KeptDouble" && source.file !== keptDoubleMaker) {
      return [finding(11, source, token.line, "casts to KeptDouble instead of asking keptDouble")];
    }
    return token.text === "fromWire" && next === "(" && !storedObjectDecoders.includes(source.file)
      ? [finding(11, source, token.line, "rebuilds a stored object with fromWire outside the listed decoders")]
      : [];
  }));
}

/** The kernel's own tests, plus the differential modules that feed it: its targets and the scenario discovery. */
function isDiscoverySurface(file: string): boolean {
  return /^packages\/kernel\/test\/[^/]+\.ts$/u.test(file) ||
    /^packages\/differential\/test\/(?:kernel|scenario)-[^/]+\.ts$/u.test(file);
}

const countedCollection = /scenario|case|model|corpus|fixture/iu;

/** Guard 14: the kernel's test surfaces discover their inputs from directories and never write a count or a list. */
export function discoveryFindings(tree: KernelTree): string[] {
  const scenariosDirectory = path.join(tree.root, "scenarios");
  const scenarios = existsSync(scenariosDirectory) ? new Set(readdirSync(scenariosDirectory)) : new Set<string>();
  const surfaces = tree.testFiles.filter(({ file }) => isDiscoverySurface(file));
  if (surfaces.length === 0 || scenarios.size === 0) return [emptyInputFinding(14, "kernel test surfaces or scenario directories")];
  const findings: string[] = [];
  const parsed = surfaces.map(({ file, text }) => ({ file, text, ...tokenizeTypeScript(text), nonblank: 0 }));
  if (!parsed.some(({ text }) => /\breaddir(?:Sync)?\(/u.test(text))) {
    findings.push("G14: no kernel test surface discovers its cases from a directory");
  }
  for (const source of parsed) {
    const { tokens } = source;
    for (let i = 0; i < tokens.length; i += 1) {
      const token = tokens[i];
      if (token === undefined) continue;
      if (token.text === "[") {
        const close = closeOf(tokens, i);
        const named = tokens.slice(i + 1, close - 1).filter((inner) => inner.kind === TokenKind.String && scenarios.has(inner.text)).length;
        if (named >= 3 && !isJustified(source, token.line, 14)) findings.push(finding(14, source, token.line, `lists ${named} scenario names instead of discovering them`));
      }
      if (token.text === "length" && tokens[i - 1]?.text === ".") {
        const subject = tokens[i - 2]?.text ?? "";
        const literal = tokens[i + 1]?.text === "," ? tokens[i + 2] : (tokens[i + 1]?.text === "===" ? tokens[i + 2] : undefined);
        if (literal?.kind === TokenKind.Number && countedCollection.test(subject) && !isJustified(source, token.line, 14)) {
          findings.push(finding(14, source, token.line, `writes the count of ${subject} as ${literal.text} instead of deriving it`));
        }
      }
    }
  }
  return findings;
}

const forbiddenOptions = /^(?:maxHeartbeats|maxRecDepth|synthInstance(?:\..*)?)$/u;
const consumerBoundTypes = new Set(["State", "Program"]);

function declarationDerives(tokens: readonly Token[], declaration: LeanDeclaration): Token | null {
  return tokens.slice(declaration.tokenStart, declaration.tokenEnd).find((token) => token.text === "deriving") ?? null;
}

/** The heartbeat option, also in its guillemet spelling, which no `guard-exception(15)` mark excuses. */
const heartbeatOption = /^«?maxHeartbeats»?$/u;

/**
 * Guard 15's cap on one declaration's elaboration, in thousands of heartbeats, which `lakefile.toml` sets for every
 * Lake-built module. Heartbeats count small allocations, so the cap fails the same declaration on any runner and load.
 * Lowering it edits this value and the lakefile in one commit; raising it is an owner decision. Census 2026-12-12 at
 * `77fd62c63`, two runs agreeing within 0.3: the largest single-window declaration was `instanceCompleted_spec` at
 * 29,697, and the two `Laws.Admission.Work` proofs that `e94396258` repaired read 93,062 and 101,582 before it.
 */
export const kernelHeartbeatCap = 50_000;

/** `text` without its TOML comments; a `#` inside a quoted string stays. */
function tomlWithoutComments(text: string): string {
  return text.split("\n").map((line) => {
    let quote: string | null = null;
    for (let i = 0; i < line.length; i += 1) {
      const c = line[i];
      if (quote !== null) { if (c === "\\" && quote === '"') i += 1; else if (c === quote) quote = null; }
      else if (c === '"' || c === "'") quote = c;
      else if (c === "#") return line.slice(0, i);
    }
    return line;
  }).join("\n");
}

/**
 * Guard 15: `lakefile.toml` caps every declaration at `kernelHeartbeatCap` through the package's `leanOptions`, and no
 * other setting in it (a target's options, a `-D` argument) can replace that cap.
 */
export function heartbeatCapFindings(tree: KernelTree): string[] {
  const file = "lakefile.toml";
  const lakefile = path.join(tree.root, file);
  if (!existsSync(lakefile)) return [emptyInputFinding(15, file)];
  const text = tomlWithoutComments(readFileSync(lakefile, "utf8"));
  const packageTable = text.split(/^\[/mu)[0] ?? "";
  const options = /^leanOptions\s*=\s*\{(.*)\}\s*$/mu.exec(packageTable)?.[1] ?? "";
  const cap = /(?:^|[\s,])maxHeartbeats\s*=\s*(\d[\d_]*)\s*(?:,|$)/u.exec(options);
  const findings: string[] = [];
  if (cap === null) {
    findings.push(`G15 ${file}: sets no maxHeartbeats in its package leanOptions; the cap is ${kernelHeartbeatCap}`);
  } else {
    const value = Number(cap[1]?.replaceAll("_", ""));
    if (value !== kernelHeartbeatCap) {
      findings.push(`G15 ${file}: sets maxHeartbeats to ${value}, not the cap of ${kernelHeartbeatCap} (0 lifts it; a lower cap edits kernelHeartbeatCap too)`);
    }
  }
  const settings = text.match(/maxHeartbeats/gu)?.length ?? 0;
  if (settings > (cap === null ? 0 : 1)) findings.push(`G15 ${file}: sets maxHeartbeats outside the package leanOptions`);
  return findings;
}

/**
 * Guard 15: no elaboration budget option in the kernel, and no derived instance on `State` or `Program` without a consumer.
 * A `maxHeartbeats` option is never excused, since it would lift `kernelHeartbeatCap` for its declaration.
 */
export function kernelOptionFindings(tree: KernelTree): string[] {
  if (tree.lean.length === 0) return [emptyInputFinding(15, "Lean kernel modules")];
  const findings: string[] = [];
  let sawConsumerBound = false;
  for (const source of tree.lean) {
    const { tokens } = source;
    for (const token of tokens) {
      if (token.kind !== TokenKind.Word) continue;
      if (heartbeatOption.test(token.text) || (forbiddenOptions.test(token.text) && !isJustified(source, token.line, 15))) {
        findings.push(finding(15, source, token.line, `elaboration option ${token.text} in the kernel`));
      }
    }
    for (const declaration of leanDeclarations(tokens)) {
      if ((declaration.kind !== "structure" && declaration.kind !== "inductive") || !consumerBoundTypes.has(declaration.name)) continue;
      sawConsumerBound = true;
      const derived = declarationDerives(tokens, declaration);
      if (derived === null) continue;
      const named = [derived.line, derived.line - 1].some((line) => /consumer:\s*\S+/iu.test(source.comments.get(line) ?? ""));
      if (!named && !isJustified(source, derived.line, 15)) {
        findings.push(finding(15, source, derived.line, `derived instance on ${declaration.name} without a named consumer`));
      }
    }
  }
  if (!sawConsumerBound) findings.push(emptyInputFinding(15, "State or Program declaration"));
  return findings;
}

// A past implementation or a past answer as the reason: the nouns exclude "version" and "run", which name deployments
// and job runs in the kernel's own domain.
const pastAuthority = new RegExp([
  String.raw`\bbaselines?\b|frozen evaluator|\blegacy\b|\bused to\b`,
  String.raw`\b(?:earlier|former|previous|old|prior|original)\s+(?:kernel|evaluator|implementation|engine|core|code|behaviou?r|interpreter|runtime|answer|result)s?\b`,
  String.raw`\bas (?:the )?(?:earlier|former|previous|old|prior) \w+ (?:did|does)\b`,
  String.raw`\bmatch(?:es|ed|ing)? (?:CIB(?:'s|’s)? |the oracle(?:'s|’s)? |the retained |the recorded |a past |the past )(?:answer|result|output|observation|run)s?\b`,
].join("|"), "iu");
const citedAuthority = /§\s?\d|BPMN 2\.0\.2|\bCIB-[A-Z]+-\d+\b|\b(?:R-\d+|PD\d+|DC\d+|KD\d+)\b/u;

/** The contiguous comment block holding `line`, so a citation on a neighbouring comment line still counts. */
function commentBlock(source: Source, line: number): string {
  let first = line;
  let last = line;
  while (source.comments.has(first - 1)) first -= 1;
  while (source.comments.has(last + 1)) last += 1;
  let text = "";
  for (let at = first; at <= last; at += 1) text += ` ${source.comments.get(at) ?? ""}`;
  return text;
}

/** Guard 24: a rule's comment cites a BPMN clause or a register identifier, never a baseline or an old implementation. */
export function justifiedRuleFindings(tree: KernelTree): string[] {
  const sources = [...tree.lean, ...tree.typeScript];
  if (sources.length === 0) return [emptyInputFinding(24, "kernel modules")];
  if (!sources.some((source) => source.comments.size > 0)) return [emptyInputFinding(24, "kernel comments")];
  const findings: string[] = [];
  for (const source of sources) {
    const seen = new Set<string>();
    for (const [line, comment] of source.comments) {
      const match = pastAuthority.exec(comment);
      if (match === null) continue;
      const block = commentBlock(source, line);
      if (citedAuthority.test(block) || isJustified(source, line, 24) || seen.has(block)) continue;
      seen.add(block);
      findings.push(finding(24, source, line, `rule justified by "${match[0]}" without a BPMN clause or register identifier`));
    }
  }
  return findings;
}

const rawNumberRead = /(?:^|\.)get(?:Nat|Int|Num)\?$/u;

/**
 * Guard 11, bounded wire numbers: a Lean decode reads a JSON number only through `FromJson`, whose `Nat` and `Int`
 * instances in `Kernel.IL.Codec.Value` refuse a magnitude past 2^53 − 1 as the TypeScript codec does. A raw
 * `getNat?`, `getInt?` or `getNum?` bypasses them, so it fails unless marked as the bounded decoder itself.
 */
export function boundedNumberFindings(tree: KernelTree): string[] {
  if (tree.lean.length === 0) return [emptyInputFinding(11, "Lean modules")];
  const findings: string[] = [];
  for (const source of tree.lean) {
    for (const token of source.tokens) {
      if (token.kind !== TokenKind.Word || !rawNumberRead.test(token.text) || isJustified(source, token.line, 11)) continue;
      findings.push(finding(11, source, token.line, `raw JSON number read ${token.text} bypasses the bounded FromJson Nat and Int`));
    }
  }
  return findings;
}
