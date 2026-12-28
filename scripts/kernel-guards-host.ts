/**
 * Guard 4's host clause (docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation): the host, the engine API,
 * the platform and the CIB runner import only the contract types and the host interface.
 *
 * The host surface is read from the kernel's own layer table rather than listed by name, so no second list of kernel
 * exports exists: a consumer reaches the kernel through its package index alone, and each name it imports is one the
 * index takes from a surface module (the IL and its codecs, the State codec, `Host`, `Population`, `Publish`, the run
 * layer and the admission registry). A type or an enum tag may also come from `State`, where the stimulus, failure and
 * reference contracts live. A kernel function that takes the hooks record is never surface: the run layer is the only
 * importer of the registries (module table), so a consumer that supplies the hooks record is a second runner. A surface
 * module offers a name of a lower layer by re-exporting it, which is the kernel's declaration that the host may see it.
 * Tests are not consumers: they read the kernel's internals to check them.
 */
import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";

import { emptyInputFinding, TokenKind, tokenizeTypeScript, type Token } from "./kernel-guard-scan.ts";
import { classify, Layer, projectRoot, stateCodecModule } from "./kernel-structure.ts";

const kernelPackage = "@bpmn-lean/kernel";

/** One name a module imports or re-exports from another, and whether it crosses as a type only. */
export type ImportedName = Readonly<{ name: string; typeOnly: boolean }>;

export type ImportClause = Readonly<{ specifier: string; names: readonly ImportedName[]; line: number }>;

/** The static `import`/`export … from` clauses and literal dynamic imports of a TypeScript source; a dynamic import
 * names no binding, so it reports the namespace `*`. */
export function importClauses(text: string): ImportClause[] {
  const { tokens } = tokenizeTypeScript(text);
  const clauses: ImportClause[] = [];
  for (let index = 0; index < tokens.length; index += 1) {
    const token = tokens[index] as Token;
    if (token.kind !== TokenKind.Word || (token.text !== "import" && token.text !== "export") || tokens[index - 1]?.text === ".") continue;
    const next = tokens[index + 1];
    if (token.text === "import" && next?.text === "(") {
      const literal = tokens[index + 2];
      if (literal?.kind === TokenKind.String) clauses.push({ specifier: literal.text, names: [{ name: "*", typeOnly: false }], line: token.line });
      continue;
    }
    let end = index + 1;
    while (end < tokens.length && tokens[end]?.text !== ";" && !(tokens[end]?.kind === TokenKind.String && tokens[end - 1]?.text === "from")) end += 1;
    const literal = tokens[end];
    if (literal?.kind !== TokenKind.String) continue;
    clauses.push({ specifier: literal.text, names: clauseNames(tokens.slice(index + 1, end - 1)), line: token.line });
    index = end;
  }
  return clauses;
}

function clauseNames(clause: readonly Token[]): ImportedName[] {
  const declarationType = clause[0]?.text === "type";
  const body = declarationType ? clause.slice(1) : clause;
  const names: ImportedName[] = [];
  const open = body.findIndex((token) => token.text === "{");
  if (open >= 0) {
    let typeOnly = false;
    let first: string | null = null;
    for (const token of body.slice(open + 1)) {
      if (token.text === "}" || token.text === ",") {
        if (first !== null) names.push({ name: first, typeOnly: declarationType || typeOnly });
        typeOnly = false;
        first = null;
        if (token.text === "}") break;
      } else if (token.text === "type" && first === null) typeOnly = true;
      else if (first === null && token.kind === TokenKind.Word) first = token.text;
    }
  }
  const star = body.findIndex((token) => token.text === "*");
  if (star >= 0) names.push({ name: "*", typeOnly: declarationType });
  if (body[0]?.kind === TokenKind.Word && body[1]?.text !== "as" && open !== 0 && star !== 0) names.push({ name: "default", typeOnly: declarationType });
  return names;
}

/** What the index exports under each name: the kernel module it takes it from and whether it is a type only. */
export type IndexEntry = Readonly<{ module: string; typeOnly: boolean }>;

export function indexEntries(root = projectRoot): Map<string, IndexEntry> {
  const index = path.join(root, "packages", "kernel", "src", "index.ts");
  const entries = new Map<string, IndexEntry>();
  for (const clause of importClauses(readFileSync(index, "utf8"))) {
    const module = clause.specifier.replace(/^\.\//u, "").replace(/\.js$/u, "");
    for (const { name, typeOnly } of clause.names) entries.set(name, { module, typeOnly });
  }
  return entries;
}

function walk(directory: string): string[] {
  if (!existsSync(directory)) return [];
  return readdirSync(directory, { withFileTypes: true }).flatMap((entry) => {
    if (entry.name === "node_modules" || entry.name === "dist") return [];
    const full = path.join(directory, entry.name);
    return entry.isDirectory() ? walk(full) : /\.tsx?$/u.test(entry.name) && !entry.name.endsWith(".d.ts") ? [full] : [];
  });
}

/** The kernel's own modules by path under `packages/kernel/src`, without extension. */
function kernelSources(root: string): Map<string, string> {
  const source = path.join(root, "packages", "kernel", "src");
  return new Map(walk(source).map((file) => [path.relative(source, file).slice(0, -".ts".length).split(path.sep).join("/"), readFileSync(file, "utf8")]));
}

/** The production sources of every consumer: each workspace package's `src` but the kernel's and the reader's (the reader
 * imports no kernel at all, `readerKernelFindings`), and the platform's. */
export function consumerSources(root = projectRoot): string[] {
  const packages = path.join(root, "packages");
  const workspace = existsSync(packages) ? readdirSync(packages).filter((name) => name !== "kernel" && name !== "bpmn-source") : [];
  const platform = walk(path.join(root, "platform")).filter((file) => file.split(path.sep).includes("src"));
  return [...workspace.flatMap((name) => walk(path.join(packages, name, "src"))), ...platform].sort();
}

/** Whether a module the index takes names from is a surface module, whose values a consumer may import. */
function surfaceModule(module: string): boolean {
  if (module === stateCodecModule) return true;
  const [layer, family] = classify(module.split("/"));
  switch (layer) {
    case Layer.Il:
    case Layer.Codec:
    case Layer.Run:
    case Layer.AdmissionRegistry:
      return true;
    case Layer.Dispatch:
      return family === "host" || family === "population" || family === "publish";
    case Layer.State:
    case Layer.Hooks:
    case Layer.Feature:
    case Layer.Admission:
    case Layer.Registry:
    case Layer.Laws:
    case Layer.Proofs:
    case Layer.Root:
      return false;
  }
}

/**
 * The text inside the first parenthesis group after `from`, balanced so a parameter's own function type or default
 * cannot end it early; null when the declaration ends (`;`) or a body or object opens (`{`) before any parenthesis.
 */
function firstParameterList(text: string, from: number): string | null {
  const open = text.slice(from).search(/[({;]/u);
  if (open < 0 || text[from + open] !== "(") return null;
  let depth = 0;
  for (let at = from + open; at < text.length; at += 1) {
    if (text[at] === "(") depth += 1;
    else if (text[at] === ")" && (depth -= 1) === 0) return text.slice(from + open + 1, at);
  }
  return null;
}

/** Guard 4's host clause over `files`, production sources of consumers. */
export function hostSurfaceFindings(root = projectRoot, files: readonly string[] = consumerSources(root)): string[] {
  const kernel = path.join(root, "packages", "kernel");
  const entries = indexEntries(root);
  const sources = kernelSources(root);
  const enums = new Set([...sources.values()].flatMap((text) =>
    [...text.matchAll(/^export (?:const )?enum (\w+)|^export const (\w+) = \{[^;]*?\} as const;/gmsu)].map((match) => match[1] ?? match[2] ?? "")));
  // A parameter typed `Hooks` in any position and under any name, so a reordered or renamed parameter cannot hide one,
  // of an exported function or of an exported constant's arrow or function type.
  const takesHooks = new Set([...sources.values()].flatMap((text) =>
    [...text.matchAll(/^export (?:async )?(?:function\*? (\w+)|const (\w+)\b)/gmu)]
      .filter((match) => /:\s*(?:Readonly<)?Hooks\b/u.test(firstParameterList(text, (match.index ?? 0) + match[0].length) ?? ""))
      .map((match) => match[1] ?? match[2] ?? "")));
  const findings: string[] = [];
  for (const file of files) {
    const relative = path.relative(root, file).split(path.sep).join("/");
    for (const clause of importClauses(readFileSync(file, "utf8"))) {
      const { specifier } = clause;
      const deep = specifier.startsWith(".") && `${path.resolve(path.dirname(file), specifier)}${path.sep}`.startsWith(`${kernel}${path.sep}`);
      if (deep || specifier.startsWith(`${kernelPackage}/`)) {
        findings.push(`G4 ${relative}:${clause.line}: imports ${specifier}; a consumer reaches the kernel through ${kernelPackage} alone`);
        continue;
      }
      if (specifier !== kernelPackage) continue;
      for (const { name, typeOnly } of clause.names) {
        const entry = entries.get(name);
        const at = `G4 ${relative}:${clause.line}: ${name}`;
        if (entry === undefined) findings.push(`${at} is no name the kernel index exports`);
        else if (takesHooks.has(name)) findings.push(`${at} takes the hooks record, which only the run layer supplies`);
        else if (surfaceModule(entry.module)) continue;
        else if ((typeOnly || entry.typeOnly || enums.has(name)) && classify(entry.module.split("/"))[0] === Layer.State) continue;
        else findings.push(`${at} comes from ${entry.module}, outside the host surface`);
      }
    }
  }
  return findings;
}

/** The kernel's admission of a whole program. */
const admissionNames: ReadonlySet<string> = new Set(["admit", "admitAll", "admitLocated"]);

/** The consumers that may call it: the engine API's thread, which its owner can end, and the Temporal host's own port. */
const admissionCallers: ReadonlySet<string> = new Set(["packages/engine-api/src/admission-thread.ts", "packages/temporal-host/src/kernel-port.ts"]);

/**
 * Guard 4's admission clause over `files`, production sources of consumers: nothing bounds what the admission of a program
 * costs, so the engine API and the platform reach it only through the thread that can be ended (`admission-service.ts`).
 * The thread's file refuses to load anywhere else.
 */
export function admissionCallerFindings(root = projectRoot, files: readonly string[] = consumerSources(root)): string[] {
  const findings: string[] = [];
  for (const file of files) {
    const relative = path.relative(root, file).split(path.sep).join("/");
    for (const { specifier, names, line } of importClauses(readFileSync(file, "utf8"))) {
      if (specifier !== kernelPackage || admissionCallers.has(relative)) continue;
      for (const { name, typeOnly } of names) {
        if (!typeOnly && admissionNames.has(name)) findings.push(`G4 ${relative}:${line}: ${name} admits a program in its caller's thread`);
      }
    }
  }
  return findings;
}

/** `text` with every Java comment blanked, newlines kept so a line number still holds; a string, a character or a
 * text block keeps its content, since a path to the kernel is a string. */
export function javaWithoutComments(text: string): string {
  const literal = /"""[\s\S]*?(?<!\\)"""|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'/uy;
  const comment = /\/\/[^\n]*|\/\*[\s\S]*?\*\//uy;
  let out = "";
  for (let at = 0; at < text.length;) {
    literal.lastIndex = at;
    comment.lastIndex = at;
    const kept = literal.exec(text)?.[0];
    const blanked = kept === undefined ? comment.exec(text)?.[0] : undefined;
    const part = kept ?? blanked?.replace(/[^\n]/gu, " ") ?? text[at] ?? "";
    out += part;
    at += Math.max(part.length, 1);
  }
  return out;
}

/** What a Java runner source may not name outside a comment: the kernel's package, its directory, its build output
 * or its native runner. */
const kernelReference = /@bpmn-lean\/kernel|packages\/kernel\b|\bkernelRun\b|\.lake\b/u;

/**
 * Guard 4's Java clause: a CIB runner (`runners/<name>/src`, main and test sources) imports no Java package with a
 * `kernel` segment and names no kernel path, package or binary, so the oracle never runs or reads the kernel it is
 * compared with. A text scan: the runner's Java does not build locally (no JVM in the local loop).
 */
export function javaRunnerFindings(root = projectRoot): string[] {
  const runners = path.join(root, "runners");
  const javaFiles = (directory: string): string[] => !existsSync(directory) ? [] : readdirSync(directory, { withFileTypes: true }).flatMap((entry) =>
    entry.isDirectory() ? javaFiles(path.join(directory, entry.name)) : entry.name.endsWith(".java") ? [path.join(directory, entry.name)] : []);
  const files = (existsSync(runners) ? readdirSync(runners, { withFileTypes: true }) : [])
    .filter((entry) => entry.isDirectory()).flatMap((entry) => javaFiles(path.join(runners, entry.name, "src"))).sort();
  if (files.length === 0) return [emptyInputFinding(4, "runners/<name>/src Java sources")];
  return files.flatMap((file) => {
    const relative = path.relative(root, file).split(path.sep).join("/");
    return javaWithoutComments(readFileSync(file, "utf8")).split("\n").flatMap((line, index) => {
      const imported = /^\s*import\s+(?:static\s+)?([\w.]+)/u.exec(line)?.[1];
      if (imported?.split(".").some((segment) => segment.toLowerCase() === "kernel")) return [`G4 ${relative}:${index + 1}: imports ${imported}; the CIB runner imports no kernel`];
      const named = kernelReference.exec(line)?.[0];
      return named === undefined ? [] : [`G4 ${relative}:${index + 1}: names ${named}; the CIB runner imports no kernel`];
    });
  });
}
