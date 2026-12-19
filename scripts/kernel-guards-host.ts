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

import { TokenKind, tokenizeTypeScript, type Token } from "./kernel-guard-scan.ts";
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

/** Guard 4's host clause over `files`, production sources of consumers. */
export function hostSurfaceFindings(root = projectRoot, files: readonly string[] = consumerSources(root)): string[] {
  const kernel = path.join(root, "packages", "kernel");
  const entries = indexEntries(root);
  const sources = kernelSources(root);
  const enums = new Set([...sources.values()].flatMap((text) =>
    [...text.matchAll(/^export (?:const )?enum (\w+)|^export const (\w+) = \{[^;]*?\} as const;/gmsu)].map((match) => match[1] ?? match[2] ?? "")));
  // A parameter typed `Hooks` in any position and under any name, so a reordered or renamed parameter cannot hide one.
  const takesHooks = new Set([...sources.values()].flatMap((text) =>
    [...text.matchAll(/^export function (\w+)(?:<[^>]*>)?\(([^)]*)\)/gmu)]
      .filter((match) => /:\s*(?:Readonly<)?Hooks\b/u.test(match[2] ?? ""))
      .map((match) => match[1] ?? "")));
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
