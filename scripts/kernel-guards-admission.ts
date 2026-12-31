/**
 * Guard 4's admission clause (docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation). Nothing bounds what the
 * admission of a program costs (28 Parallel Gateways, 69 KiB: 40 s of processor time, 2026-12-28), and the SDK ends a
 * Workflow's code after 5 s on every attempt. So no Workflow reaches the kernel's admission, and whatever else serves
 * callers reaches it only through the process that can be ended (`admission-service.ts`), which it starts by a URL and
 * never imports.
 *
 * The clause follows declarations, not modules: the kernel's run layer holds the step a Workflow calls and the scenario
 * runner, which admits, in one module. A declaration reaches every name it mentions, through imports, re-exports and
 * namespaces, so a call through an object, as `port.admit`, is seen where the object is built. An `import(` names a module
 * where no declaration does, so what a Workflow reaches may hold none.
 *
 * It knows the admission by the kernel's layers alone, so a feature adds nothing here, and the Workflows by the one module
 * their bundle is made of (`workflows.ts`). So it does not see the admission's walks once somebody moves them to another
 * layer, nor a Workflow of another module.
 */
import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";

import { TokenKind, tokenizeTypeScript, type Token } from "./kernel-guard-scan.ts";
import { consumerSources } from "./kernel-guards-host.ts";
import { classify, Layer, projectRoot } from "./kernel-structure.ts";

const workflowEntry = "packages/temporal-host/src/workflows.ts";

/** The entries of whatever package whose users run programs in their own process to test: they admit there, as the kernel's runner does. */
const testEntries: ReadonlySet<string> = new Set(["./testing", "./memory-host"]);

/** Where much of what stands behind such an entry lives: of this package only what its other entries reach serves callers. */
const hostSources = "packages/temporal-host/src/";

type Target = Readonly<{ specifier: string; name: string }>;

interface ModuleNames {
  /** Each top-level declaration's tokens; what runs as the module loads stands under the empty name. */
  readonly declared: ReadonlyMap<string, readonly Token[]>;
  /** What each imported or re-exported name stands for, `*` for a whole module. */
  readonly imported: ReadonlyMap<string, Target>;
  readonly exported: ReadonlyMap<string, Target>;
  /** The modules whose every export is passed on. */
  readonly passedOn: readonly string[];
}

const isWord = (token: Token | undefined, text?: string): boolean => token?.kind === TokenKind.Word && (text === undefined || token.text === text);

/** The `name as alias` pairs of a brace list, those of types left out. */
function bracedNames(tokens: readonly Token[]): (readonly [name: string, alias: string])[] {
  const open = tokens.findIndex(({ text }) => text === "{");
  if (open < 0) return [];
  const names: (readonly [string, string])[] = [];
  let entry: string[] = [];
  for (const { text } of tokens.slice(open + 1)) {
    if (text !== "," && text !== "}") { entry.push(text); continue; }
    const typeOnly = entry[0] === "type" && entry.length > 1 && entry[1] !== "as";
    if (entry.length > 0 && !typeOnly) names.push([entry[0]!, entry.at(-1)!]);
    entry = [];
    if (text === "}") break;
  }
  return names;
}

/** `text` read as top-level statements, each of which begins with a word in the first column, as the repository writes them. */
export function moduleNames(text: string): ModuleNames {
  const { tokens } = tokenizeTypeScript(text);
  const statements: Token[][] = [];
  let depth = 0;
  for (const token of tokens) {
    if (statements.length === 0 || (depth === 0 && token.column === 0 && token.kind === TokenKind.Word)) statements.push([]);
    statements.at(-1)!.push(token);
    if (token.kind === TokenKind.Punct) depth += "([{".includes(token.text) ? 1 : ")]}".includes(token.text) ? -1 : 0;
  }
  const declared = new Map<string, Token[]>([["", []]]);
  const imported = new Map<string, Target>();
  const exported = new Map<string, Target>();
  const passedOn: string[] = [];
  for (const statement of statements) {
    const from = statement.findIndex((token, at) => isWord(token, "from") && statement[at + 1]?.kind === TokenKind.String);
    const specifier = from < 0 ? null : statement[from + 1]!.text;
    const [first, second] = statement;
    if (isWord(first, "import") && second?.text !== "(" && second?.text !== ".") {
      if (specifier === null || (isWord(second, "type") && statement[2]?.text !== "from")) continue;
      const clause = statement.slice(1, from);
      for (const [name, alias] of bracedNames(clause)) imported.set(alias, { specifier, name });
      const star = clause.findIndex(({ text }) => text === "*");
      if (star >= 0) imported.set(clause[star + 2]!.text, { specifier, name: "*" });
      if (isWord(clause[0])) imported.set(clause[0]!.text, { specifier, name: "default" });
      continue;
    }
    if (isWord(first, "export") && (second?.text === "{" || second?.text === "*")) {
      if (second.text === "*") passedOn.push(specifier!);
      for (const [name, alias] of bracedNames(statement)) exported.set(alias, { specifier: specifier ?? "", name });
      continue;
    }
    const at = statement.findIndex((token) => !isWord(token) || !/^(?:export|default|declare|async|abstract)$/u.test(token.text));
    const keyword = statement[at]?.text;
    if (keyword === "type" || keyword === "interface" || (isWord(first, "export") && isWord(second, "type"))) continue;
    if (keyword === "function" || keyword === "class" || keyword === "enum" || (keyword === "const" && isWord(statement[at + 1], "enum"))) {
      const name = statement.slice(at + 1).find((token) => isWord(token) && token.text !== "enum");
      if (name !== undefined) declared.set(name.text, statement);
    } else if (keyword === "const" || keyword === "let" || keyword === "var") {
      const end = statement.findIndex((token, index) => index > at && (token.text === "=" || token.text === ":" && statement[at + 1]?.kind === TokenKind.Word));
      for (const token of statement.slice(at + 1, end < 0 ? undefined : end)) if (isWord(token)) declared.set(token.text, statement);
    } else declared.get("")!.push(...statement);
  }
  return { declared, imported, exported, passedOn };
}

/** The names a declaration may read, a member of a namespace with its namespace; a property's own name is none. */
function mentioned(tokens: readonly Token[]): (readonly [name: string, member: string | null])[] {
  return tokens.flatMap((token, at) => {
    const [before, after] = [tokens[at - 1]?.text, tokens[at + 1]?.text];
    if (!isWord(token) || before === "." || before === "?.") return [];
    if (after === ":" && (before === "{" || before === "," || before === "(")) return [];
    return [[token.text, after === "." && isWord(tokens[at + 2]) ? tokens[at + 2]!.text : null] as const];
  });
}

/** Whether a function's first parameter list mentions a whole `Program`. */
function takesProgram(tokens: readonly Token[]): boolean {
  let depth = 0;
  for (const token of tokens.slice(tokens.findIndex(({ text }) => text === "("))) {
    if (token.text === "(") depth += 1;
    else if (token.text === ")" && (depth -= 1) === 0) return false;
    else if (isWord(token, "Program")) return true;
  }
  return false;
}

/** The workspace's packages by name, each with the source module behind each of its entries. */
function workspaceEntries(root: string): Map<string, Map<string, string>> {
  const directories = (at: string): string[] => !existsSync(path.join(root, at)) ? []
    : readdirSync(path.join(root, at), { withFileTypes: true }).filter((entry) => entry.isDirectory()).map((entry) => `${at}/${entry.name}`);
  const packages = new Map<string, Map<string, string>>();
  for (const directory of [...directories("packages"), ...directories("platform"), ...directories("platform").flatMap(directories)]) {
    const manifest = path.join(root, directory, "package.json");
    if (!existsSync(manifest)) continue;
    const { name, exports } = JSON.parse(readFileSync(manifest, "utf8")) as { name?: string; exports?: Readonly<Record<string, string | Readonly<{ import?: string }>>> };
    const entries = Object.entries(exports ?? {}).flatMap(([entry, target]) => {
      const built = typeof target === "string" ? target : target.import;
      return built === undefined ? [] : [[entry, `${directory}/${built.replace(/^\.\/(?:dist\/)?/u, built.includes("dist/") ? "src/" : "").replace(/\.js$/u, ".ts")}`] as const];
    });
    if (name !== undefined) packages.set(name, new Map(entries));
  }
  return packages;
}

/** A declaration on the way to the admission, with the one that reached it. */
type Reached = Readonly<{ file: string; name: string; by: Reached | null }>;

/** Guard 4's admission clause over the tree at `root`: each way from a Workflow, or from what else serves callers, to the kernel's admission. */
export function admissionReachFindings(root = projectRoot): string[] {
  const packages = workspaceEntries(root);
  const modules = new Map<string, ModuleNames>();
  const moduleOf = (file: string): ModuleNames => {
    const known = modules.get(file) ?? moduleNames(readFileSync(path.join(root, file), "utf8"));
    modules.set(file, known);
    return known;
  };
  const resolved = (file: string, specifier: string): string | null => {
    if (!specifier.startsWith(".")) {
      const [name] = [...packages.keys()].filter((candidate) => specifier === candidate || specifier.startsWith(`${candidate}/`));
      return name === undefined ? null : packages.get(name)!.get(`.${specifier.slice(name.length)}`) ?? null;
    }
    const joined = path.posix.join(path.posix.dirname(file), specifier).replace(/\.js$/u, "");
    return [joined, `${joined}.ts`, `${joined}.tsx`].find((candidate) => /\.tsx?$/u.test(candidate) && existsSync(path.join(root, candidate))) ?? null;
  };
  /** Where `name`, as `file` exports it, is declared; every declaration of the module for `*`. */
  const declarations = (file: string, name: string): (readonly [file: string, name: string])[] => {
    const { declared, exported, passedOn } = moduleOf(file);
    if (name === "*") return [...[...declared.keys()].map((own) => [file, own] as const), ...[...exported.keys()].flatMap((own) => declarations(file, own))];
    const passed = exported.get(name);
    if (passed?.specifier === "") return read(file, passed.name, null);
    if (passed !== undefined) return through(file, passed);
    if (declared.has(name)) return [[file, name]];
    return passedOn.flatMap((specifier) => through(file, { specifier, name }));
  };
  const through = (file: string, { specifier, name }: Target): (readonly [string, string])[] => {
    const target = resolved(file, specifier);
    return target === null ? [] : [[target, ""], ...declarations(target, name)];
  };
  /** Where a name that `file` mentions is declared, `member` of it if it stands for a whole module. */
  const read = (file: string, name: string, member: string | null): (readonly [string, string])[] => {
    const { declared, imported } = moduleOf(file);
    if (declared.has(name)) return [[file, name]];
    const from = imported.get(name);
    return from === undefined ? [] : through(file, from.name === "*" ? { ...from, name: member ?? "*" } : from);
  };

  const admissionLayer = (file: string): boolean => {
    const kernel = "packages/kernel/src/";
    if (!file.startsWith(kernel)) return false;
    const [layer] = classify(file.slice(kernel.length, -".ts".length).split("/"));
    return layer === Layer.Admission || layer === Layer.AdmissionRegistry;
  };
  const findings: string[] = [];
  const wayTo = (reached: Reached): string => {
    const way: string[] = [];
    for (let at: Reached | null = reached; at !== null; at = at.by) way.unshift(at.name === "" ? path.posix.basename(at.file) : at.name);
    return way.join(" > ");
  };
  const follow = (what: string, starts: readonly string[], refused: (file: string, name: string) => boolean, importing: (reached: Reached) => void = () => undefined): void => {
    const seen = new Set<string>();
    const queue: Reached[] = [];
    const visit = (file: string, name: string, by: Reached | null): void => {
      const key = `${file}#${name}`;
      if (seen.has(key)) return;
      seen.add(key);
      const reached = { file, name, by };
      if (!refused(file, name)) { queue.push(reached); return; }
      findings.push(`G4 ${by?.file ?? file}: ${what} reaches the kernel's admission: ${wayTo(reached)}`);
    };
    for (const file of starts) for (const [at, name] of declarations(file, "*")) visit(at, name, null);
    for (let next = queue.shift(); next !== undefined; next = queue.shift()) {
      const tokens = moduleOf(next.file).declared.get(next.name) ?? [];
      if (tokens.some((token, at) => isWord(token, "import") && tokens[at + 1]?.text === "(" && tokens[at - 1]?.text !== ".")) importing(next);
      for (const [name, member] of mentioned(tokens)) {
        for (const [file, declaration] of read(next.file, name, member)) visit(file, declaration, next);
      }
    }
  };
  follow("a Workflow", [workflowEntry], (file, name) => name !== "" && admissionLayer(file),
    (reached) => { findings.push(`G4 ${reached.file}: a Workflow reaches an import( that this guard cannot follow: ${wayTo(reached)}`); });
  const relative = (file: string): string => path.relative(root, file).split(path.sep).join("/");
  const entries = [...packages.values()].flatMap((ofOne) => [...ofOne]);
  const forTests = new Set(entries.filter(([entry]) => testEntries.has(entry)).map(([, file]) => file));
  const serving = [...consumerSources(root).map(relative).filter((file) => !file.startsWith(hostSources)),
    ...entries.map(([, file]) => file).filter((file) => file.startsWith(hostSources))].filter((file) => file !== workflowEntry && !forTests.has(file));
  follow("what serves callers", serving, (file, name) => admissionLayer(file) && takesProgram(moduleOf(file).declared.get(name) ?? []));
  return findings.sort();
}
