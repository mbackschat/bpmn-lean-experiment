/**
 * Source scans for the structural guards of the kernel rewrite proposal
 * (docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation): layering (guard 4), the shape and size
 * ceilings (guards 9 and 10), the feature file limit and profiles as data (guard 7), over the Lean kernel and its TypeScript transcription.
 * Closed dispatch and no catch-all (guards 1 and 2) read the built environment instead (`kernel-dispatch.lean`).
 */
import { existsSync, readdirSync, readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { emptyInputFinding, normalizeSegment, pairKeyOf, TokenKind, tokenizeLean, tokenizeTypeScript } from "./kernel-guard-scan.ts";
import { analyzeLeanSource } from "./lean-source-analysis.ts";
import { landedStages, planStages } from "./shape-ledger.ts";
import { sizeFindings } from "./source-measure.ts";
import { typeScriptModuleSpecifiersFromSource } from "./platform-product-boundary.ts";

export const projectRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");

/** A kernel module by layer: Lean modules use dotted names under `Kernel`, TypeScript files the same layering. */
export const Layer = {
  Il: "il",
  Codec: "codec",
  State: "state",
  Hooks: "hooks",
  Feature: "feature",
  Admission: "admission",
  Dispatch: "dispatch",
  Registry: "registry",
  AdmissionRegistry: "admissionRegistry",
  Run: "run",
  Laws: "laws",
  Proofs: "proofs",
  Root: "root",
} as const;

export type Layer = typeof Layer[keyof typeof Layer];

export type Module = Readonly<{ name: string; layer: Layer; family: string; file: string; imports: readonly string[] }>;

/** Which layers a layer may import; a feature, admission or dispatch module may also import its own family's modules,
 * so a family splits into paired parts instead of outgrowing the size target, and the runner its own parts. A `Laws`
 * module may also import the executable family it states laws for (`Laws.Admission` the admission modules,
 * `Laws.AdmissionRegistry` the admission registry), and a `Proofs` module reaches `Step` besides the
 * `Laws` it composes; no executable layer imports `Laws` or `Proofs`. */
const mayImport: Readonly<Record<Layer, readonly Layer[]>> = {
  [Layer.Il]: [Layer.Il],
  [Layer.Codec]: [Layer.Il, Layer.State, Layer.Codec],
  [Layer.State]: [Layer.Il, Layer.State],
  [Layer.Hooks]: [Layer.Il, Layer.State],
  [Layer.Feature]: [Layer.Il, Layer.State, Layer.Hooks],
  [Layer.Admission]: [Layer.Il],
  [Layer.Dispatch]: [Layer.Il, Layer.State, Layer.Hooks],
  [Layer.Registry]: [Layer.Il, Layer.State, Layer.Hooks, Layer.Feature],
  [Layer.AdmissionRegistry]: [Layer.Il, Layer.Admission],
  [Layer.Run]: [Layer.Il, Layer.Codec, Layer.State, Layer.Hooks, Layer.Dispatch, Layer.Registry, Layer.AdmissionRegistry, Layer.Run],
  [Layer.Laws]: [Layer.Il, Layer.State, Layer.Hooks, Layer.Laws],
  [Layer.Proofs]: [Layer.Il, Layer.State, Layer.Hooks, Layer.Laws, Layer.Proofs],
  [Layer.Root]: Object.values(Layer),
};

/** Only these layers may import outside the kernel: Lean's JSON in the codec and the runner's IO. */
const foreignImports: ReadonlySet<Layer> = new Set([Layer.Codec, Layer.Run]);

/** The one container import outside the kernel: the state's ordered map, admitted only in the alias module that names
 * it for the rest of the kernel (KD1, owner decision 2026-11-17). */
const admittedForeignImport = { file: "Kernel/State/Map.lean", imported: "Std.Data.ExtTreeMap" } as const;

/** `[layer, family]` of a path segment list under `Kernel/` or `packages/kernel/src/`, normalized to kebab-free
 * lower case so that `Feature/Work.lean` and `feature/work.ts` classify alike. */
export function classify(segments: readonly string[]): readonly [Layer, string] {
  const [head = "", second = ""] = segments.map((segment) => segment.replace(/[-_]/gu, "").toLowerCase());
  switch (head) {
    case "il": return second === "codec" ? [Layer.Codec, ""] : [Layer.Il, ""];
    case "state": return [Layer.State, ""];
    case "hooks": return [Layer.Hooks, ""];
    case "feature": return [Layer.Feature, second];
    case "admission": return [Layer.Admission, second];
    case "step":
    case "publish":
    case "host":
    case "population": return [Layer.Dispatch, head];
    case "registry": return [Layer.Registry, ""];
    case "admissionregistry": return [Layer.AdmissionRegistry, ""];
    case "run": return [Layer.Run, ""];
    case "laws": return [Layer.Laws, second];
    case "proofs": return [Layer.Proofs, second];
    case "index":
    case "kernel": return [Layer.Root, ""];
    default: throw new Error(`unclassified kernel module: ${segments.join("/")}`);
  }
}

function files(directory: string, extension: string): string[] {
  return readdirSync(directory, { withFileTypes: true }).flatMap((entry) => {
    const full = path.join(directory, entry.name);
    if (entry.isDirectory()) return files(full, extension);
    return entry.name.endsWith(extension) ? [full] : [];
  });
}

export function leanModules(root = projectRoot): Module[] {
  const kernel = path.join(root, "Kernel");
  const modules = [path.join(root, "Kernel.lean"), ...files(kernel, ".lean")];
  return modules.map((file) => {
    const relative = path.relative(root, file).slice(0, -".lean".length);
    const segments = relative === "Kernel" ? ["kernel"] : relative.split(path.sep).slice(1);
    const [layer, family] = classify(segments);
    const imports = [...readFileSync(file, "utf8").matchAll(/^(?:public |meta )*import (?:all )?([\w.]+)/gmu)]
      .map((match) => match[1] ?? "");
    return { name: relative.split(path.sep).join("."), layer, family, file: path.relative(root, file), imports };
  });
}

export function typeScriptModules(root = projectRoot): Module[] {
  const source = path.join(root, "packages", "kernel", "src");
  return files(source, ".ts").map((file) => {
    const relative = path.relative(source, file).slice(0, -".ts".length);
    const [layer, family] = classify(relative.split(path.sep));
    const text = readFileSync(file, "utf8");
    // Static `from` clauses, side-effect imports, literal dynamic imports and `require`, in either quote; a dynamic
    // import of a computed specifier is the dynamic-code scan's finding, not a module edge.
    const imports = [
      ...text.matchAll(/^\s*(?:import|export)\b[^;]*?\bfrom\s*["']([^"']+)["']/gmsu),
      ...text.matchAll(/^\s*import\s*["']([^"']+)["']/gmu),
      // A template literal without substitutions is as static a specifier as a quoted one.
      ...text.matchAll(/\b(?:import|require)\s*\(\s*(?:"([^"]+)"|'([^']+)'|`([^`$]+)`)\s*\)/gu),
    ]
      .map((match) => match[1] ?? match[2] ?? match[3] ?? "")
      .map((specifier) => specifier.startsWith(".")
        ? path.relative(source, path.resolve(path.dirname(file), specifier)).replace(/\.js$/u, "")
        : specifier);
    return { name: relative, layer, family, file: path.relative(root, file), imports };
  });
}

/**
 * Guard 4's acyclic clause for the TypeScript kernel, whose layer table admits imports within a layer and a family: each
 * import cycle among `modules`, type-only imports included, since a Lean module can name no type of a module importing
 * it, as its sorted member names. Lean's compiler refuses a cycle itself.
 */
export function importCycleFindings(modules: readonly Module[]): string[] {
  const edges = new Map(modules.map((module) => [module.name, module.imports]));
  const order = new Map<string, number>();
  const low = new Map<string, number>();
  const open: string[] = [];
  const findings: string[] = [];
  const visit = (name: string): void => {
    order.set(name, order.size);
    low.set(name, order.get(name) ?? 0);
    open.push(name);
    for (const next of edges.get(name) ?? []) {
      if (!edges.has(next)) continue;
      if (!order.has(next)) visit(next);
      if (open.includes(next)) low.set(name, Math.min(low.get(name) ?? 0, low.get(next) ?? 0));
    }
    if (low.get(name) !== order.get(name)) return;
    const members = open.splice(open.indexOf(name));
    if (members.length > 1 || (edges.get(name) ?? []).includes(name)) {
      findings.push(`import cycle: ${members.sort((left, right) => (left < right ? -1 : left > right ? 1 : 0)).join(" -> ")}`);
    }
  };
  for (const name of edges.keys()) if (!order.has(name)) visit(name);
  return findings.sort();
}

/** Guard 4: every import follows the layer table, features, admissions and dispatch modules import no other family
 * (population may import step), only the codec and the runner reach outside the kernel, no executable module imports
 * `Laws`, and the TypeScript kernel has no laws layer. */
export function layeringFindings(modules: readonly Module[], isKernel: (name: string) => boolean): string[] {
  const byName = new Map(modules.map((module) => [module.name, module]));
  // Laws are Lean-only: the TypeScript kernel transcribes the executable modules, and only the generated Lean root,
  // which nothing executable imports, may import a Laws module.
  const isLean = (module: Module): boolean => module.file.endsWith(".lean");
  const importFindings = (module: Module, imported: string): string[] => {
    const target = byName.get(imported);
    if (target === undefined) {
      if (isKernel(imported)) return [`${module.file}: imports unknown kernel module ${imported}`];
      // Guard 4's TypeScript clause (K1): outside itself the TypeScript kernel imports only `node:` built-ins, the
      // checkable part of the no-transplant boundary, and never a path that leaves `packages/kernel/src`.
      const typeScript = module.file.endsWith(".ts");
      if (typeScript && imported.startsWith("..")) return [`${module.file}: imports ${imported}, outside packages/kernel/src`];
      if (typeScript && !imported.startsWith("node:")) {
        return [`${module.file}: imports ${imported}, but the TypeScript kernel imports only node: built-ins from outside itself`];
      }
      const admitted = module.file === admittedForeignImport.file && imported === admittedForeignImport.imported;
      return admitted || foreignImports.has(module.layer) || module.layer === Layer.Root ? [] : [`${module.file}: imports ${imported} outside the kernel`];
    }
    const sameFamily = target.layer === module.layer && target.family === module.family &&
      (module.layer === Layer.Feature || module.layer === Layer.Admission || module.layer === Layer.Dispatch);
    // The population layer drives each instance through the one step function (proposal, module table and guard 13).
    const populationSteps = module.layer === Layer.Dispatch && module.family === "population" &&
      target.layer === Layer.Dispatch && target.family === "step";
    // `Kernel.Laws.<F>` states the rules of the feature or dispatch family `F`, and `Kernel.Laws.Registry` those of the
    // registry (proposal, module table).
    const ownLaws = module.layer === Layer.Laws && (target.family === module.family &&
      (target.layer === Layer.Feature || target.layer === Layer.Dispatch) ||
      target.layer === Layer.Registry && module.family === "registry" ||
      target.layer === Layer.Admission && module.family === "admission" ||
      target.layer === Layer.AdmissionRegistry && module.family === "admissionregistry");
    // `Kernel.Proofs.*` reaches `Step` itself, and no other dispatch module (proposal, module table).
    const proofsStep = module.layer === Layer.Proofs && target.layer === Layer.Dispatch && target.family === "step";
    const typeScriptRootLaws = module.layer === Layer.Root && (target.layer === Layer.Laws || target.layer === Layer.Proofs) &&
      !isLean(module);
    if (!typeScriptRootLaws && (sameFamily || populationSteps || ownLaws || proofsStep || mayImport[module.layer].includes(target.layer))) return [];
    return [`${module.file}: ${module.layer} module imports ${target.layer} module ${imported}`];
  };
  return modules.flatMap((module) => [
    ...(module.layer === Layer.Laws && !isLean(module) ? [`${module.file}: the TypeScript kernel has no laws layer`] : []),
    ...(module.layer === Layer.Proofs && !isLean(module) ? [`${module.file}: the TypeScript kernel has no proofs layer`] : []),
    ...module.imports.flatMap((imported) => importFindings(module, imported)),
  ]);
}

/** Guard 4's TypeScript manifest clause (K1): the kernel package declares no dependency of any kind, so nothing
 * outside `node:` can be installed for it to import. */
export function kernelManifestFindings(root = projectRoot): string[] {
  const manifest = JSON.parse(readFileSync(path.join(root, "packages", "kernel", "package.json"), "utf8")) as Record<string, unknown>;
  return Object.keys(manifest)
    .filter((key) => /dependencies$/iu.test(key))
    .map((key) => `packages/kernel/package.json: declares ${key}, but the kernel depends on nothing`);
}

/** Guard 4's reader clause (A1, REWRITE-2-PROPOSAL "Admission and normalization stay separate steps"): `bpmn-source`
 * reads a document into IL JSON and admits nothing, so its sources import no part of the kernel, by package or by a path
 * into `packages/kernel`, and its manifest declares no kernel dependency; the kernel half is the TypeScript clause above,
 * under which the kernel imports only `node:` built-ins. */
export function readerKernelFindings(root = projectRoot): string[] {
  const reader = path.join(root, "packages", "bpmn-source");
  const kernel = path.join(root, "packages", "kernel");
  const findings: string[] = [];
  const manifest = JSON.parse(readFileSync(path.join(reader, "package.json"), "utf8")) as Record<string, unknown>;
  for (const [field, declared] of Object.entries(manifest)) {
    if (!/dependencies$/iu.test(field) || declared === null || typeof declared !== "object") continue;
    if (Object.hasOwn(declared, "@bpmn-lean/kernel")) findings.push(`packages/bpmn-source/package.json: ${field} declares @bpmn-lean/kernel`);
  }
  const sources = path.join(reader, "src");
  const files = existsSync(sources) ? readdirSync(sources, { recursive: true, encoding: "utf8" }).filter((file) => file.endsWith(".ts")) : [];
  for (const file of files.sort()) {
    const absolute = path.join(sources, file);
    for (const specifier of typeScriptModuleSpecifiersFromSource(readFileSync(absolute, "utf8"))) {
      const reaches = specifier === "@bpmn-lean/kernel" || specifier.startsWith("@bpmn-lean/kernel/") ||
        specifier.startsWith(".") && `${path.resolve(path.dirname(absolute), specifier)}${path.sep}`.startsWith(`${kernel}${path.sep}`);
      if (reaches) findings.push(`${path.relative(root, absolute).split(path.sep).join("/")}: imports ${specifier}`);
    }
  }
  return findings.sort();
}

/**
 * The architecture's feature limit (docs/kernel/ARCHITECTURE-SPEC.md "Modules and build shape"): one feature's rules
 * span at most three files in each language. A larger feature becomes sub-features, each a feature of its own that the
 * others reach through their own hooks records, which `Kernel.Registry` fills.
 */
export function featureFileFindings(modules: readonly Module[]): string[] {
  const counts = new Map<string, string[]>();
  for (const module of modules) {
    if (module.layer !== Layer.Feature) continue;
    counts.set(module.family, [...(counts.get(module.family) ?? []), module.file]);
  }
  if (counts.size === 0) return ["feature file limit: read no feature modules"];
  return [...counts].filter(([, files]) => files.length > 3)
    .map(([family, files]) => `feature ${family}: ${files.length} files, above three (${[...files].sort().join(", ")})`);
}

/** The modules a source opens with `import all`. */
function importsAll(source: string): string[] {
  return [...source.matchAll(/^(?:public )?(?:meta )?import all ([\w.]+)/gmu)].map((match) => match[1] ?? "");
}

/** `Kernel/Laws/Step/Stale.lean` to `Step.Stale`, the path of the executable module it states laws for; `undefined`
 * outside `Kernel/Laws`. */
function lawsPath(relative: string): string | undefined {
  return /^Kernel\/Laws\/([^.]+)\.lean$/u.exec(relative.split(path.sep).join("/"))?.[1]?.split("/").join(".");
}

/** Whether module path `inner` is `outer` or one of its submodules. */
function within(inner: string, outer: string): boolean {
  return inner === outer || inner.startsWith(`${outer}.`);
}

/** Guard 5's module-system clause: `import all` only in `Kernel/Laws/<X>.lean` or its namesake submodule
 * `Kernel/Laws/<X>/<Sub>.lean`, and only of the executable module whose body it states laws for, `Kernel.Feature.<X>`
 * or `Kernel.<X>` (`…<X>.<Sub>` for a submodule), or one of that module's submodules; a body a deeper namesake `Laws`
 * module opens is opened by no other. An executable module's body is seen only by its own `Laws` module, so a body
 * edit is never an interface edit for anything else. Ownership follows the opener rather than the file's existence:
 * `Laws.Population.Timers` shares an executable submodule's name yet reads no body, and leaves it to
 * `Laws.Population`. The admission family has no executable root module, so `Laws.Admission` itself owns no body: each
 * `Admission.<F>` body belongs to `Laws.Admission.<F>` (module table, KD4). */
function importAllFindings(relative: string, source: string, openers: ReadonlyMap<string, readonly string[]>): string[] {
  const own = lawsPath(relative);
  return importsAll(source).flatMap((imported) => {
    if (own === undefined) return [`${relative}: import all outside Laws`];
    const body = imported.replace(/^Kernel\.(?:Feature\.)?/u, "");
    if (!imported.startsWith("Kernel.") || !within(body, own) || own === "Admission") {
      return [`${relative}: import all ${imported} outside its own Laws module`];
    }
    const deeper = (openers.get(imported) ?? []).filter((other) => {
      const otherOwn = lawsPath(other);
      return otherOwn !== undefined && otherOwn !== own && within(otherOwn, own) && within(body, otherOwn);
    });
    return deeper.map((other) => `${relative}: import all ${imported}, whose body ${other} opens`);
  });
}

/** Guard 5's exposure clause: no executable module is `@[expose]`, so every body stays hidden from importers and a body
 * edit is never an interface edit (cause 3). An executable module is any Lean module under `Kernel` outside `Kernel/Laws`
 * and `Kernel/Proofs`; the attribute counts in any attribute list (`@[inline, expose]`) and on a section, and nowhere in
 * a comment or literal. Each finding names the line and the declaration or section it exposes. */
function exposeFindings(relative: string, source: string): string[] {
  const file = relative.split(path.sep).join("/");
  if (!/^Kernel(?:\/.*)?\.lean$/u.test(file) || /^Kernel\/(?:Laws|Proofs)\//u.test(file)) return [];
  const code = analyzeLeanSource(source).code;
  return [...code.matchAll(/@\[[^\]]*\bexpose\b[^\]]*\]\s*(?:(?:public|private|protected|noncomputable|partial)\s+)*(\w+)\s*([^\s(:]*)/gu)]
    .map((match) => {
      const line = code.slice(0, match.index).split("\n").length;
      const declared = match[1] === "section" ? "section" : (match[2] ?? "");
      return `${file}:${line}: @[expose] in an executable module (${declared})`;
    });
}

/** Guard 5's private clause: no declaration of an executable module is `private`, so its `Laws` module, which opens the
 * body, can state a law about every helper (no private-equation helpers). The codec (`Kernel/IL/Codec`), which has no
 * `Laws` module, keeps its private decoders; the modifier counts on any declaration and nowhere in a comment or literal. */
function privateFindings(relative: string, source: string): string[] {
  const file = relative.split(path.sep).join("/");
  if (!/^Kernel(?:\/.*)?\.lean$/u.test(file) || /^Kernel\/(?:Laws|Proofs|IL\/Codec)(?:\/|\.lean$)/u.test(file)) return [];
  const code = analyzeLeanSource(source).code;
  return [...code.matchAll(/\bprivate\s+(?:(?:noncomputable|partial|protected|unsafe|nonrec)\s+)*(\w+)\s*([^\s(:]*)/gu)].map((match) => {
    const line = code.slice(0, match.index).split("\n").length;
    return `${file}:${line}: private ${match[1] ?? ""} in an executable module (${match[2] ?? ""})`;
  });
}

/** Guards 5, 9 and 10: a file above the source-size ceiling, `Step` above 600, `import all` outside a module's own `Laws`
 * module, `@[expose]` or a `private` declaration in an executable module, `export *`. */
export function shapeFindings(root = projectRoot): string[] {
  const scanned = [
    path.join(root, "Kernel.lean"),
    ...files(path.join(root, "Kernel"), ".lean"),
    ...files(path.join(root, "packages", "kernel", "src"), ".ts"),
    ...files(path.join(root, "packages", "bpmn-source", "src"), ".ts"),
  ];
  const sources = new Map(scanned.map((file) => [path.relative(root, file), readFileSync(file, "utf8")] as const));
  const openers = new Map<string, string[]>();
  for (const [relative, source] of sources) {
    for (const imported of importsAll(source)) openers.set(imported, [...(openers.get(imported) ?? []), relative.split(path.sep).join("/")]);
  }
  return [...sources].flatMap(([relative, source]) => {
    const nonblank = source.split("\n").filter((line) => line.trim() !== "").length;
    const findings: string[] = [];
    findings.push(...sizeFindings(relative, source));
    if ((relative === path.join("Kernel", "Step.lean") || relative.endsWith(path.join("kernel", "src", "step.ts"))) && nonblank > 600) {
      findings.push(`${relative}: ${nonblank} nonblank lines, above Step's 600`);
    }
    findings.push(...importAllFindings(relative, source, openers));
    findings.push(...exposeFindings(relative, source));
    findings.push(...privateFindings(relative, source));
    if (/^export \*/mu.test(source) && relative.startsWith(path.join("packages", "kernel"))) {
      findings.push(`${relative}: export *`);
    }
    return findings;
  });
}

/** A module path normalized for pairing: lower case, separators kept, dashes and underscores dropped. */
function pairKey(segments: readonly string[]): string {
  return segments.map((segment) => segment.replace(/[-_]/gu, "").toLowerCase()).join("/");
}

/**
 * The one TypeScript module guard 8 admits without a Lean pair: the State codec, which only the host reads and Lean never
 * serializes (owner decision 2026-12-12). Its oracle replaces the pair: `packages/differential/test/state-codec.test.ts`
 * round-trips every committed state of the single-instance corpus scenarios and checks at the type level that the wire
 * covers every State field. The path is the whole exemption, so a sibling module still needs its Lean pair.
 */
export const stateCodecModule = "state/codec";

/** Guard 8: every Lean executable module has a TypeScript file of the same normalized path, and the reverse. The
 * generated Lean root and the TypeScript export index have no pair, nor has `stateCodecModule`; `Laws` and `Proofs` are
 * not executable. */
export function pairingFindings(root = projectRoot): string[] {
  const lean = new Set(files(path.join(root, "Kernel"), ".lean")
    .map((file) => path.relative(path.join(root, "Kernel"), file).slice(0, -".lean".length).split(path.sep))
    .filter((segments) => segments[0] !== "Laws" && segments[0] !== "Proofs")
    .map(pairKey));
  const typeScript = new Set(files(path.join(root, "packages", "kernel", "src"), ".ts")
    .map((file) => path.relative(path.join(root, "packages", "kernel", "src"), file).slice(0, -".ts".length).split(path.sep))
    .filter((segments) => !(segments.length === 1 && segments[0] === "index"))
    .map(pairKey)
    .filter((key) => key !== stateCodecModule));
  return [
    ...[...lean].filter((key) => !typeScript.has(key)).map((key) => `Lean module without a TypeScript pair: ${key}`),
    ...[...typeScript].filter((key) => !lean.has(key)).map((key) => `TypeScript module without a Lean pair: ${key}`),
  ].sort();
}

/**
 * Guard 8's same-commit half: a commit that changes one half of a paired executable module changes the other in the
 * same commit, or its message names the half that needs no change, one line per module:
 * `guard-exception(8): <module>: <reason>`, the module spelled as its TypeScript path under `packages/kernel/src` without
 * the extension. Whether an edit changes behaviour is not decidable from text, so every edit of one half counts, a
 * comment's included; the State codec has no other half.
 */
export function pairedChangeFindings(commits: ReadonlyArray<Readonly<{ sha: string; subject: string; message: string; files: readonly string[] }>>): string[] {
  return commits.flatMap((commit) => {
    const keys = (extension: string): Set<string> => new Set(commit.files.filter((file) => file.endsWith(extension))
      .map(pairKeyOf).filter((key): key is string => key !== null && key !== stateCodecModule));
    const [lean, typeScript] = [keys(".lean"), keys(".ts")];
    const marked = new Set([...commit.message.matchAll(/^guard-exception\(8\): ([\w/.-]+): .{10,}$/gmu)]
      .map((mark) => (mark[1] ?? "").split("/").map(normalizeSegment).join("/")));
    const alone = [...[...lean].filter((key) => !typeScript.has(key)).map((key) => `${key} changes in Lean alone`),
      ...[...typeScript].filter((key) => !lean.has(key)).map((key) => `${key} changes in TypeScript alone`)];
    return alone.filter((line) => !marked.has(line.split(" ")[0] ?? ""))
      .map((line) => `G8 ${commit.sha.slice(0, 8)} ${commit.subject}: ${line}, with no guard-exception(8) line naming it`);
  });
}

/** Guard 5: every feature module `Kernel/Feature/<F>.lean` has its declarative `Kernel/Laws/<F>.lean`, written with the
 * feature (docs/kernel/ARCHITECTURE-SPEC.md#risks); a feature's sub-modules share its one Laws module. */
export function lawsFindings(root = projectRoot): string[] {
  const directory = (name: string): string[] => {
    try {
      return readdirSync(path.join(root, "Kernel", name)).filter((file) => file.endsWith(".lean")).map((file) => file.slice(0, -".lean".length));
    } catch {
      return [];
    }
  };
  const features = directory("Feature");
  if (features.length === 0) return ["read no Kernel/Feature module; a renamed directory must not empty the guard's input"];
  const laws = new Set(directory("Laws"));
  return features.filter((feature) => !laws.has(feature)).sort().map((feature) => `Kernel/Feature/${feature}.lean has no Kernel/Laws/${feature}.lean`);
}

/** `Admission/Flow` and `Feature/Flow` to `flow`: the two halves of one family, which name a construct's admission
 * check and its execution alike. */
function admissionOrFeatureFamily(relative: string): string | null {
  const match = /^(?:Kernel\/|packages\/kernel\/src\/)(?:Admission|admission|Feature|feature)\/([^/.]+)/u.exec(relative);
  return match?.[1] === undefined ? null : match[1].replace(/[-_]/gu, "").toLowerCase();
}

/** Guard 8's name clause: one rule, one place, so a definition's short name appears once per language package. Lean
 * executable modules (`Laws` and `Proofs` excluded), the TypeScript kernel and `bpmn-source` are scanned apart; the
 * one exemption is a name both halves of one family define, and only those two. */
export function duplicateNameFindings(root = projectRoot): string[] {
  const typeScriptDefinition = /^(?:export )?(?:(?:async )?function\*? ?([A-Za-z0-9_$]+)|const ([A-Za-z0-9_$]+)(?:: [^=]+)? = (?:async )?(?:\([^)]*\)|[A-Za-z0-9_$]+)(?:: [^=]+)? =>)/u;
  const packages: readonly (readonly [string, string, RegExp])[] = [
    ["Kernel", ".lean", /^(?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:noncomputable )?(?:partial )?(?:def|abbrev) ([^\s(:]+)/u],
    // A top-level `function` or a top-level `const` bound to an arrow function: both are helper definitions.
    [path.join("packages", "kernel", "src"), ".ts", typeScriptDefinition],
    [path.join("packages", "bpmn-source", "src"), ".ts", typeScriptDefinition],
  ];
  return packages.flatMap(([directory, extension, definition]) => {
    const owners = new Map<string, Set<string>>();
    for (const file of files(path.join(root, directory), extension)) {
      const relative = path.relative(root, file).split(path.sep).join("/");
      if (/^Kernel\/(?:Laws|Proofs)\//u.test(relative)) continue;
      for (const line of readFileSync(file, "utf8").split("\n")) {
        const match = definition.exec(line);
        const name = (match?.[1] ?? match?.[2])?.split(".").at(-1);
        if (name !== undefined && name !== "") owners.set(name, (owners.get(name) ?? new Set()).add(relative));
      }
    }
    return [...owners].flatMap(([name, modules]) => {
      if (modules.size < 2) return [];
      const families = [...modules].map(admissionOrFeatureFamily);
      if (modules.size === 2 && families[0] !== null && families[0] === families[1]) return [];
      return [`${name} is defined in ${[...modules].sort().join(", ")}`];
    });
  }).sort();
}

/**
 * The profile catalog is `profiles/<id>/profile.json`, the reviewed artifacts `contracts/schemas/semantic-profile.schema.json`
 * shapes; each document's `id` is an identifier. The catalog sits outside the two scanned trees, so nothing in them is exempt.
 */
function profileCatalog(root: string): Readonly<{ identifiers: ReadonlySet<string>; problems: readonly string[] }> {
  const identifiers = new Set<string>();
  const problems: string[] = [];
  const directory = path.join(root, "profiles");
  const names = existsSync(directory) ? readdirSync(directory, { withFileTypes: true }).filter((entry) => entry.isDirectory()).map((entry) => entry.name) : [];
  // Code-unit order, never the host locale's (scripts/canonical-ordering.test.ts).
  for (const name of names.sort()) {
    const relative = `profiles/${name}/profile.json`;
    let id: unknown;
    try {
      id = (JSON.parse(readFileSync(path.join(root, relative), "utf8")) as { id?: unknown }).id;
    } catch {
      problems.push(`${relative}: not a readable JSON profile document`);
      continue;
    }
    if (typeof id === "string" && id !== "") identifiers.add(id);
    else problems.push(`${relative}: no string \`id\``);
  }
  return { identifiers, problems };
}

/**
 * The code guard 7 reads beyond the kernel: every other package's `src`, the differential package's tests, any `testkit`
 * directory of a package, the CIB runner's production Java, whose strings and comments the TypeScript tokenizer reads
 * alike, and every `src` tree of the platform.
 */
function profileLiteralSources(root: string): string[] {
  const within = (directory: string, extension: string): string[] => (existsSync(directory) ? files(directory, extension) : []);
  const packages = path.join(root, "packages");
  const names = existsSync(packages) ? readdirSync(packages).filter((name) => name !== "kernel").sort() : [];
  const typeScript = (directory: string): string[] =>
    [...within(directory, ".ts"), ...within(directory, ".tsx")].filter((file) => !file.endsWith(".d.ts"));
  const runners = path.join(root, "runners");
  return [
    ...names.flatMap((name) => [...typeScript(path.join(packages, name, "src")), ...typeScript(path.join(packages, name, "testkit"))]),
    ...typeScript(path.join(packages, "differential", "test")),
    ...(existsSync(runners) ? readdirSync(runners).sort().flatMap((name) => within(path.join(runners, name, "src", "main", "java"), ".java")) : []),
    ...typeScript(path.join(root, "platform")).filter((file) => path.relative(root, file).split(path.sep).includes("src")),
  ];
}

/**
 * Guard 7: no profile identifier literal outside the catalog; profiles are data the catalog owns. A string literal in code
 * (the tokenizers drop comments, so prose naming a profile is not one) that equals an identifier the catalog declares
 * fails, in the kernel and in the code `profileLiteralSources` lists. A catalog that yields no identifier fails too
 * (guard 23), so the guard cannot pass by matching nothing.
 *
 * Outside the two kernels a literal may stand under a `guard-exception(7): PLAN <row>: <reason>` comment on its line or
 * the line above, `<row>` a stage of PLAN's stage table that has not landed: the stage that removes it. A mark citing no
 * row, a row PLAN does not carry or a landed one excuses nothing.
 */
export function profileLiteralFindings(root = projectRoot): string[] {
  const { identifiers, problems } = profileCatalog(root);
  const catalogFindings = identifiers.size === 0
    ? [emptyInputFinding(7, "profile identifier in profiles/*/profile.json"), ...problems]
    : problems;
  const plan = existsSync(path.join(root, "docs", "PLAN.md")) ? readFileSync(path.join(root, "docs", "PLAN.md"), "utf8") : "";
  const stages = planStages(plan);
  const landed = landedStages(plan);
  const within = (directory: string, extension: string): string[] => (existsSync(directory) ? files(directory, extension) : []);
  const scanned: ReadonlyArray<readonly [string, typeof tokenizeLean, boolean]> = [
    ...within(path.join(root, "Kernel"), ".lean").map((file) => [file, tokenizeLean, false] as const),
    ...within(path.join(root, "packages", "kernel", "src"), ".ts").map((file) => [file, tokenizeTypeScript, false] as const),
    ...profileLiteralSources(root).map((file) => [file, tokenizeTypeScript, true] as const),
  ];
  const literalFindings = scanned.flatMap(([file, tokenize, markable]) => {
    const { tokens, comments } = tokenize(readFileSync(file, "utf8"));
    return tokens.filter((token) => token.kind === TokenKind.String && identifiers.has(token.text)).flatMap((token) => {
      const at = `${path.relative(root, file).split(path.sep).join("/")}:${token.line}: profile identifier ${token.text}`;
      const mark = [token.line, token.line - 1].map((line) => /guard-exception\(7\):\s*(.*)$/u.exec(comments.get(line) ?? "")?.[1])
        .find((found) => found !== undefined);
      if (mark === undefined) return [at];
      if (!markable) return [`${at}, and the kernel takes no guard-exception(7) mark`];
      const [, row = "", reason = ""] = /^PLAN\s+(\S+):\s*(.*?)\s*(?:\*\/)?$/u.exec(mark.trim()) ?? [];
      if (row === "" || reason.length < 10) return [`${at}, and its guard-exception(7) mark is not "PLAN <row>: <reason>"`];
      if (!stages.has(row)) return [`${at}, and its guard-exception(7) mark cites PLAN row ${row}, which PLAN's stage table does not carry`];
      if (landed.has(row)) return [`${at}, and its guard-exception(7) mark cites PLAN row ${row}, which has landed`];
      return [];
    });
  });
  return [...catalogFindings, ...literalFindings];
}
