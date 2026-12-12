/**
 * The static rebuild-set model of guard 15 over both languages' import graphs
 * (docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation): a feature or admission edit rebuilds only the
 * cone the proposal's module table states, and only the hubs have more than five direct importers: `IL.Types`, `State`
 * and `Hooks`, and the laws modules of `State` and `Hooks`, the only modules that may open those hubs' hidden bodies
 * (guard 5), which must stay in the hub layer. It builds its own graph because `kernel-structure.ts` classifies only the executable layers and the model
 * must also see `Laws` and `Proofs`.
 *
 * Also guard 9's report of shape-file edits per branch: no record file exists, and a commit scoped `kernel-shape` is the
 * accepted form of a shape edit.
 */
import { emptyInputFinding, normalizeSegment, type KernelTree, type Source } from "./kernel-guard-scan.ts";
import { commitScope, type Commit } from "./kernel-guards-dispatch.ts";

export type ImportGraph = ReadonlyMap<string, readonly string[]>;

const kernelPrefix = "packages/kernel/src/";

/** Lean module name to the kernel modules it imports. */
export function leanImportGraph(sources: readonly Source[]): ImportGraph {
  return new Map(sources.map((source) => [
    source.file.replace(/\.lean$/u, "").split("/").join("."),
    [...source.text.matchAll(/^(?:public |meta )*import (?:all )?(Kernel[\w.]*)/gmu)].map((match) => match[1] ?? ""),
  ]));
}

function resolveTypeScript(from: string, specifier: string): string | null {
  if (!specifier.startsWith(".")) return null;
  const segments = from.split("/").slice(0, -1);
  for (const part of specifier.replace(/\.js$/u, "").split("/")) {
    if (part === "..") segments.pop();
    else if (part !== ".") segments.push(part);
  }
  return segments.join("/");
}

/** TypeScript module path (`feature/work`) to the kernel modules it imports or re-exports. */
export function typeScriptImportGraph(sources: readonly Source[]): ImportGraph {
  return new Map(sources.map((source) => {
    const module = source.file.slice(kernelPrefix.length).replace(/\.ts$/u, "");
    const { tokens } = source;
    const imports = new Set<string>();
    tokens.forEach((token, index) => {
      const next = tokens[index + 1];
      if (token.text === "from" && next?.kind === "string") {
        const resolved = resolveTypeScript(module, next.text);
        if (resolved !== null) imports.add(resolved);
      }
    });
    return [module, [...imports]];
  }));
}

function reverse(graph: ImportGraph): Map<string, Set<string>> {
  const importers = new Map<string, Set<string>>();
  for (const [module, imports] of graph) {
    for (const imported of imports) {
      if (!importers.has(imported)) importers.set(imported, new Set());
      importers.get(imported)?.add(module);
    }
  }
  return importers;
}

/** The modules `start` reaches along `edges`: its importers over the reversed graph, its imports over the graph. */
function reachable(edges: ReadonlyMap<string, Iterable<string>>, start: string): Set<string> {
  const seen = new Set([start]);
  const queue = [start];
  while (queue.length > 0) {
    const module = queue.pop() ?? "";
    for (const next of edges.get(module) ?? []) {
      if (!seen.has(next)) {
        seen.add(next);
        queue.push(next);
      }
    }
  }
  return seen;
}

export type Language = Readonly<{
  label: string;
  /** A module's `[layer, family]` when it is a feature or admission module, `null` otherwise. */
  family: (module: string) => readonly ["feature" | "admission", string] | null;
  /** May an edit of `family`'s module rebuild `module`? */
  inCone: (layer: "feature" | "admission", family: string, module: string, graph: ImportGraph) => boolean;
  /** The modules allowed above five direct importers. */
  hubs: ReadonlySet<string>;
  /**
   * The hubs that are a hub's laws module: hiding the hub's bodies (guard 5) routes every proof that reads them through
   * it. Each may import only modules `inHubLayer` accepts, so no edit above the hubs rebuilds it and its importers.
   */
  hubLaws: ReadonlySet<string>;
  inHubLayer: (module: string) => boolean;
  /** Generated aggregators: an import of one costs nothing, so it does not count as an importer. */
  aggregators: ReadonlySet<string>;
}>;

const leanLanguage: Language = {
  label: "Lean",
  family: (module) => {
    const match = /^Kernel\.(Feature|Admission)\.([^.]+)/u.exec(module);
    return match === null ? null : [match[1] === "Feature" ? "feature" : "admission", match[2] ?? ""];
  },
  inCone: (layer, family, module, graph) => {
    const own = layer === "feature" ? `Kernel.Feature.${family}` : `Kernel.Admission.${family}`;
    if (module === own || module.startsWith(`${own}.`) || module === "Kernel.Run" || module === "Kernel") return true;
    // `Laws.Admission.F` opens `Admission.F` and `Laws.AdmissionRegistry` the admission registry (module table).
    if (layer === "admission") {
      return module === "Kernel.AdmissionRegistry" || module === "Kernel.Laws.AdmissionRegistry" ||
        module === `Kernel.Laws.Admission.${family}` || module.startsWith(`Kernel.Laws.Admission.${family}.`);
    }
    // `Kernel.Laws.Registry` opens the registry, which imports every feature; the proofs that import it or `Laws.F`
    // compose the feature's lemmas (proposal, module table).
    if (module === "Kernel.Registry" || module === "Kernel.Laws.Registry" || module === `Kernel.Laws.${family}`) return true;
    const imports = graph.get(module) ?? [];
    // A namesake laws submodule (`Laws.F.Sub` opening `Feature.F.Sub`, guard 5) holds what `Laws.F`, which re-exports
    // it, would otherwise hold, so it rebuilds nothing that folding it into `Laws.F` would not.
    const sub = module.startsWith(`Kernel.Laws.${family}.`) ? module.slice(`Kernel.Laws.${family}.`.length) : null;
    if (layer === "feature" && sub !== null && imports.includes(`Kernel.Feature.${family}.${sub}`)) return true;
    return module.startsWith("Kernel.Proofs.") && (imports.includes(`Kernel.Laws.${family}`) || imports.includes("Kernel.Laws.Registry"));
  },
  hubs: new Set(["Kernel.IL.Types", "Kernel.State", "Kernel.Hooks", "Kernel.Laws.State", "Kernel.Laws.Hooks"]),
  hubLaws: new Set(["Kernel.Laws.State", "Kernel.Laws.Hooks"]),
  inHubLayer: (module) => /^Kernel\.(?:Laws\.)?(?:IL|State|Hooks|Data)(?:\.|$)/u.test(module),
  aggregators: new Set(["Kernel"]),
};

const typeScriptLanguage: Language = {
  label: "TypeScript",
  family: (module) => {
    const match = /^(feature|admission)\/([^/]+)/u.exec(module);
    return match === null ? null : [match[1] === "feature" ? "feature" : "admission", normalizeSegment(match[2] ?? "")];
  },
  inCone: (layer, family, module) => {
    const candidate = /^(feature|admission)\/([^/]+)/u.exec(module);
    if (candidate !== null && candidate[1] === layer && normalizeSegment(candidate[2] ?? "") === family) return true;
    if (module === "run" || module === "index") return true;
    return layer === "feature" ? module === "registry" : module === "admission-registry";
  },
  hubs: new Set(["il/types", "state", "hooks"]),
  hubLaws: new Set(),
  inHubLayer: () => true,
  aggregators: new Set(["index"]),
};

/** Guard 15: one language's feature and admission cones and its fan-in ceiling. */
export function rebuildModelFindings(graph: ImportGraph, language: Language): string[] {
  const features = [...graph.keys()].filter((module) => language.family(module) !== null);
  if (graph.size === 0 || features.length === 0) return [emptyInputFinding(15, `${language.label} feature or admission modules`)];
  const importers = reverse(graph);
  const findings: string[] = [];
  for (const module of features.sort()) {
    const family = language.family(module);
    if (family === null) continue;
    for (const rebuilt of [...reachable(importers, module)].sort()) {
      if (rebuilt !== module && !language.inCone(family[0], family[1], rebuilt, graph)) {
        findings.push(`G15 ${language.label}: editing ${module} rebuilds ${rebuilt}, outside its cone`);
      }
    }
  }
  for (const [module, direct] of [...importers].sort(([left], [right]) => (left < right ? -1 : 1))) {
    const count = [...direct].filter((importer) => !language.aggregators.has(importer)).length;
    if (count > 5 && !language.hubs.has(module)) findings.push(`G15 ${language.label}: ${module} has ${count} direct importers, above 5; only the hubs may`);
  }
  for (const laws of [...language.hubLaws].filter((module) => graph.has(module)).sort()) {
    for (const reached of [...reachable(graph, laws)].sort()) {
      if (!language.inHubLayer(reached)) findings.push(`G15 ${language.label}: ${laws}, a hub's laws module, reaches ${reached}, outside the hub layer`);
    }
  }
  return findings;
}

/**
 * The transitive importer cone of every module: how many other modules rebuild when it changes. Guard 15's direct
 * importer cap bounds one edge, and a module can stay under it while its cone, which drives rebuild time and edit
 * locality, keeps growing (hub register H13).
 */
export function importerCones(graph: ImportGraph): ReadonlyMap<string, number> {
  const importers = reverse(graph);
  return new Map([...graph.keys()].sort().map((module) => [module, reachable(importers, module).size - 1]));
}

/** The value at nearest rank `fraction` of the cone sizes; 0 for no modules. */
export function coneQuantile(cones: ReadonlyMap<string, number>, fraction: number): number {
  const sizes = [...cones.values()].sort((left, right) => left - right);
  return sizes[Math.max(0, Math.ceil(fraction * sizes.length) - 1)] ?? 0;
}

/**
 * The base layer is guard 9's shape files: every kernel module imports the IL records, `State`, `Hooks` and their
 * submodules, so each new module raises their cones by one and their cone measures the kernel's size, not a module's
 * own reach. The report ranks every other module by its cone as a fraction of all modules.
 */
const baseFile: Readonly<Record<string, (module: string) => string>> = {
  Lean: (module) => `${module.split(".").join("/")}.lean`,
  TypeScript: (module) => `${kernelPrefix}${module}.ts`,
};

/** Guard 15's report of one language's importer-cone distribution, its widest modules and its widest non-base modules. */
export function coneReport(label: string, graph: ImportGraph, top: number): string[] {
  const cones = importerCones(graph);
  const isBase = (module: string) => isShapeFile(baseFile[label]?.(module) ?? module);
  const sorted = (entries: Iterable<readonly [string, number]>) =>
    [...entries].sort(([leftName, left], [rightName, right]) => right - left || (leftName < rightName ? -1 : 1)).slice(0, top);
  return [
    `${label} importer cone of ${cones.size} modules: max ${coneQuantile(cones, 1)}, p90 ${coneQuantile(cones, 0.9)}, median ${coneQuantile(cones, 0.5)}`,
    ...sorted(cones).map(([module, size]) => `  ${size} ${module}`),
    `${label} widest non-base cones as a fraction of all ${cones.size} modules (base: the shape files of guard 9)`,
    ...sorted([...cones].filter(([module]) => !isBase(module))).map(([module, size]) => `  ${size} (${((100 * size) / cones.size).toFixed(1)}%) ${module}`),
  ];
}

export function coneReportLines(tree: KernelTree): string[] {
  return [
    ...coneReport("Lean", leanImportGraph(tree.lean), 15),
    ...coneReport("TypeScript", typeScriptImportGraph(tree.typeScript), 15),
  ];
}

export function rebuildFindings(tree: KernelTree): string[] {
  return [
    ...rebuildModelFindings(leanImportGraph(tree.lean), leanLanguage),
    ...rebuildModelFindings(typeScriptImportGraph(tree.typeScript), typeScriptLanguage),
  ];
}

export { leanLanguage, typeScriptLanguage };

const shapeFiles = new Set([
  "Kernel/IL/Types.lean", "Kernel/State.lean", "Kernel/Hooks.lean", "Kernel/Laws/State.lean", "Kernel/Laws/Hooks.lean",
  "packages/kernel/src/il/types.ts", "packages/kernel/src/state.ts", "packages/kernel/src/hooks.ts",
]);

/** The submodules each shape file re-exports are shape files too. */
const shapeDirectories = ["Kernel/IL/Types/", "Kernel/State/", "packages/kernel/src/il/types/", "packages/kernel/src/state/"];

function isShapeFile(file: string): boolean {
  return shapeFiles.has(file) || shapeDirectories.some((directory) => file.startsWith(directory));
}

/** The IL record files, by path prefix: an edit there changes the shape every kernel producer and consumer reads. */
export const ilRecordPaths: readonly string[] = [
  "Kernel/IL/Types.lean", "Kernel/IL/Types/", "packages/kernel/src/il/types.ts", "packages/kernel/src/il/types/",
];

/** Guard 9's failing half: a commit that edits an IL record file and is not scoped `kernel-shape`, with no exemption. */
export function ilRecordScopeFindings(commits: readonly Commit[]): string[] {
  return commits.flatMap((commit) => {
    if (commitScope(commit.subject) === "kernel-shape") return [];
    const edited = commit.files.filter((file) => ilRecordPaths.some((prefix) => file === prefix || (prefix.endsWith("/") && file.startsWith(prefix))));
    return edited.length === 0 ? [] : [`G9 ${commit.sha.slice(0, 8)} ${commit.subject}: edits IL records outside a kernel-shape commit (${edited.join(", ")})`];
  });
}

/** Guard 9's report: the commits on a branch that edit a shape file, marked accepted when scoped `kernel-shape`. */
export function shapeEditReport(commits: readonly Commit[]): string[] {
  const edits = commits.filter((commit) => commit.files.some(isShapeFile));
  const lines = edits.map((commit) => {
    const accepted = commitScope(commit.subject) === "kernel-shape" ? "accepted" : "NOT scoped kernel-shape";
    return `shape edit ${commit.sha.slice(0, 8)} [${accepted}]: ${commit.subject}`;
  });
  return [`shape edits on this branch: ${edits.length}`, ...lines];
}
