/**
 * The Temporal boundary of the kernel rewrite: one host package owns every Temporal SDK dependency, each of its
 * execution environments reaches only the SDK that environment may load, and Product 2 reaches Temporal only through
 * `@bpmn-lean/engine-api`.
 *
 * The environments are module closures, not packages: `@bpmn-lean/temporal-host` is one package with one entry per
 * environment, so a closure that crosses environments (a Workflow module importing a Node built-in, the production
 * client reaching the test server) is visible only by following the relative imports from each entry.
 *
 * Whoever writes an effect's handler sees one package, `@bpmn-lean/effect-handlers`, whose two entries only pass on two of the
 * host's. It stays private while the form of a handler's request is open, and a package that depends on it reaches nothing
 * else of the engine.
 *
 * One module of the host opens each kind of connection to the server. Three did on their own before, each by the address alone, so none
 * could reach a secured server. Without a connection the SDK's Worker and clients open their own, to this computer and in the clear.
 */
import { readdir, readFile } from "node:fs/promises";
import { isBuiltin } from "node:module";
import path from "node:path";

import { typeScriptModuleSpecifiersFromSource } from "./platform-product-boundary.ts";

const hostPackageName = "@bpmn-lean/temporal-host";
const hostRoot = "packages/temporal-host";

const handlerPackageName = "@bpmn-lean/effect-handlers";
const handlerPackageRoot = "packages/effect-handlers";
/** Each entry of the handler package, its module, and the one entry of the host it passes on, whose module is `behind`. */
const handlerPackageEntries = [
  { entry: ".", module: "index", passesOn: "./handlers", behind: "handler-contract" },
  { entry: "./temporal", module: "temporal", passesOn: "./handler-worker", behind: "handler-worker" },
] as const;

/** The workspace packages the host may depend on; the kernel is the only lower layer it executes. */
const hostWorkspaceDependencies: ReadonlySet<string> = new Set(["@bpmn-lean/kernel"]);

/** Every SDK package the host may declare; anything else would widen the deployed closure unreviewed. */
const hostSdkDependencies: ReadonlySet<string> = new Set([
  "@temporalio/activity",
  "@temporalio/client",
  "@temporalio/testing",
  "@temporalio/worker",
  "@temporalio/workflow",
]);

const Environment = {
  Workflow: "workflow",
  Client: "client",
  Host: "host",
  ProcessPort: "process-port",
  MemoryHost: "memory-host",
  Admission: "admission",
  Worker: "worker",
  Script: "script",
  HandlerContract: "handler-contract",
  HandlerWorker: "handler-worker",
} as const;

type Environment = typeof Environment[keyof typeof Environment];

type EnvironmentPolicy = Readonly<{
  entry: string;
  /** Workflow code runs in the SDK's deterministic sandbox, which has no Node built-ins. */
  nodeBuiltins: boolean;
  /** Whether it may reach another package of the engine, of which the host has one, the kernel. */
  workspacePackages: boolean;
  allowedSdk: ReadonlySet<string>;
}>;

const environmentPolicies: Readonly<Record<Environment, EnvironmentPolicy>> = {
  [Environment.Workflow]: {
    entry: "src/workflows.ts",
    nodeBuiltins: false,
    workspacePackages: true,
    allowedSdk: new Set(["@temporalio/workflow"]),
  },
  // The production client and the engine host it serves never reach the Worker, Activity or test-server SDKs.
  [Environment.Client]: {
    entry: "src/client.ts",
    nodeBuiltins: true,
    workspacePackages: true,
    allowedSdk: new Set(["@temporalio/client", "@temporalio/workflow"]),
  },
  [Environment.Host]: {
    entry: "src/host.ts",
    nodeBuiltins: true,
    workspacePackages: true,
    allowedSdk: new Set(["@temporalio/client", "@temporalio/workflow"]),
  },
  // Whose declarations the engine API compiles without the SDK's, which do not type-check there: a type import counts too.
  [Environment.ProcessPort]: {
    entry: "src/process-port.ts",
    nodeBuiltins: true,
    workspacePackages: true,
    allowedSdk: new Set(),
  },
  [Environment.MemoryHost]: {
    entry: "src/memory-host.ts",
    nodeBuiltins: true,
    workspacePackages: true,
    allowedSdk: new Set(),
  },
  // Runs in the server too. Its process needs a Node built-in, so the Workflow's own policy keeps every Workflow off it.
  [Environment.Admission]: {
    entry: "src/admission-service.ts",
    nodeBuiltins: true,
    workspacePackages: true,
    allowedSdk: new Set(),
  },
  [Environment.Worker]: {
    entry: "src/worker.ts",
    nodeBuiltins: true,
    workspacePackages: true,
    allowedSdk: new Set(["@temporalio/activity", "@temporalio/client", "@temporalio/worker", "@temporalio/workflow"]),
  },
  // A model's Script may end this process or fill it, so it holds no connection to Temporal and begins without the SDK's weight.
  [Environment.Script]: {
    entry: "src/script-process.ts",
    nodeBuiltins: true,
    workspacePackages: true,
    allowedSdk: new Set(),
  },
  // What a handler's author reads and tests against, on whatever runs JavaScript.
  [Environment.HandlerContract]: {
    entry: "src/handler-contract.ts",
    nodeBuiltins: false,
    workspacePackages: false,
    allowedSdk: new Set(),
  },
  // A process of handlers runs no Workflow and calls no ingress, so it reaches neither SDK for that.
  [Environment.HandlerWorker]: {
    entry: "src/handler-worker.ts",
    nodeBuiltins: true,
    workspacePackages: true,
    allowedSdk: new Set(["@temporalio/activity", "@temporalio/worker"]),
  },
};

/** The one module that may use each of the SDK's connection classes as a value. */
const connections = [
  { name: "Connection", sdk: "@temporalio/client", owner: `${hostRoot}/src/host-runtime.ts` },
  { name: "NativeConnection", sdk: "@temporalio/worker", owner: `${hostRoot}/src/worker-connection.ts` },
] as const;

export async function assessTemporalPackageBoundary(
  repositoryRoot: string,
): Promise<ReadonlyArray<string>> {
  const findings: string[] = [];
  await assessHostManifest(repositoryRoot, findings);
  for (const environment of Object.values(Environment)) {
    await assessEnvironment(repositoryRoot, environment, findings);
  }
  await assessHandlerPackage(repositoryRoot, findings);
  await assessHandlerCode(repositoryRoot, findings);
  await assessProduct2TemporalReach(repositoryRoot, findings);
  await assessHostQueryReaders(repositoryRoot, findings);
  await assessConnections(repositoryRoot, findings);
  return findings.sort(compareCodeUnits);
}

/**
 * Only the host package names its Queries: their answers travel as canonical-JSON pages (`textPage`), which its client
 * joins, so a caller that queries a paged host Query by its name reads one page envelope instead of the answer
 * (UI release acceptance run 43385867889, after the paging of 6571514d3).
 */
async function assessHostQueryReaders(repositoryRoot: string, findings: string[]): Promise<void> {
  const hostSource = path.join(repositoryRoot, "packages/temporal-host/src") + path.sep;
  const pagedNames = new Set<string>();
  for (const sourcePath of await filesNamed(hostSource, (name) => name.endsWith(".ts"))) {
    for (const [, name] of (await readFile(sourcePath, "utf8")).matchAll(/defineQuery<TextPage\b[^(]*\(\s*"([^"]+)"/gu)) {
      pagedNames.add(name!);
    }
  }
  for (const directory of ["showcase", "platform", "packages", "scripts"]) {
    for (const sourcePath of await filesNamed(path.join(repositoryRoot, directory), (name) => /\.(?:cts|mts|tsx?)$/u.test(name))) {
      if (sourcePath.startsWith(hostSource)) continue;
      const source = await readFile(sourcePath, "utf8");
      if (!typeScriptModuleSpecifiersFromSource(source).some(isTemporalSpecifier) || !/\.query\s*[<(]/u.test(source)) continue;
      const named = [...source.matchAll(/["'`]([A-Za-z]+)["'`]/gu)].map(([, literal]) => literal!).filter((literal) => pagedNames.has(literal));
      if (named.length > 0) {
        findings.push(`${relative(repositoryRoot, sourcePath)}: queries the paged host Query ${[...new Set(named)].sort(compareCodeUnits).join(", ")} by name; read through ${hostPackageName}/client`);
      }
    }
  }
}

/** Reads the host's production source alone. Product 2 has a rule of its own (`assessProduct2TemporalReach`); tests, showcases, scripts and handler code have none. */
async function assessConnections(repositoryRoot: string, findings: string[]): Promise<void> {
  for (const sourcePath of await filesNamed(path.join(repositoryRoot, hostRoot, "src"), isSource)) {
    const label = relative(repositoryRoot, sourcePath);
    const source = (await readFile(sourcePath, "utf8")).replace(/\/\*[\s\S]*?\*\/|\/\/.*$/gmu, "");
    const taken = [...source.matchAll(/\b(?:import|export)\s+((?:type\s+)?(?:[\w$]+\s*,?\s*)?(?:\*(?:\s*as\s+[\w$]+)?|\{[^{}]*\})?)\s*from\s*["']([^"']+)["']/gu)]
      .map(([, names, from]) => ({ names: names!, from: sdkPackage(from!) })).filter(({ names }) => !/^type\s/u.test(names));
    const later = [...source.matchAll(/\b(?:import|require)\s*\(\s*["']([^"']+)["']/gu)].map(([, from]) => ({ names: "", from: sdkPackage(from!) }));
    for (const { name, sdk, owner } of connections) {
      const imports = [...taken, ...later].filter(({ from }) => from === sdk);
      if (imports.some(({ names }) => !names.startsWith("{"))) findings.push(`${label}: must import ${sdk} by the names it uses`);
      else if (label !== owner && imports.some(({ names }) => new RegExp(`[{,]\\s*${name}\\b`, "u").test(names))) findings.push(`${label}: only ${owner} opens a ${name}`);
    }
    if (/\bWorker\s*\.\s*create\b/u.test(source)) findings.push(`${label}: must open a Worker by openWorker of ${hostRoot}/src/sdk-worker.ts, which asks for a connection`);
    const clients = taken.filter(({ from }) => from === "@temporalio/client").flatMap(({ names }) => names.match(/\b\w*Client\b/gu) ?? []);
    if (clients.some((name) => new RegExp(`\\bnew\\s+${name}\\s*\\(\\s*(?!\\s|\\{[^{}]*\\bconnection\\b)`, "u").test(source))) findings.push(`${label}: must give a client its connection first`);
  }
}

async function assessHostManifest(repositoryRoot: string, findings: string[]): Promise<void> {
  const manifestPath = path.join(repositoryRoot, hostRoot, "package.json");
  const manifest = await readManifest(repositoryRoot, manifestPath, findings);
  if (manifest === undefined) return;
  const label = relative(repositoryRoot, manifestPath);
  if (manifest.name !== hostPackageName) findings.push(`${label}: expected package name ${hostPackageName}`);
  if (manifest.private !== true) {
    findings.push(`${label}: package must remain private before release packaging exists`);
  }
  const dependencies = isRecord(manifest.dependencies) ? manifest.dependencies : {};
  for (const [name, range] of Object.entries(dependencies)) {
    if (name.startsWith("@temporalio/")) {
      if (!hostSdkDependencies.has(name)) findings.push(`${label}: forbidden Temporal SDK dependency ${name}`);
      continue;
    }
    if (name.startsWith("@bpmn-lean/")) {
      if (!hostWorkspaceDependencies.has(name)) findings.push(`${label}: forbidden workspace dependency ${name}`);
      else if (range !== "workspace:*") findings.push(`${label}: ${name} must be an exact workspace dependency`);
    }
  }
  for (const name of hostWorkspaceDependencies) {
    if (!(name in dependencies)) findings.push(`${label}: missing workspace dependency ${name}`);
  }
  for (const { passesOn, behind } of handlerPackageEntries) assessTarget(label, manifest, passesOn, behind, findings);
  const inTurn = `${handlerPackageName}, which depends on it`;
  if (declaredDependencies(manifest).some(([name]) => name === handlerPackageName)) findings.push(`${label}: must not depend on ${inTurn}`);
  for (const sourcePath of await filesNamed(path.join(repositoryRoot, hostRoot, "src"), isSource)) {
    if (typeScriptModuleSpecifiersFromSource(await readFile(sourcePath, "utf8")).some((specifier) =>
      specifier === handlerPackageName || specifier.startsWith(`${handlerPackageName}/`))) {
      findings.push(`${relative(repositoryRoot, sourcePath)}: must not import ${inTurn}`);
    }
  }
}

async function assessEnvironment(
  repositoryRoot: string,
  environment: Environment,
  findings: string[],
): Promise<void> {
  const policy = environmentPolicies[environment];
  const entry = path.join(repositoryRoot, hostRoot, policy.entry);
  const pending = [entry];
  const seen = new Set<string>();
  while (pending.length > 0) {
    const modulePath = pending.pop();
    if (modulePath === undefined || seen.has(modulePath)) continue;
    seen.add(modulePath);
    let source: string;
    try {
      source = await readFile(modulePath, "utf8");
    } catch (error: unknown) {
      if (isNodeError(error) && error.code === "ENOENT") {
        findings.push(`${relative(repositoryRoot, modulePath)}: ${environment} entry or module is missing`);
        continue;
      }
      throw error;
    }
    const label = relative(repositoryRoot, modulePath);
    for (const specifier of typeScriptModuleSpecifiersFromSource(source)) {
      if (specifier.startsWith("./") || specifier.startsWith("../")) {
        pending.push(path.resolve(path.dirname(modulePath), specifier.replace(/\.js$/u, ".ts")));
        continue;
      }
      if (!policy.nodeBuiltins && isBuiltin(specifier)) {
        findings.push(`${label}: ${environment}-reachable Node built-in ${specifier}`);
      }
      if (specifier.startsWith("@temporalio/") && !policy.allowedSdk.has(sdkPackage(specifier))) {
        findings.push(`${label}: ${environment}-reachable Temporal SDK ${specifier}`);
      }
      if (specifier.startsWith("@bpmn-lean/") && !policy.workspacePackages) {
        findings.push(`${label}: ${environment}-reachable workspace package ${specifier}`);
      }
    }
  }
}

/** The handler package is two doors into the host and nothing more, so that what stands behind them can move without its users. */
async function assessHandlerPackage(repositoryRoot: string, findings: string[]): Promise<void> {
  const manifestPath = path.join(repositoryRoot, handlerPackageRoot, "package.json");
  const manifest = await readManifest(repositoryRoot, manifestPath, findings);
  if (manifest !== undefined) {
    const label = relative(repositoryRoot, manifestPath);
    if (manifest.name !== handlerPackageName) findings.push(`${label}: expected package name ${handlerPackageName}`);
    if (manifest.private !== true) findings.push(`${label}: package must remain private while the form of a handler's request is open`);
    const exported = isRecord(manifest.exports) ? Object.keys(manifest.exports).sort(compareCodeUnits) : [];
    if (JSON.stringify(exported) !== JSON.stringify(handlerPackageEntries.map(({ entry }) => entry))) {
      findings.push(`${label}: must export . and ./temporal and nothing else`);
    }
    for (const { entry, module } of handlerPackageEntries) assessTarget(label, manifest, entry, module, findings);
    if (JSON.stringify(declaredDependencies(manifest)) !== JSON.stringify([[hostPackageName, "workspace:*"]])) {
      findings.push(`${label}: must depend on ${hostPackageName} as workspace:* and on nothing else`);
    }
  }
  const sourceRoot = path.join(repositoryRoot, handlerPackageRoot, "src");
  const entries = new Map(handlerPackageEntries.map(({ module, passesOn }) =>
    [path.join(sourceRoot, `${module}.ts`), path.posix.join(hostPackageName, passesOn)]));
  const sources = await filesNamed(sourceRoot, isSource);
  for (const entry of entries.keys()) if (!sources.includes(entry)) findings.push(`${relative(repositoryRoot, entry)}: handler package entry is missing`);
  for (const sourcePath of sources) {
    const label = relative(repositoryRoot, sourcePath);
    const passesOn = entries.get(sourcePath);
    if (passesOn === undefined) {
      findings.push(`${label}: the package has code of its own beside its two entries`);
      continue;
    }
    const source = await readFile(sourcePath, "utf8");
    for (const specifier of typeScriptModuleSpecifiersFromSource(source)) {
      if (specifier !== passesOn) findings.push(`${label}: may re-export from ${passesOn} alone, not ${specifier}`);
    }
    const own = source.replace(/\/\*[\s\S]*?\*\/|\/\/.*$/gmu, "").replace(/\bexport\s+(?:type\s+)?(?:\*|\{[^{}]*\})\s*from\s*"[^"\n]*"\s*;?/gu, "");
    if (own.trim() !== "") findings.push(`${label}: holds code of its own beside what it passes on`);
  }
}

/** A package that depends on the handler package holds handler code, which an outsider must be able to copy as it stands. */
async function assessHandlerCode(repositoryRoot: string, findings: string[]): Promise<void> {
  for (const directory of ["examples", "packages", "platform", "showcase"]) {
    for (const manifestPath of await filesNamed(path.join(repositoryRoot, directory), (name) => name === "package.json")) {
      // The host is no handler code: it has a finding of its own (`assessHostManifest`).
      if (manifestPath === path.join(repositoryRoot, hostRoot, "package.json")) continue;
      const manifest = await readManifest(repositoryRoot, manifestPath, findings);
      const engine = manifest === undefined ? [] : declaredDependencies(manifest).map(([name]) => name).filter((name) => name.startsWith("@bpmn-lean/"));
      if (!engine.includes(handlerPackageName)) continue;
      for (const name of engine) {
        if (name !== handlerPackageName) findings.push(`${relative(repositoryRoot, manifestPath)}: handler code may depend on ${handlerPackageName} alone, not ${name}`);
      }
      const packageRoot = path.dirname(manifestPath);
      for (const sourcePath of await filesNamed(packageRoot, isSource)) {
        const label = relative(repositoryRoot, sourcePath);
        for (const specifier of typeScriptModuleSpecifiersFromSource(await readFile(sourcePath, "utf8"))) {
          if (specifier.startsWith("@bpmn-lean/") && specifier !== handlerPackageName && specifier !== `${handlerPackageName}/temporal`) {
            findings.push(`${label}: handler code may import ${handlerPackageName} alone, not ${specifier}`);
          }
          if (specifier.startsWith(".") && !path.resolve(path.dirname(sourcePath), specifier).startsWith(packageRoot + path.sep)) {
            findings.push(`${label}: handler code reaches outside its package: ${specifier}`);
          }
        }
      }
    }
  }
}

/** Holds `entry` of a package to the built `module`: another module behind the same name would bring in all that one reaches. */
function assessTarget(label: string, manifest: Record<string, unknown>, entry: string, module: string, findings: string[]): void {
  const target = isRecord(manifest.exports) ? manifest.exports[entry] : undefined;
  for (const file of isRecord(target) ? Object.values(target) : [target]) {
    if (file !== undefined && file !== `./dist/${module}.js` && file !== `./dist/${module}.d.ts`) {
      findings.push(`${label}: ${entry} must point to dist/${module}, not ${String(file)}`);
    }
  }
}

/** Every dependency `manifest` declares, of whatever sort, with its range. */
function declaredDependencies(manifest: Record<string, unknown>): ReadonlyArray<readonly [name: string, range: unknown]> {
  return ["dependencies", "devDependencies", "optionalDependencies", "peerDependencies"].flatMap((field) =>
    Object.entries(isRecord(manifest[field]) ? manifest[field] : {}));
}

/** Product 2 consumes the engine's published contract only, so no platform package names Temporal at all. */
async function assessProduct2TemporalReach(repositoryRoot: string, findings: string[]): Promise<void> {
  const platformRoot = path.join(repositoryRoot, "platform");
  for (const manifestPath of await filesNamed(platformRoot, (name) => name === "package.json")) {
    const manifest = await readManifest(repositoryRoot, manifestPath, findings);
    if (manifest === undefined) continue;
    const label = relative(repositoryRoot, manifestPath);
    for (const field of ["dependencies", "devDependencies"]) {
      const dependencies = isRecord(manifest[field]) ? manifest[field] : {};
      for (const name of Object.keys(dependencies)) {
        if (isTemporalSpecifier(name)) findings.push(`${label}: forbidden Product 2 Temporal dependency ${name}`);
      }
    }
  }
  for (const sourcePath of await filesNamed(platformRoot, (name) => /\.(?:cts|mts|tsx?)$/u.test(name))) {
    const source = await readFile(sourcePath, "utf8");
    for (const specifier of typeScriptModuleSpecifiersFromSource(source)) {
      if (isTemporalSpecifier(specifier)) {
        findings.push(`${relative(repositoryRoot, sourcePath)}: forbidden Product 2 Temporal import ${specifier}`);
      }
    }
  }
}

function isSource(name: string): boolean {
  return /\.(?:[cm]?[jt]s|[jt]sx)$/u.test(name);
}

function isTemporalSpecifier(specifier: string): boolean {
  return specifier.startsWith("@temporalio/") || specifier === hostPackageName ||
    specifier.startsWith(`${hostPackageName}/`);
}

/** `@temporalio/workflow/lib/x` belongs to `@temporalio/workflow`. */
function sdkPackage(specifier: string): string {
  return specifier.split("/").slice(0, 2).join("/");
}

async function filesNamed(directory: string, accepts: (name: string) => boolean): Promise<ReadonlyArray<string>> {
  let entries;
  try {
    entries = await readdir(directory, { withFileTypes: true });
  } catch (error: unknown) {
    if (isNodeError(error) && error.code === "ENOENT") return [];
    throw error;
  }
  const nested = await Promise.all(entries.map(async (entry) => {
    if (entry.name === "dist" || entry.name === "node_modules") return [];
    const entryPath = path.join(directory, entry.name);
    if (entry.isDirectory()) return filesNamed(entryPath, accepts);
    return entry.isFile() && accepts(entry.name) ? [entryPath] : [];
  }));
  return nested.flat().sort(compareCodeUnits);
}

async function readManifest(
  repositoryRoot: string,
  manifestPath: string,
  findings: string[],
): Promise<Record<string, unknown> | undefined> {
  const label = relative(repositoryRoot, manifestPath);
  let source: string;
  try {
    source = await readFile(manifestPath, "utf8");
  } catch (error: unknown) {
    if (isNodeError(error) && error.code === "ENOENT") {
      findings.push(`${label}: required package manifest is missing`);
      return undefined;
    }
    throw error;
  }
  let value: unknown;
  try {
    value = JSON.parse(source);
  } catch {
    findings.push(`${label}: package manifest is not valid JSON`);
    return undefined;
  }
  if (!isRecord(value)) {
    findings.push(`${label}: package manifest must be an object`);
    return undefined;
  }
  return value;
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function isNodeError(value: unknown): value is NodeJS.ErrnoException {
  return value instanceof Error;
}

function relative(repositoryRoot: string, filePath: string): string {
  return path.relative(repositoryRoot, filePath);
}

function compareCodeUnits(left: string, right: string): number {
  return left < right ? -1 : left > right ? 1 : 0;
}
