/**
 * The differential's case list: every scenario and population scenario under the discovery roots, found by file name
 * (guard 14 of the kernel rewrite proposal), so a new scenario joins every target without an edit here and no count is
 * written down. A scenario or population carries its retained CIB Seven evidence when a sibling file of the same stem
 * exists (`<stem>cibseven-evidence.json` next to `<stem>scenario.json`), the pairing `CibSevenRetainedEvidenceTest`
 * reproduces in the runtime lane. Evidence binds the exact scenario and profile bytes by SHA-256; evidence bound to
 * other bytes, or without its scenario, is a harness error rather than a comparison to skip.
 */
import { createHash } from "node:crypto";
import { readFile, readdir } from "node:fs/promises";
import path from "node:path";

import type { KernelJson, KernelRead } from "@bpmn-lean/bpmn-source";
import type { PopulationResultDocument } from "@bpmn-lean/differential";
// guard-exception(16): harness: the run's result document for a source the reader refused, built from the reader's code; no admission or step runs, and the kernel's own refused-deployment result is paired with Lean's
import { unsupportedDeploymentResult } from "@bpmn-lean/kernel";

import { differentialDiscoveryRoots } from "../../../scripts/pipeline-budget.ts";
import { parseWireJsonBytes } from "../../../scripts/strict-json.ts";
import { readCaseKernelProgram, readCaseSource } from "./kernel-program.ts";
import { projectRoot } from "./pipeline-target-support.ts";

const scenarioSuffix = "scenario.json";
const evidenceSuffix = "cibseven-evidence.json";

/** Test sources run type-stripped, which has no `enum`; this frozen table is the erasable equivalent. */
export const DiscoveredKind = Object.freeze({
  Scenario: "scenario",
  PopulationScenario: "populationScenario",
} as const);
export type DiscoveredKind = typeof DiscoveredKind[keyof typeof DiscoveredKind];

export type SourceDefinition = Readonly<{
  id: string;
  relativePath: string;
  sha256: string;
  sourceOverlay: Readonly<{ id: string; sha256: string }> | null;
  /** The DMN resources deployed with the source, each bound by its exact bytes (`scenario.schema.json`). */
  decisions?: ReadonlyArray<Readonly<{ relativePath: string; sha256: string }>>;
}>;

/** The members of a scenario document the differential reads; the kernels read the whole document. */
export type ScenarioDocument = Readonly<{
  kind: typeof DiscoveredKind.Scenario;
  id: string;
  profile: string;
  bpmn: SourceDefinition;
  stimuli: ReadonlyArray<unknown>;
}>;

export type PopulationScenarioDocument = Readonly<{
  kind: typeof DiscoveredKind.PopulationScenario;
  id: string;
  profile: string;
  definitions: ReadonlyArray<Readonly<{ definitionRef: string; bpmn: SourceDefinition }>>;
  steps: ReadonlyArray<unknown>;
}>;

/** The canonical result shape (`contracts/schemas/canonical-result.schema.json`) as the comparator reads it. */
export type CanonicalResult = Readonly<{ outcome: unknown; trace: ReadonlyArray<Readonly<{ kind: string }>> }>;

export type RetainedEvidence = Readonly<{
  relativePath: string;
  engineVersion: string;
  result: CanonicalResult;
  /** How many delegate executions CIB recorded after each command, inside that command's transaction. */
  delegateRuns: ReadonlyMap<string, number>;
}>;

/** Retained CIB evidence of a population (`cibseven-population-evidence.schema.json`). */
export type RetainedPopulationEvidence = Readonly<{
  relativePath: string;
  engineVersion: string;
  result: PopulationResultDocument;
}>;

export type DiscoveredScenario =
  | Readonly<{
    kind: typeof DiscoveredKind.Scenario;
    relativePath: string;
    document: ScenarioDocument;
    evidence: RetainedEvidence | null;
  }>
  | Readonly<{
    kind: typeof DiscoveredKind.PopulationScenario;
    relativePath: string;
    document: PopulationScenarioDocument;
    evidence: RetainedPopulationEvidence | null;
  }>;

type BoundIdentity = Readonly<{
  scenario: Readonly<{ id: string; sha256: string }>;
  profile: Readonly<{ id: string; sha256: string }>;
  producer: Readonly<{ engineVersion: string }>;
}>;

type EvidenceDocument =
  | BoundIdentity & Readonly<{
    kind: "cibSevenScenarioEvidence";
    producerObservations: Readonly<{ mappingExecutions?: ReadonlyArray<Readonly<{ afterCommandId: string }>> }>;
    result: CanonicalResult;
  }>
  | BoundIdentity & Readonly<{ kind: "cibSevenPopulationEvidence"; result: PopulationResultDocument }>;

function assertNever(value: never): never {
  throw new TypeError(`unhandled discovered kind ${JSON.stringify(value)}`);
}

const sha256 = (bytes: Uint8Array): string => createHash("sha256").update(bytes).digest("hex");

async function filesUnder(relativeDirectory: string): Promise<ReadonlyArray<string>> {
  const entries = await readdir(path.join(projectRoot, relativeDirectory), { withFileTypes: true });
  const nested = await Promise.all(entries.map(async (entry) => {
    const relativePath = path.posix.join(relativeDirectory, entry.name);
    return entry.isDirectory() ? filesUnder(relativePath) : [relativePath];
  }));
  return nested.flat();
}

/**
 * The evidence beside a scenario or population, bound to its exact bytes and its profile's; the caller requires the
 * evidence kind its scenario's kind pairs with.
 */
async function boundDocument(
  scenarioPath: string,
  scenarioBytes: Uint8Array,
  scenario: Readonly<{ id: string; profile: string }>,
  present: ReadonlySet<string>,
): Promise<Readonly<{ relativePath: string; evidence: EvidenceDocument }> | null> {
  const relativePath = scenarioPath.slice(0, -scenarioSuffix.length) + evidenceSuffix;
  if (!present.has(relativePath)) return null;
  const evidence = parseWireJsonBytes<EvidenceDocument>(await readFile(path.join(projectRoot, relativePath)), relativePath);
  const profileBytes = await readFile(path.join(projectRoot, "profiles", scenario.profile, "profile.json"));
  if (
    evidence.scenario.id !== scenario.id || evidence.scenario.sha256 !== sha256(scenarioBytes) ||
    evidence.profile.id !== scenario.profile || evidence.profile.sha256 !== sha256(profileBytes)
  ) {
    throw new Error(`${relativePath} is not bound to the exact bytes of ${scenarioPath} and its profile`);
  }
  return { relativePath, evidence };
}

const misbound = (relativePath: string, kind: string): Error =>
  new Error(`${relativePath} is no ${kind} evidence`);

/** How many of the recorded executions `runs` followed each command. */
export function delegateRunsOf(runs: ReadonlyArray<Readonly<{ afterCommandId: string }>> = []): ReadonlyMap<string, number> {
  const counts = new Map<string, number>();
  for (const { afterCommandId } of runs) counts.set(afterCommandId, (counts.get(afterCommandId) ?? 0) + 1);
  return counts;
}

async function boundEvidence(
  scenarioPath: string,
  scenarioBytes: Uint8Array,
  scenario: ScenarioDocument,
  present: ReadonlySet<string>,
): Promise<RetainedEvidence | null> {
  const bound = await boundDocument(scenarioPath, scenarioBytes, scenario, present);
  if (bound === null) return null;
  const { relativePath, evidence } = bound;
  if (evidence.kind !== "cibSevenScenarioEvidence") throw misbound(relativePath, "scenario");
  const delegateRuns = delegateRunsOf(evidence.producerObservations.mappingExecutions);
  return { relativePath, engineVersion: evidence.producer.engineVersion, result: evidence.result, delegateRuns };
}

async function boundPopulationEvidence(
  scenarioPath: string,
  scenarioBytes: Uint8Array,
  scenario: PopulationScenarioDocument,
  present: ReadonlySet<string>,
): Promise<RetainedPopulationEvidence | null> {
  const bound = await boundDocument(scenarioPath, scenarioBytes, scenario, present);
  if (bound === null) return null;
  const { relativePath, evidence } = bound;
  if (evidence.kind !== "cibSevenPopulationEvidence") throw misbound(relativePath, "population");
  return { relativePath, engineVersion: evidence.producer.engineVersion, result: evidence.result };
}

/** Every scenario under `roots`, sorted by path. */
export async function discoverScenarios(
  roots: ReadonlyArray<string> = differentialDiscoveryRoots,
): Promise<ReadonlyArray<DiscoveredScenario>> {
  const files = (await Promise.all(roots.map(filesUnder))).flat().sort();
  const present = new Set(files);
  for (const evidencePath of files.filter((file) => file.endsWith(evidenceSuffix))) {
    if (!present.has(evidencePath.slice(0, -evidenceSuffix.length) + scenarioSuffix)) {
      throw new Error(`${evidencePath} has no scenario beside it`);
    }
  }
  return Promise.all(files.filter((file) => file.endsWith(scenarioSuffix)).map(async (relativePath) => {
    const bytes = await readFile(path.join(projectRoot, relativePath));
    const document = parseWireJsonBytes<ScenarioDocument | PopulationScenarioDocument>(bytes, relativePath);
    if (!Object.values<unknown>(DiscoveredKind).includes(document.kind)) {
      throw new TypeError(`${relativePath} is named as a scenario but has kind ${String(document.kind)}`);
    }
    switch (document.kind) {
      case DiscoveredKind.Scenario:
        return {
          kind: DiscoveredKind.Scenario,
          relativePath,
          document,
          evidence: await boundEvidence(relativePath, bytes, document, present),
        } as const;
      case DiscoveredKind.PopulationScenario:
        return {
          kind: DiscoveredKind.PopulationScenario,
          relativePath,
          document,
          evidence: await boundPopulationEvidence(relativePath, bytes, document, present),
        } as const;
    }
    return assertNever(document);
  }));
}

/** The overlay a scenario binds by content digest, retained beside the scenario or beside its BPMN source. */
async function boundOverlay(relativePath: string, source: SourceDefinition) {
  const identity = source.sourceOverlay;
  if (identity === null) return null;
  for (const directory of [path.dirname(relativePath), path.dirname(source.relativePath)]) {
    for (const name of await readdir(path.join(projectRoot, directory))) {
      if (!name.endsWith(".json")) continue;
      const bytes = await readFile(path.join(projectRoot, directory, name));
      if (sha256(bytes) === identity.sha256) return { ...identity, bytes };
    }
  }
  throw new Error(`${relativePath} binds an overlay that no neighbouring file has`);
}

/** The DMN resources a source binds, read from their paths; the reader checks each one's digest. */
async function boundDecisions(source: SourceDefinition) {
  return Promise.all((source.decisions ?? []).map(async (decision) =>
    ({ name: decision.relativePath, bytes: await readFile(path.join(projectRoot, decision.relativePath)), sha256: decision.sha256 })));
}

/**
 * One source a discovered scenario binds, read under the scenario's profile; a reader refusal is returned. `bytes`, when
 * given, stands in for the source file's content, which `source.sha256` must then bind (a metamorphic variant).
 */
export async function readSourceFor(
  scenarioPath: string,
  source: SourceDefinition,
  profile: string,
  bytes?: Uint8Array,
): Promise<KernelRead> {
  bytes ??= await readFile(path.join(projectRoot, source.relativePath));
  return readCaseSource({
    relativePath: source.relativePath, bytes, sha256: source.sha256, overlay: await boundOverlay(scenarioPath, source),
    decisions: await boundDecisions(source),
  }, profile);
}

export type ScenarioKernelInput = Readonly<
  { kind: "program"; program: KernelJson } | { kind: "refused"; result: CanonicalResult }
>;

/**
 * The kernel input of one single-instance scenario: its source's IL, or, when the reader refuses the source, the result
 * of that refused deployment, which runs no input. The engine rejects such a definition with the reader's code
 * (`engine-api/src/definition.ts`), the same answer it gives a program admission refuses, so the scenario is compared
 * with CIB's like any other unsupported deployment.
 */
export async function scenarioKernelInput(
  scenarioPath: string,
  source: SourceDefinition,
  profile: string,
): Promise<ScenarioKernelInput> {
  const read = await readSourceFor(scenarioPath, source, profile);
  return read.kind === "refused"
    ? { kind: "refused", result: unsupportedDeploymentResult(read.code) as CanonicalResult }
    : { kind: "program", program: read.program };
}

/** The kernel IL of one source a discovered scenario binds; a reader refusal is a harness error here. */
export async function kernelProgramFor(
  scenarioPath: string,
  source: SourceDefinition,
  profile: string,
): Promise<KernelJson> {
  const bytes = await readFile(path.join(projectRoot, source.relativePath));
  return readCaseKernelProgram({
    relativePath: source.relativePath, bytes, sha256: source.sha256, overlay: await boundOverlay(scenarioPath, source),
    decisions: await boundDecisions(source),
  }, profile);
}
