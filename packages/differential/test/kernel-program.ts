/** The kernel IL a differential case feeds both kernels. */
import { readFileSync, readdirSync } from "node:fs";
import path from "node:path";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { KernelJson, KernelProfileOptions, KernelRead, KernelSource } from "@bpmn-lean/bpmn-source";
import type { JsonValue, Program } from "@bpmn-lean/kernel";

import { parseWireJson } from "../../../scripts/strict-json.ts";
import { admit, decodeProgram, encodeProgram, stimulusFromJson } from "../../kernel/test/lean-paired.ts";
import { projectRoot } from "./pipeline-target-support.ts";

type ProfileDocument = Readonly<{ bpmn?: Readonly<{ relationships?: ReadonlyArray<string> }> }>;

const readLimits = { maxBytes: 1024 * 1024, parserDeadlineMs: 1_000 };

export type CaseSource = Readonly<{
  relativePath: string;
  bytes: Uint8Array;
  sha256: string;
  overlay: KernelSource["overlay"];
  decisions?: KernelSource["decisions"];
}>;

/**
 * A catalog profile's identifier and the relationships it selects, read from `profiles/<id>/profile.json`: a test names
 * a profile by what it selects, never by its identifier (guard 7).
 */
export type CatalogProfile = Readonly<{ id: string; relationships: readonly string[] }>;

export function catalogProfiles(root: string = projectRoot): CatalogProfile[] {
  const directory = path.join(root, "profiles");
  return readdirSync(directory, { withFileTypes: true }).filter((entry) => entry.isDirectory()).map((entry) => entry.name)
    .sort((left, right) => (left < right ? -1 : left > right ? 1 : 0))
    .map((name) => {
      const file = path.join(directory, name, "profile.json");
      const profile = parseWireJson<ProfileDocument & Readonly<{ id: string }>>(readFileSync(file, "utf8"), file);
      return { id: profile.id, relationships: profile.bpmn?.relationships ?? [] };
    });
}

/** The catalog profiles that select `relation`, or with `selected` false, those that do not. */
export function profilesSelecting(relation: string, selected = true): string[] {
  return catalogProfiles().filter((profile) => profile.relationships.includes(relation) === selected).map((profile) => profile.id);
}

/**
 * The one catalog profile that selects every relationship of `selects` and none of `omits`: a test names the relations
 * its expectation rests on.
 */
export function catalogProfile(selects: readonly string[], omits: readonly string[] = []): string {
  const matching = catalogProfiles().filter((profile) =>
    selects.every((relation) => profile.relationships.includes(relation)) && !omits.some((relation) => profile.relationships.includes(relation)));
  const [only, ...others] = matching;
  if (only === undefined || others.length > 0) {
    throw new Error(`${matching.length} catalog profiles select ${selects.join(", ") || "anything"} without ${omits.join(", ") || "nothing"}, not one`);
  }
  return only.id;
}

/**
 * The CIB cumulative profile as `profiles/README.md` sets it apart: it selects `CIB-INT-0007`, which the standards
 * profile does not, and not the scope-chain restriction `CIB-EXT-0020`, which its sibling adds.
 */
export function cibCumulativeProfile(): string {
  return catalogProfile(["CIB-INT-0007"], ["CIB-EXT-0020"]);
}

/** The kernel options profile `profileId` selects, derived from its CIB relations. */
export function profileKernelOptions(profileId: string, root: string = projectRoot): KernelProfileOptions {
  const file = path.join(root, "profiles", profileId, "profile.json");
  const profile = parseWireJson<ProfileDocument>(readFileSync(file, "utf8"), file);
  return kernelProfileOptions(profile.bpmn?.relationships ?? []);
}

/** Reads one BPMN source with the relations its profile selects; a refusal is returned, not thrown. */
export async function readCaseSource(source: CaseSource, profileId: string): Promise<KernelRead> {
  return readKernelProgram({
    bytes: source.bytes,
    expectedSha256: source.sha256,
    overlay: source.overlay,
    profile: profileId,
    limits: readLimits,
    ...(source.decisions === undefined ? {} : { decisions: source.decisions }),
  }, profileKernelOptions(profileId));
}

/**
 * Reads one case's BPMN source to the kernel IL.
 *
 * For callers whose model must be read, a population definition or a fixture: a refusal here is a harness error. A
 * single-instance scenario's refused source is a refused deployment instead (`scenarioKernelInput`).
 */
export async function readCaseKernelProgram(source: CaseSource, profileId: string): Promise<KernelJson> {
  const read = await readCaseSource(source, profileId);
  if (read.kind === "refused") {
    throw new Error(`Kernel reader refused ${source.relativePath}: ${read.code} ${read.element ?? ""} ${read.evidence}`);
  }
  return read.program;
}

export type KernelAdmission = Readonly<{ status: "accepted" } | { status: "rejected"; refusal: string }>;

/** `kernelAdmission` with the admitted program. */
export function kernelAdmittedProgram(read: KernelRead): Readonly<{ status: "accepted"; program: Program } | { status: "rejected"; refusal: string }> {
  if (read.kind === "refused") return { status: "rejected", refusal: read.code };
  const decoded = decodeProgram(read.program);
  if (!decoded.ok) return { status: "rejected", refusal: decoded.refusal };
  const refusal = admit(decoded.value);
  return refusal === null ? { status: "accepted", program: decoded.value } : { status: "rejected", refusal };
}

/** The kernel's admission decision for one read: the reader's refusal, a strict-decoding refusal, or `admit`'s. */
export function kernelAdmission(read: KernelRead): KernelAdmission {
  const admitted = kernelAdmittedProgram(read);
  return admitted.status === "accepted" ? { status: "accepted" } : admitted;
}

/** The kernel's own reading of one scenario stimulus, values and payloads included: accepted, or the codec's refusal. */
export function kernelStimulusDecoding(stimulus: unknown): Readonly<{ ok: true } | { ok: false; refusal: string }> {
  const decoded = stimulusFromJson(stimulus);
  return decoded.ok ? { ok: true } : { ok: false, refusal: decoded.refusal };
}

/** The kernel codec's canonical encoding of a read program (guard 21's row fixtures), or its strict-decoding refusal. */
export function canonicalKernelProgram(program: KernelJson): Readonly<{ ok: true; value: JsonValue } | { ok: false; refusal: string }> {
  const decoded = decodeProgram(program);
  return decoded.ok ? { ok: true, value: encodeProgram(decoded.value) } : { ok: false, refusal: decoded.refusal };
}
