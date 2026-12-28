import {
  readOwn,
  requireArray,
  requireExactKeys,
  requireNonemptyString,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { definitionVersionPath } from "./definition-routes.js";

/** Another process whose newest version has a decision of the same id in another file, and so may answer differently. */
export type PublicDecisionElsewhere = Readonly<{ processId: string; version: number }>;

export type PublicDecision = Readonly<{ id: string; elsewhere: readonly PublicDecisionElsewhere[] }>;

/** A DMN file deployed with a definition version, with its decisions in the file's order. */
export type PublicDecisionFile = Readonly<{
  name: string;
  sha256: string;
  byteLength: number;
  decisions: readonly PublicDecision[];
}>;

/** The DMN files of one exact version, in the order of their names; the version keeps them for good. */
export type DefinitionDecisionFilesResponse = Readonly<{
  processId: string;
  version: number;
  files: readonly PublicDecisionFile[];
}>;

const lowercaseSha256 = /^[0-9a-f]{64}$/u;

/** Public endpoint listing the DMN files of one exact version. */
export function definitionDecisionFilesPath(processId: string, version: number): string {
  return `${definitionVersionPath(processId, version)}/decision-files`;
}

/** Public endpoint returning the exact deployed bytes of one of them. */
export function definitionDecisionFilePath(processId: string, version: number, name: string): string {
  if (name.length === 0 || !name.isWellFormed()) throw new TypeError("a DMN file name must be nonempty well-formed Unicode");
  return `${definitionDecisionFilesPath(processId, version)}/${encodeURIComponent(name)}`;
}

export function decodeDefinitionDecisionFilesResponse(value: unknown): DefinitionDecisionFilesResponse {
  requireObject(value, "decision files");
  requireExactKeys(value, "decision files", ["files", "processId", "version"]);
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), "processId"),
    version: requirePositiveSafeInteger(readOwn(value, "version"), "version"),
    files: requireArray(readOwn(value, "files"), "files").map((file, index) => decodeFile(file, `files[${String(index)}]`)),
  };
}

function decodeFile(value: unknown, label: string): PublicDecisionFile {
  requireObject(value, label);
  requireExactKeys(value, label, ["byteLength", "decisions", "name", "sha256"]);
  const sha256 = requireNonemptyString(readOwn(value, "sha256"), `${label}.sha256`);
  if (!lowercaseSha256.test(sha256)) throw new TypeError(`${label}.sha256 must be lowercase SHA-256`);
  return {
    name: requireNonemptyString(readOwn(value, "name"), `${label}.name`),
    sha256,
    byteLength: requirePositiveSafeInteger(readOwn(value, "byteLength"), `${label}.byteLength`),
    decisions: requireArray(readOwn(value, "decisions"), `${label}.decisions`)
      .map((decision, index) => decodeDecision(decision, `${label}.decisions[${String(index)}]`)),
  };
}

function decodeDecision(value: unknown, label: string): PublicDecision {
  requireObject(value, label);
  requireExactKeys(value, label, ["elsewhere", "id"]);
  return {
    id: requireNonemptyString(readOwn(value, "id"), `${label}.id`),
    elsewhere: requireArray(readOwn(value, "elsewhere"), `${label}.elsewhere`).map((other, index) => {
      const where = `${label}.elsewhere[${String(index)}]`;
      requireObject(other, where);
      requireExactKeys(other, where, ["processId", "version"]);
      return {
        processId: requireNonemptyString(readOwn(other, "processId"), `${where}.processId`),
        version: requirePositiveSafeInteger(readOwn(other, "version"), `${where}.version`),
      };
    }),
  };
}
