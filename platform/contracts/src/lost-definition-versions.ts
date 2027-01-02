import {
  readOwn,
  requireArray,
  requireExactKeys,
  requireNonemptyString,
  requireNullableNonemptyString,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { definitionsCollectionPath } from "./definition-routes.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

/** A version that the engine has and the platform lost, as after its database was restored from a backup. */
export type LostDefinitionVersion = Readonly<{
  processId: string;
  version: number;
  /** The engine's own number of it, which the Incidents page names where it knows no more. */
  deployment: number;
  sourceSha256: string;
  semanticProfile: string;
  sourceOverlayId: string | null;
  /** The digests of the DMN files it was deployed with. */
  decisionFiles: readonly string[];
  /** Whether the engine starts the process by it, so that the next deployment of the process replaces it. */
  current: boolean;
}>;

export type LostDefinitionVersionsResponse = Readonly<{
  versions: readonly LostDefinitionVersion[];
  /** The engine's numbers of the deployments whose process and version nobody can tell. */
  unreadableDeployments: readonly number[];
}>;

export function lostDefinitionVersionsPath(): string {
  return `${definitionsCollectionPath()}/lost-versions`;
}

const lowercaseSha256 = /^[0-9a-f]{64}$/u;

function decodeSha256(value: unknown, label: string): string {
  const sha256 = requireNonemptyString(value, label);
  if (!lowercaseSha256.test(sha256)) throw new TypeError(`${label} must be lowercase SHA-256`);
  return sha256;
}

export function decodeLostDefinitionVersionsResponse(value: unknown): LostDefinitionVersionsResponse {
  requireObject(value, "lost versions");
  requireExactKeys(value, "lost versions", ["unreadableDeployments", "versions"]);
  return {
    versions: requireArray(readOwn(value, "versions"), "versions").map((version, index) => decodeVersion(version, `versions[${String(index)}]`)),
    unreadableDeployments: requireArray(readOwn(value, "unreadableDeployments"), "unreadableDeployments")
      .map((deployment, index) => requirePositiveSafeInteger(deployment, `unreadableDeployments[${String(index)}]`)),
  };
}

function decodeVersion(value: unknown, label: string): LostDefinitionVersion {
  requireObject(value, label);
  requireExactKeys(value, label, ["current", "decisionFiles", "deployment", "processId", "semanticProfile", "sourceOverlayId", "sourceSha256", "version"]);
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), `${label}.processId`),
    version: requirePositiveSafeInteger(readOwn(value, "version"), `${label}.version`),
    deployment: requirePositiveSafeInteger(readOwn(value, "deployment"), `${label}.deployment`),
    sourceSha256: decodeSha256(readOwn(value, "sourceSha256"), `${label}.sourceSha256`),
    semanticProfile: requireNonemptyString(readOwn(value, "semanticProfile"), `${label}.semanticProfile`),
    sourceOverlayId: requireNullableNonemptyString(readOwn(value, "sourceOverlayId"), `${label}.sourceOverlayId`),
    decisionFiles: requireArray(readOwn(value, "decisionFiles"), `${label}.decisionFiles`).map((sha256) => decodeSha256(sha256, `${label}.decisionFiles`)),
    current: requireBoolean(readOwn(value, "current"), `${label}.current`),
  };
}
