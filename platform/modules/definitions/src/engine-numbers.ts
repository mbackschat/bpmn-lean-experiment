/**
 * The numbers the engine used, for a store that may have lost some, as one restored from a backup. The engine names a version by its
 * process, its number and its file, so a number given twice would hide whatever the lost version still runs.
 */
import { setTimeout as sleep } from "node:timers/promises";
import { isDeepStrictEqual } from "node:util";

import type { PublicSourceOverlayIdentity } from "@bpmn-lean/platform-contracts";
import { engineDeploymentCapacity } from "@bpmn-lean/platform-engine-gateway";
import type { DefinitionVersionRegistrar, NumberedDefinition, RegisteredDefinitionVersion, RegisteredDefinitionVersions } from "@bpmn-lean/platform-engine-gateway";

import { DefinitionEngineVersionsUntoldError } from "./contracts.js";
import type { DefinitionMetadata, DefinitionNotice, DefinitionNumberRepository, StoredDecisionFile, StoredNumbers } from "./contracts.js";

/** What makes two versions of one number the same: everything the engine names a version by, and its DMN files. */
export type VersionContent = Readonly<{
  processId: string;
  semanticProfile: string;
  sourceSha256: string;
  sourceOverlay: PublicSourceOverlayIdentity | null;
  /** The digests of the DMN files in ascending order. */
  decisionFiles: readonly string[];
}>;

export function sameContent(left: VersionContent, right: VersionContent): boolean {
  const compared = ({ processId, semanticProfile, sourceSha256, sourceOverlay, decisionFiles }: VersionContent): unknown =>
    [processId, semanticProfile, sourceSha256, sourceOverlay === null ? null : [sourceOverlay.id, sourceOverlay.sha256], decisionFiles];
  return isDeepStrictEqual(compared(left), compared(right));
}

export function contentOf(
  { processId, semanticProfile, source, sourceOverlay }: Pick<DefinitionMetadata, "processId" | "semanticProfile" | "source" | "sourceOverlay">,
  files: ReadonlyArray<StoredDecisionFile>,
): VersionContent {
  return { processId, semanticProfile, sourceSha256: source.sha256, sourceOverlay, decisionFiles: files.map(({ sha256 }) => sha256).sort() };
}

/** What the engine registered, or `DefinitionEngineVersionsUntoldError` at `untilEpochMs`, whatever the question still waits for. */
export async function engineVersions(engine: Pick<DefinitionVersionRegistrar, "registeredVersions">, untilEpochMs: number): Promise<RegisteredDefinitionVersions> {
  return await toldBefore(untilEpochMs, engine.registeredVersions(untilEpochMs));
}

/**
 * The first number after `above` under which the engine has no record of this file. It answers a version it recorded by that record
 * for good, so under such a number nothing new would be deployed. Asked only where a deployment is unreadable: every readable one
 * is under a number that is passed over anyway.
 */
export async function unrecordedNumber(
  engine: Pick<DefinitionVersionRegistrar, "recordedVersion">, file: Omit<NumberedDefinition, "version">, above: number, untilEpochMs: number,
): Promise<number> {
  let version = above + 1;
  while (await toldBefore(untilEpochMs, engine.recordedVersion({ ...file, version }, untilEpochMs)) !== null) version += 1;
  return version;
}

async function toldBefore<Answer>(untilEpochMs: number, answer: Promise<Answer>): Promise<Answer> {
  const ended = new AbortController();
  try {
    return await Promise.race([
      answer,
      sleep(Math.max(0, untilEpochMs - Date.now()), undefined, { signal: ended.signal })
        .then((): never => { throw new Error("the engine did not tell its versions in time"); }),
    ]);
  } catch (error) {
    throw new DefinitionEngineVersionsUntoldError(error);
  } finally {
    ended.abort();
  }
}

/** The number a file gets, by what the engine has of its process. */
export type NumberPlan = Readonly<{
  /** The number of the engine's version that the file is, where that one comes back; `null` where the file makes a new version. */
  restore: number | null;
  /** The highest number the engine used. */
  above: number;
  /** The engine's current version, `null` where it has none, and whether the store lost it. */
  current: Readonly<{ version: number; lost: boolean }> | null;
}>;

/**
 * A lost version comes back by its file alone only where it has the highest number of all: every older file deployed again may mean
 * a new version, as a return to earlier rules does, so an older one comes back only under the number its sender names in `asVersion`.
 * A version that the engine refused is none to compare with: it is never the current one, and its number stays used.
 * `null` where the engine has nothing like the file under that number.
 */
export function planNumber(
  sent: VersionContent, asVersion: number | null, registered: readonly RegisteredDefinitionVersion[], stored: StoredNumbers,
): NumberPlan | null {
  const own = registered.filter(({ processId }) => processId === sent.processId);
  const above = Math.max(0, ...own.map(({ version }) => version));
  const newest = own.at(-1);
  const current = newest === undefined ? null : { version: newest.version, lost: !stored.all.has(newest.version) };
  if (asVersion !== null) {
    return own.some((version) => version.version === asVersion && sameContent(version, sent)) ? { restore: asVersion, above, current } : null;
  }
  const highest = own.findLast(({ version }) => version === above);
  const comesBack = highest !== undefined && above > Math.max(0, ...[...stored.all].filter((version) => !stored.refused.has(version))) && sameContent(highest, sent);
  return { restore: comesBack ? above : null, above, current };
}

/** From four fifths of the deployments that the engine takes in all on, each one says how many it has taken. */
const deploymentsWarnedFrom = Math.ceil(engineDeploymentCapacity * 4 / 5);

/**
 * How many deployments the engine has taken once `added` more are in, as its sender is told; `null` below the number to warn from.
 * It is the highest of the engine's own numbers: refused registrations after it can have taken more, which nobody can see.
 */
export function deploymentsRunningOut(processId: string, { versions, unreadable }: RegisteredDefinitionVersions, added: number): DefinitionNotice | null {
  const taken = Math.max(0, ...versions.map(({ deploymentId }) => deploymentId), ...unreadable) + added;
  return taken < deploymentsWarnedFrom ? null
    : { code: "platform.engineDeploymentsRunningOut", element: processId, detail: `${String(taken)} of ${String(engineDeploymentCapacity)}` };
}

/** What the sender of a file is told of the engine's versions that this platform lost; the page words each `code`. */
export function numberNotices(
  processId: string, version: number, plan: NumberPlan, unreadable: readonly number[],
): readonly DefinitionNotice[] {
  const notice = (code: string, ...numbers: readonly number[]): DefinitionNotice =>
    ({ code, element: processId, detail: new Intl.ListFormat("en").format(numbers.map(String)) });
  const { restore, current } = plan;
  return [
    ...restore === null || version !== restore ? [] : [current === null || current.version === restore
      ? notice("platform.versionRestored", restore) : notice("platform.versionRestoredNotCurrent", current.version)],
    ...restore === null && current?.lost === true ? [notice("platform.lostVersionReplaced", current.version)] : [],
    ...unreadable.length === 0 ? [] : [notice("platform.deploymentUnreadable", ...unreadable)],
  ];
}

/** A version that the engine has and the store lost; `current` is the one the engine starts the process by. */
export type LostDefinitionVersion = RegisteredDefinitionVersion & Readonly<{ current: boolean }>;

/** Of `registered`, read before the store, every version whose number the store does not hold. */
export async function lostVersions(
  registered: readonly RegisteredDefinitionVersion[], numbers: Pick<DefinitionNumberRepository, "storedNumbers">,
): Promise<readonly LostDefinitionVersion[]> {
  const newest = new Map(registered.map(({ processId, deploymentId }) => [processId, deploymentId]));
  const lost: LostDefinitionVersion[] = [];
  for (const [processId, current] of newest) {
    const { all: stored } = await numbers.storedNumbers(processId);
    lost.push(...registered.filter((version) => version.processId === processId && !stored.has(version.version))
      .map((version) => ({ ...version, current: version.deploymentId === current })));
  }
  return lost;
}
