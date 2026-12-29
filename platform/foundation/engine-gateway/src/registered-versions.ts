import {
  EngineSightingKind, engineDeploymentIds, engineDeployedVersion, engineRecordedVersion, engineSighting, sendingBefore,
  type EngineHost, type EngineDeployedVersion,
} from "@bpmn-lean/engine-api";

import { platformIdentity, type DefinitionIdentity } from "./gateway-context.js";

/** All that the engine names a version by; its DMN files are not in it. */
export type NumberedDefinition = DefinitionIdentity & Readonly<{ version: number; sourceSha256: string }>;

/** A definition version as the engine registered it, with the digests of its DMN files in ascending order. */
export type RegisteredDefinitionVersion = NumberedDefinition & Readonly<{
  /** The engine's own number: of one process the highest is the current one. */
  deploymentId: number;
  decisionFiles: readonly string[];
}>;

/** What the engine recorded for a version: its own number of it, or `null` where it refused it. */
export type RecordedDefinitionVersion = Readonly<{ deploymentId: number | null }>;

/** All the engine registered, by its own numbers in ascending order, with the numbers of those that nobody can tell a version of. */
export type RegisteredDefinitionVersions = Readonly<{ versions: readonly RegisteredDefinitionVersion[]; unreadable: readonly number[] }>;

/** `version` is `null` where the deployment names none, which it never will. */
type Remembered = Readonly<{ runId: string; version: RegisteredDefinitionVersion | null }>;

/** How many deployments are read at a time. */
const readAtOnce = 10;

/**
 * The versions the engine holds. It never changes a deployment, so each is read once and remembered, for as long as the newest
 * remembered one is still under its Run: another engine, or a Temporal put back to an older state, gives the same numbers to other
 * versions. Which engine the server shows is asked only to notice a change during the question, so one that does not say it, as
 * without the right to, answers all the same. What was read is kept when the time ends before the rest, so the next question needs less.
 */
export class RegisteredVersions {
  /** Replaced and never cleared, since a question under way answers from the one it proved. */
  #read: ReadonlyMap<number, Remembered> = new Map();

  constructor(private readonly host: EngineHost) {}

  /** What gives no answer before `sendBeforeEpochMs` is thrown. */
  async all(sendBeforeEpochMs: number): Promise<RegisteredDefinitionVersions> {
    const shown = async (): Promise<string | null> => {
      const sighting = await sendingBefore(sendBeforeEpochMs, () => engineSighting(this.host)).catch(() => null);
      return sighting?.kind === EngineSightingKind.Running ? sighting.firstRunId : null;
    };
    const before = await shown();
    const deploymentIds = await engineDeploymentIds(this.host, sendBeforeEpochMs);
    const remembered = this.#read;
    const newest = Math.max(...remembered.keys());
    const proved = remembered.size === 0 || (await engineDeployedVersion(this.host, newest, sendBeforeEpochMs))?.runId === remembered.get(newest)!.runId;
    const read = new Map(proved ? remembered : []);
    this.#read = read;
    const unknown = deploymentIds.filter((deploymentId) => !read.has(deploymentId));
    for (let from = 0; from < unknown.length; from += readAtOnce) {
      if (Date.now() >= sendBeforeEpochMs) throw new Error("the engine was not asked for every deployment in time");
      const asked = unknown.slice(from, from + readAtOnce);
      const answers = await Promise.all(asked.map((deploymentId) => engineDeployedVersion(this.host, deploymentId, sendBeforeEpochMs)));
      for (const answer of answers) {
        if (answer !== null) read.set(answer.deploymentId, { runId: answer.runId, version: registeredVersion(answer) });
      }
    }
    const after = await shown();
    if (before !== null && after !== null && before !== after) {
      this.#read = new Map();
      throw new Error("the server showed another engine after the question for its deployments");
    }
    const versionOf = (deploymentId: number): RegisteredDefinitionVersion | null => read.get(deploymentId)?.version ?? null;
    return { versions: deploymentIds.map(versionOf).filter((version) => version !== null), unreadable: deploymentIds.filter((deploymentId) => versionOf(deploymentId) === null) };
  }
}

/** What the engine recorded for a version, `null` where it has no record of it (`engineRecordedVersion`). */
export function recordedVersion(
  host: EngineHost, { processId, semanticProfile, sourceOverlay, version, sourceSha256 }: NumberedDefinition, sendBeforeEpochMs: number,
): Promise<RecordedDefinitionVersion | null> {
  return engineRecordedVersion(host, {
    ref: { definitionKey: processId, version, sha256: sourceSha256 }, profile: semanticProfile,
    sourceOverlay: sourceOverlay === null ? null : { id: sourceOverlay.id, sha256: sourceOverlay.sha256 },
  }, sendBeforeEpochMs);
}

export function registeredVersion({ deploymentId, registered }: EngineDeployedVersion): RegisteredDefinitionVersion | null {
  if (registered === null) return null;
  const { definition, decisionFiles } = registered;
  return { ...platformIdentity(definition), deploymentId, version: definition.ref.version!, sourceSha256: definition.ref.sha256, decisionFiles };
}
