import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireNonemptyString, requireNonnegativeSafeInteger, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { EnginePopulationLook } from "./engine-population.js";
import { decodePublicHistoryInstances, maximumCountedHistories, type PublicHistoryInstances } from "./history-losses.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import { UndecodableValueError } from "./undecodable-value-error.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

/** How many instances one release takes, and how many the list names. */
export const maximumReleasedInstances = 200;

export const instanceReleaseBodyByteLimit = 262_144;

/** How many releases are named, the last one first. */
export const maximumNamedReleases = 20;

/** Why Temporal does not know an instance, as far as the times of its last reading and of its retention period tell. */
export const UnknownInstanceCause = {
  /** It was last read longer ago than Temporal keeps an ended instance, so it may have ended and been deleted in between. */
  Expected: "expected",
  /** Temporal should still keep it, or nobody can tell, because no reading of it or no retention period is known. */
  TooEarly: "tooEarly",
} as const;

export type UnknownInstanceCause = typeof UnknownInstanceCause[keyof typeof UnknownInstanceCause];

export type PublicUnknownInstance = DeepReadonly<{
  instance: PublicProcessInstanceIdentity;
  cause: UnknownInstanceCause;
  unknownSince: string;
  /** When its history was last read whole, `null` where that is not known. */
  lastReadAt: string | null;
  releasableFrom: string;
}>;

export type PublicInstanceRelease = DeepReadonly<{
  releaseId: string;
  actorId: string;
  recordedAt: string;
  instances: number;
  /** Whether the actor confirmed that Temporal was put back on purpose. */
  temporalPutBack: boolean;
}>;

/** The instances that the engine does not know and whose end is not stored, and the releases of such ones. */
export type PublicUnknownInstances = DeepReadonly<{
  population: EnginePopulationLook;
  /** Since when Temporal shows an older state of the engine than the platform saw, `null` while it does not. */
  olderSince: string | null;
  /** How many instances have no stored end; this and the two below stop at `maximumCountedHistories`. */
  withoutEnd: number;
  unknown: number;
  tooEarly: number;
  /** At most `maximumReleasedInstances`, those missing too early first; empty unless `population` is `same`. */
  instances: PublicUnknownInstance[];
  /** How many are left out of `instances`, because what is stored of them cannot be read, and take no place there. Where `instances` is full, those behind it are not looked at; 0 unless `population` is `same`. */
  unreadable: number;
  /** At most `maximumNamedReleases` together with the `unreadableReleases`, the last one first. */
  releases: PublicInstanceRelease[];
  /** How many would stand among `releases` and are left out, because their record cannot be read. They took place all the same. */
  unreadableReleases: number;
  /** Released instances that Temporal knows again and that run there. */
  runningAgain: PublicHistoryInstances;
}>;

export type InstanceReleaseRequest = DeepReadonly<{
  processInstanceIds: string[];
  /** Confirms that Temporal was put back on purpose and that no other copy of it runs, which an older state asks for. */
  temporalPutBack?: true;
}>;

export type InstanceReleaseResult = DeepReadonly<{ releaseId: string; recordedAt: string; released: number }>;

export const InstanceReleaseRefusalReason = {
  UnknownInstancesChanged: "unknownInstancesChanged",
  PopulationNotConfirmed: "populationNotConfirmed",
  TemporalStateOlder: "temporalStateOlder",
} as const;

export const UnknownInstanceChange = {
  /** Temporal knows it, or the platform does not hold it as unknown. */
  Known: "known",
  Ended: "ended",
  Released: "released",
  TooRecent: "tooRecent",
  /** The platform has no record of it. */
  Unrecorded: "unrecorded",
  /** What the platform stored of it is damaged, so it cannot be released. */
  Unreadable: "unreadable",
} as const;

export type UnknownInstanceChange = typeof UnknownInstanceChange[keyof typeof UnknownInstanceChange];

export type ChangedUnknownInstance = Readonly<{ processInstanceId: string; why: UnknownInstanceChange }>;

/** Why nothing was released at all: the platform releases every named instance or none. */
export type InstanceReleaseRefusal = DeepReadonly<
  | { reason: typeof InstanceReleaseRefusalReason.UnknownInstancesChanged; changed: ChangedUnknownInstance[] }
  | { reason: typeof InstanceReleaseRefusalReason.PopulationNotConfirmed; population: Exclude<EnginePopulationLook, "same" | "unanswered"> }
  | { reason: typeof InstanceReleaseRefusalReason.TemporalStateOlder; olderSince: string }
>;

export type InstanceReleaseRefusalResponse = Readonly<{ refused: InstanceReleaseRefusal }>;

export const UnknownInstancesApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.InternalFailure,
] as const;

export const InstanceReleaseApiErrorCodes = [
  ...UnknownInstancesApiErrorCodes,
  PublicApiErrorCode.UnsupportedMediaType,
  PublicApiErrorCode.PayloadTooLarge,
  PublicApiErrorCode.Conflict,
  PublicApiErrorCode.EngineUnanswered,
] as const;

const unknownInstancesBasePath = "/api/v1/unknown-instances";
const releasesPath = `${unknownInstancesBasePath}/releases/`;
const canonicalUuid = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/u;

export function unknownInstancesPath(): string {
  return unknownInstancesBasePath;
}

/** Whether the path is this resource's; a query on it is refused. */
export function matchUnknownInstancesPath(pathAndQuery: string): boolean {
  const [pathname, query] = pathAndQuery.split("?", 2);
  if (pathname !== unknownInstancesBasePath) return false;
  if (query !== undefined) throw new TypeError("the unknown instances take no query");
  return true;
}

export function instanceReleasePath(releaseId: string): string {
  return `${releasesPath}${requireReleaseId(releaseId, "releaseId")}`;
}

/** The release that the path names, `null` for another path. */
export function matchInstanceReleasePath(pathAndQuery: string): string | null {
  return pathAndQuery.startsWith(releasesPath) ? requireReleaseId(pathAndQuery.slice(releasesPath.length), "releaseId") : null;
}

export function decodeInstanceReleaseRequest(value: unknown): InstanceReleaseRequest {
  const label = "instance release request";
  requireObject(value, label);
  const putBack = Object.hasOwn(value, "temporalPutBack");
  requireExactKeys(value, label, ["processInstanceIds", ...(putBack ? ["temporalPutBack"] : [])]);
  const ids = requireList(readOwn(value, "processInstanceIds"), `${label}.processInstanceIds`)
    .map((id, index) => requireNonemptyString(id, `${label}.processInstanceIds[${index}]`));
  if (ids.length === 0 || ids.length > maximumReleasedInstances || new Set(ids).size !== ids.length || !ids.every((id) => id.isWellFormed())) {
    throw new TypeError(`${label}.processInstanceIds must name 1 to ${maximumReleasedInstances} instances, each once`);
  }
  if (putBack && readOwn(value, "temporalPutBack") !== true) throw new TypeError(`${label}.temporalPutBack is true or left out`);
  return { processInstanceIds: ids, ...(putBack ? { temporalPutBack: true } : {}) };
}

export function decodeInstanceReleaseResult(value: unknown): InstanceReleaseResult {
  const label = "instance release";
  requireObject(value, label);
  requireExactKeys(value, label, ["recordedAt", "releaseId", "released"]);
  return {
    releaseId: requireReleaseId(readOwn(value, "releaseId"), `${label}.releaseId`),
    recordedAt: decodeCanonicalUtcInstant(readOwn(value, "recordedAt"), `${label}.recordedAt`),
    released: requireReleasedCount(readOwn(value, "released"), `${label}.released`),
  };
}

export function decodeInstanceReleaseRefusal(value: unknown): InstanceReleaseRefusalResponse {
  const label = "instance release refusal";
  requireObject(value, label);
  requireExactKeys(value, label, ["refused"]);
  const refused = readOwn(value, "refused");
  requireObject(refused, `${label}.refused`);
  const reason = readOwn(refused, "reason");
  switch (reason) {
    case InstanceReleaseRefusalReason.UnknownInstancesChanged: {
      requireExactKeys(refused, `${label}.refused`, ["changed", "reason"]);
      const changed = requireList(readOwn(refused, "changed"), `${label}.refused.changed`).map((entry, index) => decodeChanged(entry, `${label}.refused.changed[${index}]`));
      if (changed.length === 0 || changed.length > maximumReleasedInstances) throw new TypeError(`${label}.refused.changed names no possible number of instances`);
      return { refused: { reason, changed } };
    }
    case InstanceReleaseRefusalReason.PopulationNotConfirmed: {
      requireExactKeys(refused, `${label}.refused`, ["population", "reason"]);
      const population = decodeLook(readOwn(refused, "population"), `${label}.refused.population`);
      if (population === EnginePopulationLook.Same || population === EnginePopulationLook.Unanswered) throw new TypeError(`${label}.refused.population is no reason`);
      return { refused: { reason, population } };
    }
    case InstanceReleaseRefusalReason.TemporalStateOlder:
      requireExactKeys(refused, `${label}.refused`, ["olderSince", "reason"]);
      return { refused: { reason, olderSince: decodeCanonicalUtcInstant(readOwn(refused, "olderSince"), `${label}.refused.olderSince`) } };
    default:
      throw new TypeError(`${label}.refused.reason is not public`);
  }
}

export function decodeInstanceReleaseApiResponse(
  value: unknown,
): InstanceReleaseResult | InstanceReleaseRefusalResponse | PublicApiErrorResponse<typeof InstanceReleaseApiErrorCodes[number]> {
  if (has(value, "error")) return decodePublicApiErrorResponse(value, InstanceReleaseApiErrorCodes);
  return has(value, "refused") ? decodeInstanceReleaseRefusal(value) : decodeInstanceReleaseResult(value);
}

export function decodePublicUnknownInstances(value: unknown): PublicUnknownInstances {
  const label = "unknown instances";
  requireObject(value, label);
  requireExactKeys(value, label, ["instances", "olderSince", "population", "releases", "runningAgain", "tooEarly", "unknown", "unreadable", "unreadableReleases", "withoutEnd"]);
  const population = decodeLook(readOwn(value, "population"), `${label}.population`);
  const count = (key: string): number => {
    const counted = requireNonnegativeSafeInteger(readOwn(value, key), `${label}.${key}`);
    if (counted > maximumCountedHistories) throw new TypeError(`${label}.${key} is higher than the platform counts`);
    return counted;
  };
  const [withoutEnd, unknown, tooEarly, unreadable, unreadableReleases] = [count("withoutEnd"), count("unknown"), count("tooEarly"), count("unreadable"), count("unreadableReleases")];
  if (tooEarly > unknown || unknown > withoutEnd) throw new TypeError(`${label} counts more than there are`);
  const instances = requireList(readOwn(value, "instances"), `${label}.instances`).map((entry, index) => decodeUnknownInstance(entry, `${label}.instances[${index}]`));
  const told = instances.length + unreadable;
  const isWhole = population !== EnginePopulationLook.Same ? told === 0 : instances.length === maximumReleasedInstances ? told <= unknown : told === unknown;
  if (instances.length > maximumReleasedInstances || !isWhole) {
    throw new TypeError(`${label}.instances does not name the instances it counts`);
  }
  const releases = requireList(readOwn(value, "releases"), `${label}.releases`).map((entry, index) => decodePublicInstanceRelease(entry, `${label}.releases[${index}]`));
  if (releases.length + unreadableReleases > maximumNamedReleases) throw new TypeError(`${label}.releases names too many`);
  const olderSince = readOwn(value, "olderSince");
  return {
    population, olderSince: olderSince === null ? null : decodeCanonicalUtcInstant(olderSince, `${label}.olderSince`),
    withoutEnd, unknown, tooEarly, instances, unreadable, releases, unreadableReleases, runningAgain: decodePublicHistoryInstances(readOwn(value, "runningAgain"), `${label}.runningAgain`),
  };
}

export function decodeUnknownInstancesApiResponse(
  value: unknown,
): PublicUnknownInstances | PublicApiErrorResponse<typeof UnknownInstancesApiErrorCodes[number]> {
  return has(value, "error") ? decodePublicApiErrorResponse(value, UnknownInstancesApiErrorCodes) : decodePublicUnknownInstances(value);
}

export function decodeUnknownInstanceCause(value: unknown, label: string): UnknownInstanceCause {
  const cause = Object.values(UnknownInstanceCause).find((one) => one === value);
  if (cause === undefined) throw new TypeError(`${label} is not public`);
  return cause;
}

export function requireReleaseId(value: unknown, label: string): string {
  if (typeof value !== "string" || !canonicalUuid.test(value)) throw new UndecodableValueError(`${label} must be a canonical UUID`);
  return value;
}

function decodeUnknownInstance(value: unknown, label: string): PublicUnknownInstance {
  requireObject(value, label);
  requireExactKeys(value, label, ["cause", "instance", "lastReadAt", "releasableFrom", "unknownSince"]);
  const lastReadAt = readOwn(value, "lastReadAt");
  return {
    instance: decodePublicProcessInstanceIdentity(readOwn(value, "instance"), `${label}.instance`),
    cause: decodeUnknownInstanceCause(readOwn(value, "cause"), `${label}.cause`),
    unknownSince: decodeCanonicalUtcInstant(readOwn(value, "unknownSince"), `${label}.unknownSince`),
    lastReadAt: lastReadAt === null ? null : decodeCanonicalUtcInstant(lastReadAt, `${label}.lastReadAt`),
    releasableFrom: decodeCanonicalUtcInstant(readOwn(value, "releasableFrom"), `${label}.releasableFrom`),
  };
}

export function decodePublicInstanceRelease(value: unknown, label: string): PublicInstanceRelease {
  requireObject(value, label);
  requireExactKeys(value, label, ["actorId", "instances", "recordedAt", "releaseId", "temporalPutBack"]);
  return {
    releaseId: requireReleaseId(readOwn(value, "releaseId"), `${label}.releaseId`),
    actorId: requireNonemptyString(readOwn(value, "actorId"), `${label}.actorId`),
    recordedAt: decodeCanonicalUtcInstant(readOwn(value, "recordedAt"), `${label}.recordedAt`),
    instances: requireReleasedCount(readOwn(value, "instances"), `${label}.instances`),
    temporalPutBack: requireBoolean(readOwn(value, "temporalPutBack"), `${label}.temporalPutBack`),
  };
}

function decodeChanged(value: unknown, label: string): ChangedUnknownInstance {
  requireObject(value, label);
  requireExactKeys(value, label, ["processInstanceId", "why"]);
  const why = Object.values(UnknownInstanceChange).find((one) => one === readOwn(value, "why"));
  if (why === undefined) throw new TypeError(`${label}.why is not public`);
  return { processInstanceId: requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`), why };
}

function decodeLook(value: unknown, label: string): EnginePopulationLook {
  const look = Object.values(EnginePopulationLook).find((one) => one === value);
  if (look === undefined) throw new TypeError(`${label} is not public`);
  return look;
}

function requireReleasedCount(value: unknown, label: string): number {
  const count = requirePositiveSafeInteger(value, label);
  if (count > maximumReleasedInstances) throw new UndecodableValueError(`${label} is higher than one release takes`);
  return count;
}

function requireList(value: unknown, label: string): readonly unknown[] {
  if (!Array.isArray(value)) throw new TypeError(`${label} must be a list`);
  return Array.from(value);
}

function has(value: unknown, key: string): boolean {
  return value !== null && typeof value === "object" && Object.hasOwn(value, key);
}
