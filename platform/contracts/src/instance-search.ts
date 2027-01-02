import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireExactKeys, requireNonemptyString, requireNonnegativeSafeInteger, requireObject, requirePositiveSafeInteger } from "./decoder-primitives.js";
import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

/** How many versions the answer names at most. */
export const maximumUnrecordedVersions = 50;

/** What the platform has of a version that an instance it has no record of runs. */
export const UnrecordedVersionState = {
  /** It has the version, so it takes these instances up, in portions while there are many. */
  Present: "present",
  /** It has the file under this number, but the engine has not answered its registration, which also judges the DMN files. The instances wait for that. */
  Unconfirmed: "unconfirmed",
  /** It has no version of this number: the file with the checksum is to be deployed again, with the DMN files it had, and must become this version. */
  Missing: "missing",
  /** It has another file, semantic profile, overlay or other DMN files under this number, so it can never show these instances. */
  Replaced: "replaced",
} as const;

export type UnrecordedVersionState = typeof UnrecordedVersionState[keyof typeof UnrecordedVersionState];

/** The instances of the engine that the platform has no record of, as after its own database was restored from a backup. */
export type PublicInstanceSearch = DeepReadonly<{
  /** Whether instances may exist that the search has not met yet. */
  looking: boolean;
  /** Everything that began before this moment was searched for, `null` before the first search came through. It lies at least 20 minutes before the last round. */
  searchedAt: string | null;
  /** The versions they run, one entry each in the order of process and number, at most `maximumUnrecordedVersions` of them. */
  versions: { processId: string; version: number; sourceSha256: string; state: UnrecordedVersionState; instances: number }[];
  /** Whether there are more versions or deployments than are named. */
  moreVersions: boolean;
  /** There where the platform cannot read of some instances which version they run, so that they stand in no number here. */
  hasUnreadable?: true;
  /**
   * What the engine began by itself in versions the platform does not have, or that nobody can match with one of its own. It tells only
   * the number of their deployment, and the process and file behind it, `null` where nobody told them: the platform may then have the
   * version. At most `maximumUnrecordedVersions`, in the order of the numbers.
   */
  deployments: { number: number; processId: string | null; sourceSha256: string | null; instances: number }[];
  /** Instances that could not be asked yet whether their start went through; they stand in no other number. */
  undecided: number;
  /**
   * Instances without a record that the platform found and took up, over all time; they stand in its lists, and `versions` names those
   * that are not taken up yet.
   */
  takenUp: number;
  /** What else stands at the engine's address and is no instance of it, of the last two days that were searched. */
  foreign: number;
}>;

export const InstanceSearchApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.InternalFailure,
] as const;

const instanceSearchBasePath = "/api/v1/instance-search";

export function instanceSearchPath(): string {
  return instanceSearchBasePath;
}

/** Whether the path is this resource's; a query on it is refused. */
export function matchInstanceSearchPath(pathAndQuery: string): boolean {
  const [pathname, query] = pathAndQuery.split("?", 2);
  if (pathname !== instanceSearchBasePath) return false;
  if (query !== undefined) throw new TypeError("the instance search takes no query");
  return true;
}

const states: readonly UnrecordedVersionState[] = Object.values(UnrecordedVersionState);
const sha256 = /^[0-9a-f]{64}$/u;

export function decodePublicInstanceSearch(value: unknown): PublicInstanceSearch {
  const label = "instance search";
  requireObject(value, label);
  const hasUnreadable = Object.hasOwn(value, "hasUnreadable");
  requireExactKeys(value, label, ["deployments", "foreign", "looking", "moreVersions", "searchedAt", "takenUp", "undecided", "versions", ...hasUnreadable ? ["hasUnreadable"] : []]);
  if (hasUnreadable && readOwn(value, "hasUnreadable") !== true) throw new TypeError(`${label}.hasUnreadable is there where it is true alone`);
  const looking = requireBoolean(readOwn(value, "looking"), `${label}.looking`);
  const searchedAt = readOwn(value, "searchedAt");
  if (searchedAt === null && !looking) throw new TypeError(`${label}.looking contradicts that nothing was searched`);
  const list = (key: string): readonly unknown[] => {
    const items = readOwn(value, key);
    if (!Array.isArray(items) || items.length > maximumUnrecordedVersions) throw new TypeError(`${label}.${key} is not a list of this length`);
    return items;
  };
  const count = (key: string): number => requireNonnegativeSafeInteger(readOwn(value, key), `${label}.${key}`);
  return {
    looking,
    searchedAt: searchedAt === null ? null : decodeCanonicalUtcInstant(searchedAt, `${label}.searchedAt`),
    versions: list("versions").map((version, index) => decodeVersion(version, `${label}.versions[${index}]`)),
    deployments: list("deployments").map((deployment, index) => decodeDeployment(deployment, `${label}.deployments[${index}]`)),
    moreVersions: requireBoolean(readOwn(value, "moreVersions"), `${label}.moreVersions`),
    ...hasUnreadable ? { hasUnreadable } : {},
    undecided: count("undecided"), takenUp: count("takenUp"), foreign: count("foreign"),
  };
}

export function decodeInstanceSearchApiResponse(
  value: unknown,
): PublicInstanceSearch | PublicApiErrorResponse<typeof InstanceSearchApiErrorCodes[number]> {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error")
    ? decodePublicApiErrorResponse(value, InstanceSearchApiErrorCodes)
    : decodePublicInstanceSearch(value);
}

function decodeVersion(value: unknown, label: string): PublicInstanceSearch["versions"][number] {
  requireObject(value, label);
  requireExactKeys(value, label, ["instances", "processId", "sourceSha256", "state", "version"]);
  const state = states.find((one) => one === readOwn(value, "state"));
  if (state === undefined) throw new TypeError(`${label}.state is not public`);
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), `${label}.processId`),
    version: requirePositiveSafeInteger(readOwn(value, "version"), `${label}.version`),
    sourceSha256: requireDigest(value, label), state,
    instances: requirePositiveSafeInteger(readOwn(value, "instances"), `${label}.instances`),
  };
}

function decodeDeployment(value: unknown, label: string): PublicInstanceSearch["deployments"][number] {
  requireObject(value, label);
  requireExactKeys(value, label, ["instances", "number", "processId", "sourceSha256"]);
  const told = readOwn(value, "processId") !== null;
  if (told !== (readOwn(value, "sourceSha256") !== null)) throw new TypeError(`${label} tells one of process and file`);
  return {
    number: requireNonnegativeSafeInteger(readOwn(value, "number"), `${label}.number`),
    processId: told ? requireNonemptyString(readOwn(value, "processId"), `${label}.processId`) : null,
    sourceSha256: told ? requireDigest(value, label) : null,
    instances: requirePositiveSafeInteger(readOwn(value, "instances"), `${label}.instances`),
  };
}

function requireDigest(value: object, label: string): string {
  const digest = requireNonemptyString(readOwn(value, "sourceSha256"), `${label}.sourceSha256`);
  if (!sha256.test(digest)) throw new TypeError(`${label}.sourceSha256 is no checksum`);
  return digest;
}
