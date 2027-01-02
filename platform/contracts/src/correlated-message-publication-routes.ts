import { withinIdentifierLimit } from "./caller-identifier.js";
import { definitionVersionsPath } from "./definition-routes.js";
import { LegacyPublicApiErrorCodes, PublicApiErrorCode } from "./definitions.js";

/**
 * The error codes of the correlated Message routes: the ordinary set, `forbidden` (403) for a publication by somebody outside the operations group, `correlationUnavailable` (503) while the
 * engine cannot match a Message to an open wait by its correlation, or cannot be asked which Messages a version waits for, and `engineUnanswered` (503) for a publication that got no
 * answer in time and whose Message may still be delivered.
 */
export const CorrelatedMessageApiErrorCodes = [
  ...LegacyPublicApiErrorCodes,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.CorrelationUnavailable,
  PublicApiErrorCode.EngineUnanswered,
] as const;

const correlatedMessagesRoute =
  /^\/api\/v1\/definitions\/([^/]*)\/versions\/([^/]*)\/correlated-messages$/u;
const correlatedMessagePublicationRoute =
  /^\/api\/v1\/definitions\/([^/]*)\/versions\/([^/]*)\/correlated-messages\/publications\/([^/]*)$/u;
const canonicalPositiveInteger = /^[1-9][0-9]*$/u;

export type DefinitionCorrelatedMessagesPathMatch = Readonly<{
  processId: string;
  version: number;
}>;

export type DefinitionCorrelatedMessagePublicationPathMatch = Readonly<{
  processId: string;
  version: number;
  commandId: string;
}>;

/** Public capability endpoint for one exact definition version. */
export function definitionCorrelatedMessagesPath(
  processId: string,
  version: number,
): string {
  return `${definitionVersionPath(processId, version)}/correlated-messages`;
}

/** Public command endpoint for the correlated Messages of one exact definition version. */
export function definitionCorrelatedMessagePublicationPath(
  processId: string,
  version: number,
  commandId: string,
): string {
  requireWellFormedNonempty(commandId, "commandId");
  return `${definitionCorrelatedMessagesPath(processId, version)}/publications/${encodeURIComponent(commandId)}`;
}

/** Matches only the exact definition-scoped capability route. */
export function matchDefinitionCorrelatedMessagesPath(
  pathname: string,
): DefinitionCorrelatedMessagesPathMatch | null {
  const match = correlatedMessagesRoute.exec(pathname);
  return match === null
    ? null
    : {
        processId: decodeSegment(match[1] ?? "", "processId"),
        version: decodeVersionSegment(match[2] ?? ""),
      };
}

/** Matches only the exact correlated Message publication command. */
export function matchDefinitionCorrelatedMessagePublicationPath(
  pathname: string,
): DefinitionCorrelatedMessagePublicationPathMatch | null {
  const match = correlatedMessagePublicationRoute.exec(pathname);
  return match === null
    ? null
    : {
        processId: decodeSegment(match[1] ?? "", "processId"),
        version: decodeVersionSegment(match[2] ?? ""),
        commandId: withinIdentifierLimit(decodeSegment(match[3] ?? "", "commandId"), "commandId"),
      };
}

function definitionVersionPath(processId: string, version: number): string {
  if (!Number.isSafeInteger(version) || version <= 0) {
    throw new RangeError("version must be a positive safe integer");
  }
  return `${definitionVersionsPath(processId)}/${version}`;
}

function decodeSegment(raw: string, label: string): string {
  let decoded: string;
  try {
    decoded = decodeURIComponent(raw);
  } catch {
    throw new TypeError(`${label} segment must be valid URI encoding`);
  }
  requireWellFormedNonempty(decoded, label);
  return decoded;
}

function decodeVersionSegment(raw: string): number {
  if (!canonicalPositiveInteger.test(raw)) {
    throw new TypeError("version segment must be a canonical positive safe integer");
  }
  const version = Number(raw);
  if (!Number.isSafeInteger(version)) {
    throw new TypeError("version segment must be a canonical positive safe integer");
  }
  return version;
}

function requireWellFormedNonempty(value: string, label: string): void {
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`${label} must not be empty`);
  }
  if (!value.isWellFormed()) {
    throw new TypeError(`${label} must contain well-formed Unicode`);
  }
}
