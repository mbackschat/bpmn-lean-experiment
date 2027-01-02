import { decodeStatedHistoryDays, decodeVersionHistoryDays } from "./history-days.js";
import {
  DefinitionDeployStatus,
  PublicApiErrorCode,
} from "./definitions.js";
import {
  decodeDeployedDefinitionVersion,
  decodeExactPublicSourceIdentity,
} from "./deployed-definition-decoder.js";
import {
  readOwn,
  requireExactKeys,
  requireListKeys,
  requireNonemptyString,
  requireNullableNonemptyString,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { decodePublicTimerStart } from "./timer-starts.js";
import type {
  AdmissionDiagnostic,
  DefinitionDeployResult,
  DefinitionListResponse,
  DefinitionNoticesResponse,
  PublicMessageName,
  DefinitionVersionListResponse,
  DeployedDefinitionVersion,
  DeploymentNotice,
  PublicApiErrorCatalogCode,
  PublicApiErrorResponse,
  RejectedDefinitionResult,
} from "./definitions.js";

/** Decodes one deployment response and rejects unknown or private fields at every level. */
export function decodeDefinitionDeployResult(value: unknown): DefinitionDeployResult {
  requireObject(value, "deployment result");
  const status = readOwn(value, "status");
  switch (status) {
    case DefinitionDeployStatus.Deployed:
      const hasCallers = Object.hasOwn(value, "callersBehind");
      requireExactKeys(value, "deployment result", ["definition", "historyDays", "notices", "status", "timerStart", ...hasCallers ? ["callersBehind"] : []]);
      const callersBehind = hasCallers ? readOwn(value, "callersBehind") : null;
      const timerStart = readOwn(value, "timerStart");
      return {
        status,
        definition: decodeDeployedDefinitionVersion(
          readOwn(value, "definition"),
          "definition",
        ),
        notices: decodeNotices(readOwn(value, "notices")),
        historyDays: decodeStatedHistoryDays(readOwn(value, "historyDays"), "historyDays"),
        timerStart: timerStart === null ? null : decodePublicTimerStart(timerStart, "timerStart"),
        ...hasCallers ? { callersBehind: callersBehind === null ? null : requirePositiveSafeInteger(callersBehind, "callersBehind") } : {},
      };
    case DefinitionDeployStatus.Rejected:
      return decodeRejectedDefinition(value);
    default:
      throw new TypeError("deployment result.status must be deployed or rejected");
  }
}

export function decodeDefinitionNoticesResponse(value: unknown): DefinitionNoticesResponse {
  requireObject(value, "definition notices");
  const isRegisteredOtherwise = Object.hasOwn(value, "isRegisteredOtherwise");
  const hasMessageNames = Object.hasOwn(value, "messageNames");
  requireExactKeys(value, "definition notices", ["historyDays", ...(isRegisteredOtherwise ? ["isRegisteredOtherwise"] : []), ...(hasMessageNames ? ["messageNames"] : []), "notices", "processId", "version"]);
  if (isRegisteredOtherwise && readOwn(value, "isRegisteredOtherwise") !== true) throw new TypeError("definition notices.isRegisteredOtherwise must be true where it is present");
  const notices = readOwn(value, "notices");
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), "processId"),
    version: requirePositiveSafeInteger(readOwn(value, "version"), "version"),
    notices: notices === null ? null : decodeNotices(notices),
    historyDays: decodeVersionHistoryDays(readOwn(value, "historyDays"), "historyDays"),
    ...(isRegisteredOtherwise ? { isRegisteredOtherwise: true } : {}),
    ...(hasMessageNames ? { messageNames: decodeMessageNames(readOwn(value, "messageNames")) } : {}),
  };
}

function decodeMessageNames(value: unknown): readonly PublicMessageName[] {
  if (!Array.isArray(value)) throw new TypeError("messageNames must be an array");
  return value.map((each: unknown, index) => {
    const label = `messageNames[${String(index)}]`;
    requireObject(each, label);
    requireExactKeys(each, label, ["messageId", "name"]);
    return { messageId: requireNonemptyString(readOwn(each, "messageId"), `${label}.messageId`), name: requireNonemptyString(readOwn(each, "name"), `${label}.name`) };
  });
}

/** Decodes the collection response used by definition-list clients. */
export function decodeDefinitionListResponse(value: unknown): DefinitionListResponse {
  requireObject(value, "definition list");
  const unnamed = requireListKeys(value, "definition list", ["definitions"]);
  return {
    definitions: decodeDefinitionArray(readOwn(value, "definitions"), "definitions"),
    ...unnamed,
  };
}

/** Decodes one process's complete public version list and checks its repeated identity. */
export function decodeDefinitionVersionListResponse(
  value: unknown,
): DefinitionVersionListResponse {
  requireObject(value, "definition version list");
  const isPending = Object.hasOwn(value, "pending");
  const unnamed = requireListKeys(value, "definition version list", isPending ? ["pending", "processId", "versions"] : ["processId", "versions"]);
  const processId = requireNonemptyString(readOwn(value, "processId"), "processId");
  const versions = decodeDefinitionArray(readOwn(value, "versions"), "versions");
  versions.forEach((version, index) => {
    if (version.processId !== processId) {
      throw new TypeError(`versions[${index}].processId must equal processId`);
    }
  });
  if (!isPending) return { processId, versions, ...unnamed };
  const pending = readOwn(value, "pending");
  if (!Array.isArray(pending) || pending.length === 0) throw new TypeError("pending must be a nonempty array");
  return { processId, versions, ...unnamed, pending: pending.map((version: unknown, index) => {
    if (!versions.some((listed) => listed.version === version)) throw new TypeError(`pending[${index}] must be a listed version`);
    return requirePositiveSafeInteger(version, `pending[${index}]`);
  }) };
}

/** Decodes a closed public API error response without accepting private details. */
export function decodePublicApiErrorResponse<
  Code extends PublicApiErrorCatalogCode,
>(
  value: unknown,
  allowedCodes: readonly Code[],
): PublicApiErrorResponse<Code> {
  const exactAllowedCodes = requireExactAllowedCodes(allowedCodes);
  requireObject(value, "API error response");
  requireExactKeys(value, "API error response", ["error"]);
  const error = readOwn(value, "error");
  requireObject(error, "API error");
  const code = decodePublicApiErrorCode(readOwn(error, "code"), exactAllowedCodes);
  const isPending = code === PublicApiErrorCode.VersionPending;
  requireExactKeys(error, "API error", isPending ? ["code", "definition", "message"] : ["code", "message"]);
  const message = requireNonemptyString(readOwn(error, "message"), "API error.message");
  if (!isPending) return { error: { code, message } } as PublicApiErrorResponse<Code>;
  const definition = readOwn(error, "definition");
  requireObject(definition, "API error.definition");
  requireExactKeys(definition, "API error.definition", ["processId", "version"]);
  return { error: { code, message, definition: {
    processId: requireNonemptyString(readOwn(definition, "processId"), "API error.definition.processId"),
    version: requirePositiveSafeInteger(readOwn(definition, "version"), "API error.definition.version"),
  } } } as PublicApiErrorResponse<Code>;
}

function decodePublicApiErrorCode<Code extends PublicApiErrorCatalogCode>(
  value: unknown,
  allowedCodes: ReadonlySet<Code>,
): Code {
  if (typeof value !== "string" || !allowedCodes.has(value as Code)) {
    throw new TypeError("API error.code is not allowed by this route");
  }
  return value as Code;
}

function requireExactAllowedCodes<Code extends PublicApiErrorCatalogCode>(
  allowedCodes: readonly Code[],
): ReadonlySet<Code> {
  if (!Array.isArray(allowedCodes) || allowedCodes.length === 0) {
    throw new TypeError("allowed API error codes must be a nonempty array");
  }
  const catalog = new Set<PublicApiErrorCatalogCode>(
    Object.values(PublicApiErrorCode),
  );
  const exact = new Set<Code>();
  for (const code of allowedCodes) {
    if (!catalog.has(code)) {
      throw new TypeError("allowed API error codes must come from the public catalog");
    }
    if (exact.has(code)) {
      throw new TypeError("allowed API error codes must not contain duplicates");
    }
    exact.add(code);
  }
  return exact;
}

function decodeRejectedDefinition(value: object): RejectedDefinitionResult {
  requireExactKeys(value, "deployment result", [
    "diagnostics",
    "semanticProfile",
    "source",
    "status",
  ]);
  const diagnosticsValue = readOwn(value, "diagnostics");
  if (!Array.isArray(diagnosticsValue) || diagnosticsValue.length === 0) {
    throw new TypeError("diagnostics must be a nonempty array");
  }
  const first = decodeDiagnostic(diagnosticsValue[0], "diagnostics[0]");
  const remainder = diagnosticsValue.slice(1).map((diagnostic, index) =>
    decodeDiagnostic(diagnostic, `diagnostics[${index + 1}]`)
  );
  return {
    status: DefinitionDeployStatus.Rejected,
    source: decodeExactPublicSourceIdentity(readOwn(value, "source"), "source"),
    semanticProfile: requireNonemptyString(
      readOwn(value, "semanticProfile"),
      "semanticProfile",
    ),
    diagnostics: [first, ...remainder],
  };
}

function decodeDefinitionArray(
  value: unknown,
  label: string,
): ReadonlyArray<DeployedDefinitionVersion> {
  if (!Array.isArray(value)) {
    throw new TypeError(`${label} must be an array`);
  }
  return value.map((definition, index) =>
    decodeDeployedDefinitionVersion(definition, `${label}[${index}]`)
  );
}

function decodeNotices(value: unknown): ReadonlyArray<DeploymentNotice> {
  if (!Array.isArray(value)) {
    throw new TypeError("notices must be an array");
  }
  return value.map((notice: unknown, index) => decodeNotice(notice, `notices[${index}]`));
}

function decodeNotice(value: unknown, label: string): DeploymentNotice {
  requireObject(value, label);
  requireExactKeys(value, label, ["code", "detail", "element"]);
  return {
    code: requireNonemptyString(readOwn(value, "code"), `${label}.code`),
    element: requireNonemptyString(readOwn(value, "element"), `${label}.element`),
    detail: requireNonemptyString(readOwn(value, "detail"), `${label}.detail`),
  };
}

function decodeDiagnostic(value: unknown, label: string): AdmissionDiagnostic {
  requireObject(value, label);
  requireExactKeys(value, "diagnostic", ["code", "element", "evidence"]);
  const element = readOwn(value, "element");
  return {
    code: requireNonemptyString(readOwn(value, "code"), `${label}.code`),
    element: requireNullableNonemptyString(element, `${label}.element`),
    evidence: requireNonemptyString(readOwn(value, "evidence"), `${label}.evidence`),
  };
}
