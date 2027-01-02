import {
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import {
  decodePublicApiErrorResponse,
} from "./definition-decoders.js";
import { PublicApiErrorCode } from "./definitions.js";
import { FormValidationIssueCode } from "./work-form-contracts.js";
import {
  structuredWorkCompletionRequestSchemaVersion,
} from "./work-completion-contracts.js";
import { decodeRequestWithoutEntries } from "./work-completion-without-form.js";
import { decodePublicFormValue, decodeValueVersions } from "./work-task-form-decoders.js";
import {
  decodePublicWorkTaskId,
  requireMetadataIdentity,
  requireWireString,
} from "./work-task-snapshot-decoders.js";
import { CompletionRefusalReason } from "./work-tasks.js";
import type { WirePosition } from "./strict-json.js";
import type {
  LegacyWorkCompletionRequest,
  StructuredWorkCompletionRequestV1,
} from "./work-completion-contracts.js";
import type {
  WorkCompletionRequest,
  WorkCompletionResult,
  WorkApiErrorResponse,
} from "./work-tasks.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

const ordinaryWorkErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.UnsupportedMediaType,
  PublicApiErrorCode.PayloadTooLarge,
  PublicApiErrorCode.NotFound,
  PublicApiErrorCode.InternalFailure,
  PublicApiErrorCode.Conflict,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.FormValueIncompatible,
  PublicApiErrorCode.WorkSnapshotUnavailable,
  PublicApiErrorCode.OperatorNeeded,
  PublicApiErrorCode.CompletionUnderway,
  PublicApiErrorCode.InstanceDeleted,
] as const;

const formValidationIssueCodes = new Set<string>(
  Object.values(FormValidationIssueCode),
);

/** A structured completion's `fields` hold each submitted value untagged, an Integer included. */
export const workCompletionRequestSignedPositions: readonly WirePosition[] = [["fields", null]];

/** Decodes the closed legacy/structured completion union without widening the M3 arm. */
export function decodeWorkCompletionRequest(value: unknown): WorkCompletionRequest {
  requireObject(value, "Work completion request");
  if (Object.hasOwn(value, "schemaVersion")) {
    return decodeStructuredWorkCompletionRequest(value);
  }
  const withoutEntries = decodeRequestWithoutEntries(value);
  if (withoutEntries !== null) return withoutEntries;
  requireExactKeys(value, "Work completion request", [
    "expectedClaimGeneration",
    "submittedValues",
    "taskId",
    ...shownVersionsKey(value),
  ]);
  const submittedValues = readOwn(value, "submittedValues");
  if (!Array.isArray(submittedValues) || submittedValues.length !== 1) {
    throw new UndecodableValueError("Work completion request.submittedValues must contain exactly one value");
  }
  const submitted = submittedValues[0];
  requireObject(submitted, "Work completion request.submittedValues[0]");
  requireExactKeys(submitted, "Work completion request.submittedValues[0]", ["key", "value"]);
  const decodedValue = decodeLegacySubmittedValue(readOwn(submitted, "value"));
  return {
    taskId: decodePublicWorkTaskId(readOwn(value, "taskId"), "Work completion request.taskId"),
    expectedClaimGeneration: requirePositiveSafeInteger(
      readOwn(value, "expectedClaimGeneration"),
      "Work completion request.expectedClaimGeneration",
    ),
    submittedValues: [{
      key: requireMetadataIdentity(
        readOwn(submitted, "key"),
        "Work completion request.submittedValues[0].key",
      ),
      value: decodedValue,
    }],
    ...(Object.hasOwn(value, "shownVersions")
      ? { shownVersions: [decodeValueVersions(readOwn(value, "shownVersions"), 1, "Work completion request.shownVersions")[0]!] as const }
      : {}),
  };
}

function decodeLegacySubmittedValue(value: unknown): LegacyWorkCompletionRequest["submittedValues"][0]["value"] {
  const label = "Work completion request.submittedValues[0].value";
  requireObject(value, label);
  if (readOwn(value, "kind") === "kept") {
    requireExactKeys(value, label, ["kind"]);
    return { kind: "kept" };
  }
  const decoded = decodePublicFormValue(value, label);
  if (decoded.kind !== "string" && decoded.kind !== "boolean" && decoded.kind !== "null") {
    throw new UndecodableValueError("Work completion request value must be a string or Boolean submission, null or kept");
  }
  return decoded;
}

export function decodeWorkCompletionResult(value: unknown): WorkCompletionResult {
  requireObject(value, "Work completion result");
  const state = readOwn(value, "state");
  switch (state) {
    case "committed":
    case "indeterminate":
      requireExactKeys(value, "Work completion result", ["actionId", "state", "taskId"]);
      return {
        state,
        actionId: requireNonemptyString(readOwn(value, "actionId"), "Work completion result.actionId"),
        taskId: decodePublicWorkTaskId(readOwn(value, "taskId"), "Work completion result.taskId"),
      };
    case "rejected":
      requireExactKeys(value, "Work completion result", [
        "actionId",
        "engineResult",
        "state",
        "taskId",
      ]);
      return {
        state,
        actionId: requireNonemptyString(readOwn(value, "actionId"), "Work completion result.actionId"),
        taskId: decodePublicWorkTaskId(readOwn(value, "taskId"), "Work completion result.taskId"),
        engineResult: decodeRejectedEngineResult(readOwn(value, "engineResult")),
      };
    default:
      throw new UndecodableValueError("Work completion result.state is not a public completion state");
  }
}

/** Decodes the Work-specific validation envelope without widening generic errors. */
export function decodeWorkApiErrorResponse(value: unknown): WorkApiErrorResponse {
  requireObject(value, "Work API error response");
  requireExactKeys(value, "Work API error response", ["error"]);
  const error = readOwn(value, "error");
  requireObject(error, "Work API error");
  if (readOwn(error, "code") !== PublicApiErrorCode.FormValidationFailed) {
    return decodePublicApiErrorResponse(value, ordinaryWorkErrorCodes);
  }
  requireExactKeys(error, "Work form validation error", ["code", "issues", "message"]);
  const issuesValue = readOwn(error, "issues");
  if (!Array.isArray(issuesValue) || issuesValue.length === 0) {
    throw new UndecodableValueError("Work form validation error.issues must be nonempty");
  }
  const issues = issuesValue.map((issueValue, index) => {
    const label = `Work form validation error.issues[${index}]`;
    requireObject(issueValue, label);
    const code = decodeFormValidationIssueCode(readOwn(issueValue, "code"), label);
    const isTooLarge = code === FormValidationIssueCode.ComputedPatchTooLarge;
    requireExactKeys(issueValue, label, isTooLarge ? ["code", "excessCharacters", "target"] : ["code", "target"]);
    const target = decodeValidationTarget(readOwn(issueValue, "target"), `${label}.target`);
    requireIssueTarget(code, target, label);
    return {
      code,
      target,
      ...(isTooLarge ? { excessCharacters: requirePositiveSafeInteger(readOwn(issueValue, "excessCharacters"), `${label}.excessCharacters`) } : {}),
    };
  });
  const [first, ...rest] = issues;
  if (first === undefined) throw new UndecodableValueError("Work form validation issues are unreachable empty");
  return {
    error: {
      code: PublicApiErrorCode.FormValidationFailed,
      message: requireNonemptyString(readOwn(error, "message"), "Work form validation error.message"),
      issues: [first, ...rest],
    },
  };
}

function decodeFormValidationIssueCode(
  value: unknown,
  label: string,
): typeof FormValidationIssueCode[keyof typeof FormValidationIssueCode] {
  if (typeof value !== "string" || !formValidationIssueCodes.has(value)) {
    throw new UndecodableValueError(`${label}.code is unsupported`);
  }
  switch (value) {
    case FormValidationIssueCode.UnknownResolutionAction:
    case FormValidationIssueCode.UnknownField:
    case FormValidationIssueCode.HiddenField:
    case FormValidationIssueCode.RequiredFieldMissing:
    case FormValidationIssueCode.RequiredFieldNull:
    case FormValidationIssueCode.CurrentValueChanged:
    case FormValidationIssueCode.WrongValueKind:
    case FormValidationIssueCode.ValueOutOfRange:
    case FormValidationIssueCode.InvalidCalendarDate:
    case FormValidationIssueCode.InvalidOption:
    case FormValidationIssueCode.DuplicateSelection:
    case FormValidationIssueCode.ValueTooLarge:
    case FormValidationIssueCode.ComputedPatchTooLarge:
      return value;
  }
  throw new UndecodableValueError(`${label}.code is unsupported`);
}

function decodeStructuredWorkCompletionRequest(
  value: object,
): StructuredWorkCompletionRequestV1 {
  requireExactKeys(value, "Structured Work completion request", [
    "expectedClaimGeneration",
    "fields",
    "resolutionActionId",
    "schemaVersion",
    "taskId",
    ...shownVersionsKey(value),
  ]);
  if (readOwn(value, "schemaVersion") !== structuredWorkCompletionRequestSchemaVersion) {
    throw new UndecodableValueError("Structured Work completion request.schemaVersion is unsupported");
  }
  const fields = readOwn(value, "fields");
  requireObject(fields, "Structured Work completion request.fields");
  const detachedFields: Record<string, unknown> = {};
  for (const key of Reflect.ownKeys(fields)) {
    if (typeof key !== "string") {
      throw new UndecodableValueError("Structured Work completion request.fields keys must be strings");
    }
    requireWireString(key, "Structured Work completion request field key", false);
    Object.defineProperty(detachedFields, key, {
      configurable: false,
      enumerable: true,
      value: Reflect.get(fields, key),
      writable: false,
    });
  }
  return {
    schemaVersion: structuredWorkCompletionRequestSchemaVersion,
    taskId: decodePublicWorkTaskId(
      readOwn(value, "taskId"),
      "Structured Work completion request.taskId",
    ),
    expectedClaimGeneration: requirePositiveSafeInteger(
      readOwn(value, "expectedClaimGeneration"),
      "Structured Work completion request.expectedClaimGeneration",
    ),
    resolutionActionId: requireWireString(
      readOwn(value, "resolutionActionId"),
      "Structured Work completion request.resolutionActionId",
      false,
    ),
    fields: detachedFields,
    ...(Object.hasOwn(value, "shownVersions")
      ? { shownVersions: decodeValueVersions(readOwn(value, "shownVersions"), null, "Structured Work completion request.shownVersions") }
      : {}),
  };
}

function shownVersionsKey(value: object): readonly string[] {
  return Object.hasOwn(value, "shownVersions") ? ["shownVersions"] : [];
}

function decodeRejectedEngineResult(
  value: unknown,
): Extract<WorkCompletionResult, { state: "rejected" }>["engineResult"] {
  requireObject(value, "Work completion result.engineResult");
  const kind = readOwn(value, "kind");
  switch (kind) {
    case "processClosed":
      requireExactKeys(value, "Work completion result.engineResult", ["kind"]);
      return { kind };
    case "notTaken": {
      if (!Object.hasOwn(value, "waitsForService")) {
        requireExactKeys(value, "Work completion result.engineResult", ["kind"]);
        return { kind };
      }
      requireExactKeys(value, "Work completion result.engineResult", ["kind", "waitsForService"]);
      if (readOwn(value, "waitsForService") !== true) throw new UndecodableValueError("Work completion result.engineResult.waitsForService is true or absent");
      return { kind, waitsForService: true };
    }
    case "semantic": {
      const isExplained = Object.hasOwn(value, "reason");
      const isNamed = Object.hasOwn(value, "names");
      requireExactKeys(value, "Work completion result.engineResult", ["kind", "outcome", ...(isExplained ? ["reason"] : []), ...(isNamed ? ["names"] : [])]);
      const outcome = readOwn(value, "outcome");
      switch (outcome) {
        case "rolledBack":
        case "rejected":
        case "semanticFailure":
        case "unsupported":
          return {
            kind, outcome, ...(isExplained ? { reason: decodeRefusalReason(readOwn(value, "reason")) } : {}),
            ...(isNamed ? { names: decodeMissingNames(readOwn(value, "names"), readOwn(value, "reason")) } : {}),
          };
        default:
          throw new UndecodableValueError("Work completion result.engineResult.outcome is not public");
      }
    }
    default:
      throw new UndecodableValueError("Work completion result.engineResult.kind is not public");
  }
}

function decodeMissingNames(value: unknown, reason: unknown): string[] {
  const label = "Work completion result.engineResult.names";
  if (reason !== CompletionRefusalReason.EntriesExpected || !Array.isArray(value) || value.length === 0) throw new UndecodableValueError(`${label} must name the missing values of ${CompletionRefusalReason.EntriesExpected}`);
  return value.map((name, index) => requireWireString(name, `${label}[${String(index)}]`, false));
}

function decodeRefusalReason(value: unknown): CompletionRefusalReason {
  const reason = Object.values(CompletionRefusalReason).find((known) => known === value);
  if (reason === undefined) throw new UndecodableValueError("Work completion result.engineResult.reason is not public");
  return reason;
}

function decodeValidationTarget(value: unknown, label: string) {
  requireObject(value, label);
  const kind = readOwn(value, "kind");
  switch (kind) {
    case "field":
      requireExactKeys(value, label, ["key", "kind"]);
      return {
        kind,
        key: requireWireString(readOwn(value, "key"), `${label}.key`, false),
      } as const;
    case "resolutionAction":
    case "form":
      requireExactKeys(value, label, ["kind"]);
      return { kind };
    default:
      throw new UndecodableValueError(`${label}.kind is unsupported`);
  }
}

function requireIssueTarget(
  code: typeof FormValidationIssueCode[keyof typeof FormValidationIssueCode],
  target: ReturnType<typeof decodeValidationTarget>,
  label: string,
): void {
  switch (code) {
    case FormValidationIssueCode.UnknownResolutionAction:
      if (target.kind === "resolutionAction") return;
      break;
    case FormValidationIssueCode.ComputedPatchTooLarge:
      if (target.kind === "form") return;
      break;
    case FormValidationIssueCode.UnknownField:
    case FormValidationIssueCode.HiddenField:
    case FormValidationIssueCode.RequiredFieldMissing:
    case FormValidationIssueCode.RequiredFieldNull:
    case FormValidationIssueCode.CurrentValueChanged:
    case FormValidationIssueCode.WrongValueKind:
    case FormValidationIssueCode.ValueOutOfRange:
    case FormValidationIssueCode.InvalidCalendarDate:
    case FormValidationIssueCode.InvalidOption:
    case FormValidationIssueCode.DuplicateSelection:
    case FormValidationIssueCode.ValueTooLarge:
      if (target.kind === "field") return;
      break;
  }
  throw new UndecodableValueError(`${label}.target does not match its issue code`);
}
