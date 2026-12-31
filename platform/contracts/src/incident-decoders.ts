import {
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireNonnegativeSafeInteger,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { decodePublicAgedReadings } from "./aged-readings.js";
import { decodeCalledProcess } from "./called-process.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { PublicApiErrorCode } from "./definitions.js";
import type {
  PublicApiErrorCatalogCode,
  PublicApiErrorResponse,
} from "./definitions.js";
import { decodePublicHeldStepId, decodePublicHeldSteps } from "./held-steps.js";
import {
  IncidentActionApiErrorCodes,
  IncidentDetailApiErrorCodes,
  IncidentListApiErrorCodes,
  IncidentSnapshotUnavailableMessage,
} from "./incident-errors.js";
import { decodeListEntry } from "./later-action-mark.js";
import { decodeListedStep } from "./listed-step-texts.js";
import {
  comparePublicIncidents,
} from "./incidents.js";
import type {
  IncidentActionApiResponse,
  IncidentActionRequest,
  IncidentActionResult,
  IncidentDetailApiResponse,
  IncidentListApiResponse,
  PublicCancelIncidentProcessInteraction,
  PublicEffectIncident,
  PublicEffectIncidentId,
  PublicEffectOccurrenceId,
  PublicIncident,
  PublicIncidentSnapshot,
  PublicRetryIncidentInteraction,
} from "./incidents.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import { decodePublicUnreadInstances } from "./unread-instances.js";
import { decodeScriptFailure } from "./script-failures.js";
import { decodePublicUnsupportedIncidents } from "./unsupported-entries.js";
import { decodePublicUntakenSteps } from "./untaken-steps.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

/** Decodes one complete public incident identity. */
export function decodePublicEffectOccurrenceId(
  value: unknown,
  label = "effect occurrence identity",
): PublicEffectOccurrenceId {
  requireObject(value, label);
  requireExactKeys(value, label, ["activation", "elementId", "processInstanceId"]);
  return {
    processInstanceId: requireNonemptyString(
      readOwn(value, "processInstanceId"),
      `${label}.processInstanceId`,
    ),
    elementId: requireNonemptyString(
      readOwn(value, "elementId"),
      `${label}.elementId`,
    ),
    activation: requirePositiveSafeInteger(
      readOwn(value, "activation"),
      `${label}.activation`,
    ),
  };
}

/** Decodes one incident identity. */
export function decodePublicEffectIncidentId(
  value: unknown,
  label = "effect incident identity",
): PublicEffectIncidentId {
  requireObject(value, label);
  requireExactKeys(value, label, ["effectId", "generation"]);
  return {
    effectId: decodePublicEffectOccurrenceId(
      readOwn(value, "effectId"),
      `${label}.effectId`,
    ),
    generation: requirePositiveSafeInteger(readOwn(value, "generation"), `${label}.generation`),
  };
}

/** Decodes one exact effect failure, which has no member for a value. */
export function decodePublicEffectIncident(
  value: unknown,
  label = "effect incident",
): PublicEffectIncident {
  requireObject(value, label);
  const failed = Object.hasOwn(value, "scriptFailure");
  const isScript = failed || Object.hasOwn(value, "script");
  const isCalled = Object.hasOwn(value, "calledProcess");
  requireExactKeys(value, label, [...(isCalled ? ["calledProcess"] : []), "effect", "id", "kind", ...(isScript ? ["script"] : []), ...(failed ? ["scriptFailure"] : [])]);
  if (isScript && readOwn(value, "script") !== true) throw new UndecodableValueError(`${label}.script must be true where it is present`);
  if (readOwn(value, "kind") !== "effectExecutionFailed") {
    throw new UndecodableValueError(`${label}.kind must be effectExecutionFailed`);
  }
  const id = decodePublicEffectIncidentId(readOwn(value, "id"), `${label}.id`);
  const effect = readOwn(value, "effect");
  requireObject(effect, `${label}.effect`);
  requireExactKeys(effect, `${label}.effect`, ["descriptor", "id", "withheldInputs"]);
  const effectId = decodePublicEffectOccurrenceId(
    readOwn(effect, "id"),
    `${label}.effect.id`,
  );
  if (!effectOccurrenceIdsEqual(effectId, id.effectId)) {
    throw new UndecodableValueError(`${label}.effect identity must equal incident identity`);
  }
  const descriptor = readOwn(effect, "descriptor");
  requireObject(descriptor, `${label}.effect.descriptor`);
  requireExactKeys(descriptor, `${label}.effect.descriptor`, ["operation", "protocol"]);
  return {
    kind: "effectExecutionFailed",
    id,
    effect: {
      id: effectId,
      descriptor: {
        protocol: requireNonemptyString(
          readOwn(descriptor, "protocol"),
          `${label}.effect.descriptor.protocol`,
        ),
        operation: requireNonemptyString(
          readOwn(descriptor, "operation"),
          `${label}.effect.descriptor.operation`,
        ),
      },
      withheldInputs: requireNonnegativeSafeInteger(readOwn(effect, "withheldInputs"), `${label}.effect.withheldInputs`),
    },
    ...(isCalled ? { calledProcess: decodeCalledProcess(readOwn(value, "calledProcess"), `${label}.calledProcess`) } : {}),
    ...(isScript ? { script: true } : {}),
    ...(failed ? { scriptFailure: decodeScriptFailure(readOwn(value, "scriptFailure"), `${label}.scriptFailure`) } : {}),
  };
}

/** Decodes Retry, incident-scoped root Cancel, the cancellation of an instance or the release of a held step without constructing an identity. */
export function decodeIncidentActionRequest(
  value: unknown,
  label = "incident action request",
): IncidentActionRequest {
  requireObject(value, label);
  const kind = readOwn(value, "kind");
  switch (kind) {
    case "retryIncident":
      requireExactKeys(value, label, ["incidentId", "kind"]);
      return {
        kind,
        incidentId: decodePublicEffectIncidentId(
          readOwn(value, "incidentId"),
          `${label}.incidentId`,
        ),
      };
    case "cancelIncidentProcess": {
      requireExactKeys(value, label, ["incidentId", "kind", "processInstanceId"]);
      const processInstanceId = requireNonemptyString(
        readOwn(value, "processInstanceId"),
        `${label}.processInstanceId`,
      );
      const incidentId = decodePublicEffectIncidentId(
        readOwn(value, "incidentId"),
        `${label}.incidentId`,
      );
      return { kind, processInstanceId, incidentId };
    }
    case "cancelInstance":
      requireExactKeys(value, label, ["kind", "processInstanceId"]);
      return { kind, processInstanceId: requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`) };
    case "releaseHeldStep":
      requireExactKeys(value, label, ["heldStepId", "kind"]);
      return { kind, heldStepId: decodePublicHeldStepId(readOwn(value, "heldStepId"), `${label}.heldStepId`) };
    default:
      throw new UndecodableValueError(`${label}.kind is not a public incident action`);
  }
}

/** Decodes one current incident and verifies every repeated identity. */
export function decodePublicIncident(
  value: unknown,
  label = "public incident",
): PublicIncident {
  requireObject(value, label);
  requireExactKeys(value, label, [
    "availableInteractions",
    "hostingInstance",
    "incident",
  ]);
  const hostingInstance = decodePublicProcessInstanceIdentity(
    readOwn(value, "hostingInstance"),
    `${label}.hostingInstance`,
  );
  const incident = decodePublicEffectIncident(
    readOwn(value, "incident"),
    `${label}.incident`,
  );
  const availableInteractions = readOwn(value, "availableInteractions");
  if (
    !Array.isArray(availableInteractions) ||
    (availableInteractions.length !== 1 && availableInteractions.length !== 2)
  ) {
    throw new UndecodableValueError(`${label}.availableInteractions must contain Retry and optional Cancel`);
  }
  const retry = decodeRetryInteraction(
    availableInteractions[0],
    `${label}.availableInteractions[0]`,
  );
  requireIncidentIdEqual(retry.incidentId, incident.id, `${label} Retry`);
  if (availableInteractions.length === 1) {
    return { hostingInstance, incident, availableInteractions: [retry] };
  }
  const cancel = decodeCancelInteraction(
    availableInteractions[1],
    `${label}.availableInteractions[1]`,
  );
  requireIncidentIdEqual(cancel.incidentId, incident.id, `${label} Cancel`);
  if (cancel.processInstanceId !== hostingInstance.processInstanceId) {
    throw new UndecodableValueError(
      `${label}.Cancel Process identity must equal the hosting Process identity`,
    );
  }
  return { hostingInstance, incident, availableInteractions: [retry, cancel] };
}

/** Decodes one snapshot and verifies its canonical strict order. */
export function decodePublicIncidentSnapshot(
  value: unknown,
): PublicIncidentSnapshot {
  requireObject(value, "public incident snapshot");
  const hasAged = Object.hasOwn(value, "aged");
  const tellsAsked = Object.hasOwn(value, "everyInstanceAskedSinceEpochMs");
  const omitsIncidents = Object.hasOwn(value, "omittedIncidents");
  const omitsHeldSteps = Object.hasOwn(value, "omittedHeldSteps");
  const lostRecords = Object.hasOwn(value, "lostRecords");
  const lostTaskRecords = Object.hasOwn(value, "lostTaskRecords");
  const hasUnsupported = Object.hasOwn(value, "unsupportedIncidents");
  const hasUnread = Object.hasOwn(value, "unread");
  const hasHeldSteps = Object.hasOwn(value, "heldSteps");
  const hasUntakenSteps = Object.hasOwn(value, "untakenSteps");
  const unsearched = (["lostStepNames", "unsearchedBusinessKeys", "unsearchedStepNames"] as const).filter((mark) => Object.hasOwn(value, mark));
  requireExactKeys(value, "public incident snapshot", [
    ...(hasAged ? ["aged"] : []),
    ...(tellsAsked ? ["everyInstanceAskedSinceEpochMs"] : []),
    ...(hasHeldSteps ? ["heldSteps"] : []),
    "incidents",
    ...(lostRecords ? ["lostRecords"] : []),
    ...(lostTaskRecords ? ["lostTaskRecords"] : []),
    ...(omitsHeldSteps ? ["omittedHeldSteps"] : []),
    ...(omitsIncidents ? ["omittedIncidents"] : []),
    ...(hasUnread ? ["unread"] : []),
    ...unsearched,
    ...(hasUnsupported ? ["unsupportedIncidents"] : []),
    ...(hasUntakenSteps ? ["untakenSteps"] : []),
  ]);
  for (const mark of unsearched) if (readOwn(value, mark) !== true) throw new UndecodableValueError(`public incident snapshot.${mark} must be true where it is present`);
  const incidentsValue = readOwn(value, "incidents");
  if (!Array.isArray(incidentsValue)) {
    throw new UndecodableValueError("public incident snapshot.incidents must be an array");
  }
  const incidents = incidentsValue.map((incident, index) =>
    decodeListedStep(incident, `public incident snapshot.incidents[${index}]`, (entry, label) => decodeListEntry(entry, label, decodePublicIncident),
      ({ hostingInstance, incident: { id } }) => id.effectId.processInstanceId !== hostingInstance.processInstanceId)
  );
  for (let index = 1; index < incidents.length; index += 1) {
    const previous = incidents[index - 1];
    const current = incidents[index];
    if (previous === undefined || current === undefined) {
      throw new UndecodableValueError("public incident snapshot contains an unreachable sparse position");
    }
    if (comparePublicIncidents(previous, current) >= 0) {
      throw new UndecodableValueError(
        "public incident snapshot.incidents must use canonical strict ascending order",
      );
    }
  }
  return {
    incidents,
    ...(omitsIncidents ? { omittedIncidents: requirePositiveSafeInteger(readOwn(value, "omittedIncidents"), "public incident snapshot.omittedIncidents") } : {}),
    ...(omitsHeldSteps ? { omittedHeldSteps: requirePositiveSafeInteger(readOwn(value, "omittedHeldSteps"), "public incident snapshot.omittedHeldSteps") } : {}),
    ...(lostRecords ? { lostRecords: requirePositiveSafeInteger(readOwn(value, "lostRecords"), "public incident snapshot.lostRecords") } : {}),
    ...(lostTaskRecords ? { lostTaskRecords: requirePositiveSafeInteger(readOwn(value, "lostTaskRecords"), "public incident snapshot.lostTaskRecords") } : {}),
    ...(hasAged ? { aged: decodePublicAgedReadings(readOwn(value, "aged"), "public incident snapshot.aged") } : {}),
    ...(tellsAsked
      ? { everyInstanceAskedSinceEpochMs: requireNonnegativeSafeInteger(readOwn(value, "everyInstanceAskedSinceEpochMs"), "public incident snapshot.everyInstanceAskedSinceEpochMs") }
      : {}),
    ...(hasUnsupported
      ? { unsupportedIncidents: decodePublicUnsupportedIncidents(
          readOwn(value, "unsupportedIncidents"),
          "public incident snapshot.unsupportedIncidents",
        ) }
      : {}),
    ...(hasHeldSteps
      ? { heldSteps: decodePublicHeldSteps(readOwn(value, "heldSteps"), "public incident snapshot.heldSteps") }
      : {}),
    ...(hasUntakenSteps
      ? { untakenSteps: decodePublicUntakenSteps(readOwn(value, "untakenSteps"), "public incident snapshot.untakenSteps") }
      : {}),
    ...(hasUnread
      ? { unread: decodePublicUnreadInstances(readOwn(value, "unread"), "public incident snapshot.unread") }
      : {}),
    ...Object.fromEntries(unsearched.map((mark) => [mark, true as const])),
  };
}

export function decodeIncidentActionResult(value: unknown): IncidentActionResult {
  requireObject(value, "incident action result");
  const state = readOwn(value, "state");
  switch (state) {
    case "committed":
    case "indeterminate":
    case "outcomeUnknown":
      requireExactKeys(value, "incident action result", [
        "actionId",
        "interaction",
        "state",
      ]);
      return {
        state,
        actionId: requireNonemptyString(
          readOwn(value, "actionId"),
          "incident action result.actionId",
        ),
        interaction: decodeIncidentActionRequest(
          readOwn(value, "interaction"),
          "incident action result.interaction",
        ),
      };
    case "rejected": {
      requireExactKeys(value, "incident action result", [
        "actionId",
        "engineResult",
        "interaction",
        "state",
      ]);
      const interaction = decodeIncidentActionRequest(
        readOwn(value, "interaction"),
        "incident action result.interaction",
      );
      const engineResult = decodeRejectedEngineResult(readOwn(value, "engineResult"));
      if (!isEngineResultOf(engineResult.kind, interaction.kind)) {
        throw new UndecodableValueError("incident action engine result.kind tells of something the action does not name");
      }
      return {
        state,
        actionId: requireNonemptyString(
          readOwn(value, "actionId"),
          "incident action result.actionId",
        ),
        interaction,
        engineResult,
      };
    }
    default:
      throw new UndecodableValueError("incident action result.state is not public");
  }
}

export function decodeIncidentListApiResponse(
  value: unknown,
): IncidentListApiResponse {
  return hasError(value)
    ? decodeIncidentError(value, IncidentListApiErrorCodes)
    : decodePublicIncidentSnapshot(value);
}

export function decodeIncidentDetailApiResponse(
  value: unknown,
): IncidentDetailApiResponse {
  return hasError(value)
    ? decodeIncidentError(value, IncidentDetailApiErrorCodes)
    : decodePublicIncident(value);
}

export function decodeIncidentActionApiResponse(
  value: unknown,
): IncidentActionApiResponse {
  return hasError(value)
    ? decodeIncidentError(value, IncidentActionApiErrorCodes)
    : decodeIncidentActionResult(value);
}

function decodeRetryInteraction(
  value: unknown,
  label: string,
): PublicRetryIncidentInteraction {
  const interaction = decodeIncidentActionRequest(value, label);
  if (interaction.kind !== "retryIncident") {
    throw new UndecodableValueError(`${label} must be Retry`);
  }
  return interaction;
}

function decodeCancelInteraction(
  value: unknown,
  label: string,
): PublicCancelIncidentProcessInteraction {
  const interaction = decodeIncidentActionRequest(value, label);
  if (interaction.kind !== "cancelIncidentProcess") {
    throw new UndecodableValueError(`${label} must be Cancel`);
  }
  return interaction;
}

type RejectedEngineResult = Extract<IncidentActionResult, { state: "rejected" }>["engineResult"];

/** Whether a refusal of `result` can end an action of `action`: only a release names a hold, and only a cancellation can be too large. */
export function isEngineResultOf(result: RejectedEngineResult["kind"], action: IncidentActionRequest["kind"]): boolean {
  switch (result) {
    case "heldStepOver":
      return action === "releaseHeldStep";
    case "tooManyOpenSteps":
      return action === "cancelInstance";
    case "semantic":
    case "processClosed":
    case "processStopped":
      return true;
  }
}

function decodeRejectedEngineResult(
  value: unknown,
): RejectedEngineResult {
  requireObject(value, "incident action engine result");
  const kind = readOwn(value, "kind");
  switch (kind) {
    case "semantic": {
      requireExactKeys(value, "incident action engine result", ["kind", "outcome"]);
      const outcome = readOwn(value, "outcome");
      switch (outcome) {
        case "rolledBack":
        case "rejected":
        case "semanticFailure":
        case "unsupported":
          return { kind, outcome };
        default:
          throw new UndecodableValueError("incident action engine result.outcome is not public");
      }
    }
    case "processClosed": {
      requireExactKeys(value, "incident action engine result", ["kind", "status"]);
      const status = readOwn(value, "status");
      switch (status) {
        case "completed":
        case "cancelled":
        case "failed":
        case "terminated":
          return { kind, status };
        default:
          throw new UndecodableValueError("incident action engine result.status is not terminal");
      }
    }
    case "processStopped":
    case "heldStepOver":
    case "tooManyOpenSteps":
      requireExactKeys(value, "incident action engine result", ["kind"]);
      return { kind };
    default:
      throw new UndecodableValueError("incident action engine result.kind is not public");
  }
}

function hasError(value: unknown): boolean {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error");
}

function decodeIncidentError<Code extends PublicApiErrorCatalogCode>(
  value: unknown,
  allowedCodes: readonly Code[],
): PublicApiErrorResponse<Code> {
  const decoded = decodePublicApiErrorResponse(value, allowedCodes);
  if (
    decoded.error.code === PublicApiErrorCode.IncidentSnapshotUnavailable &&
    decoded.error.message !== IncidentSnapshotUnavailableMessage
  ) {
    throw new UndecodableValueError(
      "incidentSnapshotUnavailable must use its canonical message",
    );
  }
  return decoded;
}

function requireIncidentIdEqual(
  actual: PublicEffectIncidentId,
  expected: PublicEffectIncidentId,
  label: string,
): void {
  if (
    actual.generation !== expected.generation ||
    !effectOccurrenceIdsEqual(actual.effectId, expected.effectId)
  ) {
    throw new UndecodableValueError(`${label} incident identity must equal the published incident`);
  }
}

function effectOccurrenceIdsEqual(
  left: PublicEffectOccurrenceId,
  right: PublicEffectOccurrenceId,
): boolean {
  return left.processInstanceId === right.processInstanceId &&
    left.elementId === right.elementId &&
    left.activation === right.activation;
}
