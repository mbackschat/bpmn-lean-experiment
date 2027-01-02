import {
  UndecodableValueError,
  decodeCalledProcess,
  decodeHeldSteps,
  decodePublicHeldStepId,
  decodeScriptFailure,
  decodeUnsupportedEntries,
  decodeUnsupportedIncident,
  decodeUntakenStepsReading,
  decodeWaitingStepsReading,
  readAlone,
  unknownUntakenSteps,
  waitingStepsNotKnown,
  incidentAuditSubjectColumns,
  incidentAuditSubjectKeys,
  isEngineResultOf,
} from "@bpmn-lean/platform-contracts";
import type { IncidentAuditSubject, InstanceWaitingSteps, PublicProcessInstanceIdentity, StepNoticeFailure } from "@bpmn-lean/platform-contracts";

import type {
  BoundIncident,
  BoundIncidentAction,
  ConfirmedProcessOperationsPublication,
  EffectIncident,
  IncidentActionBinding,
  IncidentActionRequest,
  IncidentActionResult,
  IncidentAuditEvent,
  IncidentId,
  IncidentObservationResult,
  IncidentPublishedOperations,
  OperateProcessObservation,
  StoredIncidentAction,
} from "./incident-contracts.js";
import type { StoredBusinessKey } from "./business-keys.js";
import {
  decodeStoredProcessInstanceIdentity,
  encodeProcessInstanceIdentity,
} from "./process-instance-values.js";

const canonicalTimestamp = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{3}Z$/u;

export function snapshotConfirmedPublication(
  value: ConfirmedProcessOperationsPublication,
): ConfirmedProcessOperationsPublication {
  if (!isRecord(value) || !hasOnlyKeys(value, ["instance", "locator"])) {
    throw new TypeError("confirmed Process publication must be exact");
  }
  const instance = decodeStoredProcessInstanceIdentity(
    encodeProcessInstanceIdentity(value.instance),
  );
  return {
    instance,
    locator: requireNonemptyString(value.locator, "locator"),
  };
}

/** The key of the started instance in the form in which it is stored, for none an empty list. */
export function startedBusinessKey(instance: PublicProcessInstanceIdentity, businessKey: string | undefined): readonly StoredBusinessKey[] {
  if (businessKey === undefined) return [];
  const { processInstanceId } = instance;
  return [{
    hostingProcessInstanceId: processInstanceId, processInstanceId, processId: instance.definition.processId,
    businessKey: requireNonemptyString(businessKey, "businessKey"),
  }];
}

type ObservedIncidents = Extract<IncidentObservationResult, Readonly<{ status: "observed" }>>;

export function snapshotObservationResult(
  value: unknown,
  hostingProcessInstanceId: string,
): IncidentObservationResult {
  if (!isRecord(value) || typeof value.status !== "string") {
    throw new TypeError("incident observation is malformed");
  }
  switch (value.status) {
    case "closed":
    case "unknown":
    case "unavailable":
      if (!hasOnlyKeys(value, ["status"])) {
        throw new TypeError("incident observation is malformed");
      }
      return { status: value.status };
    case "unreadable":
      return { status: value.status, cause: value.cause };
    case "observed": {
      const waits = Object.hasOwn(value, "waitingSteps");
      const failedBefore = Object.hasOwn(value, "stepsFailure");
      if (!hasOnlyKeys(value, ["status", "incidents", "unsupportedIncidents", "heldSteps", "untakenSteps", ...(waits ? ["waitingSteps"] : []), ...(failedBefore ? ["stepsFailure"] : [])]) ||
        !Array.isArray(value.incidents)) {
        throw new TypeError("incident observation is malformed");
      }
      const incidents = value.incidents.map((candidate) =>
        snapshotPublishedOperations(candidate, hostingProcessInstanceId)
      );
      for (let index = 1; index < incidents.length; index += 1) {
        if (compareIncidentIds(incidents[index - 1]!.incident.id, incidents[index]!.incident.id) >= 0) {
          throw new TypeError("incident observation is not canonically ordered");
        }
      }
      return {
        status: "observed",
        incidents,
        unsupportedIncidents: decodeUnsupportedEntries(
          value.unsupportedIncidents,
          "unsupportedIncidents",
          decodeUnsupportedIncident,
        ),
        heldSteps: decodeHeldSteps(value.heldSteps, "heldSteps"),
        ...stepNotices(value),
      };
    }
    default:
      throw new TypeError("incident observation has an unsupported status");
  }
}

/**
 * The untaken and the waiting steps of an answer, each read by itself: they only tell of steps, so what is wrong with them leaves
 * the instance's incidents and held steps as they are, and everything that can be done with them.
 */
function stepNotices(value: Record<string, unknown>): Pick<ObservedIncidents, "untakenSteps" | "waitingSteps" | "stepsFailure"> {
  let stepsFailure = value.stepsFailure as StepNoticeFailure | undefined;
  const failed = (failure: StepNoticeFailure): void => { stepsFailure ??= failure; };
  const untakenSteps = readAlone(() => decodeUntakenStepsReading(value.untakenSteps, "untakenSteps"), unknownUntakenSteps, failed);
  const waiting = !Object.hasOwn(value, "waitingSteps") ? {} : {
    waitingSteps: value.waitingSteps === waitingStepsNotKnown
      ? waitingStepsNotKnown
      : readAlone<InstanceWaitingSteps>(() => decodeWaitingStepsReading(value.waitingSteps, "waitingSteps"), waitingStepsNotKnown, failed),
  };
  return { untakenSteps, ...waiting, ...(stepsFailure === undefined ? {} : { stepsFailure }) };
}

export function snapshotIncidentActionRequest(value: unknown): IncidentActionRequest {
  if (!isRecord(value) || typeof value.kind !== "string") {
    throw new TypeError("incident interaction is malformed");
  }
  switch (value.kind) {
    case "retryIncident":
      if (!hasOnlyKeys(value, ["kind", "incidentId"])) {
        throw new TypeError("Retry interaction is malformed");
      }
      return { kind: "retryIncident", incidentId: snapshotIncidentId(value.incidentId) };
    case "cancelIncidentProcess":
      if (!hasOnlyKeys(value, ["kind", "processInstanceId", "incidentId"])) {
        throw new TypeError("Cancel interaction is malformed");
      }
      return {
        kind: "cancelIncidentProcess",
        processInstanceId: requireNonemptyString(value.processInstanceId, "processInstanceId"),
        incidentId: snapshotIncidentId(value.incidentId),
      };
    case "cancelInstance":
      if (!hasOnlyKeys(value, ["kind", "processInstanceId"])) {
        throw new TypeError("cancellation of an instance is malformed");
      }
      return { kind: "cancelInstance", processInstanceId: requireNonemptyString(value.processInstanceId, "processInstanceId") };
    case "releaseHeldStep":
      if (!hasOnlyKeys(value, ["kind", "heldStepId"])) {
        throw new TypeError("release of a held step is malformed");
      }
      return { kind: "releaseHeldStep", heldStepId: decodePublicHeldStepId(value.heldStepId) };
    default:
      throw new TypeError("incident interaction has an unsupported kind");
  }
}

export function snapshotActionBinding(value: IncidentActionBinding): IncidentActionBinding {
  if (!isRecord(value)) throw new TypeError("incident action binding must be exact");
  const { incident: incidentValue }: Readonly<Record<string, unknown>> = value;
  const interaction = snapshotIncidentActionRequest(value.interaction);
  const incidentKey = interaction.kind === "releaseHeldStep" || interaction.kind === "cancelInstance" ? [] : ["incident"];
  if (!hasOnlyKeys(value, ["actionId", "actorId", "hostingInstance", "locator", ...incidentKey, "interaction"])) {
    throw new TypeError("incident action binding must be exact");
  }
  const publication = snapshotConfirmedPublication({
    instance: value.hostingInstance,
    locator: value.locator,
  });
  const bound = {
    actionId: requireNonemptyString(value.actionId, "actionId"),
    actorId: requireNonemptyString(value.actorId, "actorId"),
    hostingInstance: publication.instance,
    locator: publication.locator,
  };
  if (interaction.kind === "releaseHeldStep") return { ...bound, interaction };
  if (interaction.kind === "cancelInstance") {
    if (interaction.processInstanceId !== bound.hostingInstance.processInstanceId) {
      throw new TypeError("the cancellation of an instance names another instance than its hosting one");
    }
    return { ...bound, interaction };
  }
  const incident = snapshotBoundIncident(incidentValue);
  requireInteractionMatches(interaction, incident.id, publication.instance.processInstanceId);
  return { ...bound, incident, interaction };
}

/** What an action is about, as its audit names it. */
export function auditSubject({ interaction }: IncidentActionBinding): IncidentAuditSubject {
  switch (interaction.kind) {
    case "retryIncident":
    case "cancelIncidentProcess":
      return { incidentId: interaction.incidentId, actionKind: interaction.kind };
    case "releaseHeldStep":
      return { heldStepId: interaction.heldStepId, actionKind: interaction.kind };
    case "cancelInstance":
      return { actionKind: interaction.kind };
  }
}

export function requireAuditMatches(
  event: IncidentAuditEvent,
  binding: IncidentActionBinding,
  outcome: IncidentAuditEvent["outcome"],
): void {
  const expected = snapshotAuditEvent({
    eventId: event.eventId,
    recordedAt: event.recordedAt,
    actorId: binding.actorId,
    hostingProcessInstanceId: binding.hostingInstance.processInstanceId,
    ...auditSubject(binding),
    actionId: binding.actionId,
    outcome,
  });
  if (!sameJson(snapshotAuditEvent(event), expected)) {
    throw new TypeError("incident audit event does not match its action transition");
  }
}

export function snapshotActionResult(value: IncidentActionResult): IncidentActionResult {
  if (!isRecord(value) || typeof value.state !== "string") {
    throw new TypeError("incident action result is malformed");
  }
  const common = {
    actionId: requireNonemptyString(value.actionId, "actionId"),
    interaction: snapshotIncidentActionRequest(value.interaction),
  };
  switch (value.state) {
    case "committed":
    case "indeterminate":
    case "outcomeUnknown":
      if (!hasOnlyKeys(value, ["state", "actionId", "interaction"])) {
        throw new TypeError("incident action result is malformed");
      }
      return { state: value.state, ...common };
    case "rejected": {
      if (!hasOnlyKeys(value, ["state", "actionId", "interaction", "engineResult"]) ||
          !isRecord(value.engineResult) || typeof value.engineResult.kind !== "string") {
        throw new TypeError("incident action rejection is malformed");
      }
      const engineResult = snapshotRejectedEngineResult(value.engineResult);
      if (!isEngineResultOf(engineResult.kind, common.interaction.kind)) {
        throw new TypeError("incident action rejection tells of something the action does not name");
      }
      return { state: "rejected", ...common, engineResult };
    }
    default:
      throw new TypeError("incident action result has unsupported state");
  }
}

export function snapshotAuditEvent(value: IncidentAuditEvent): IncidentAuditEvent {
  if (!isRecord(value) || !hasOnlyKeys(value, [
    "eventId",
    "actorId",
    "recordedAt",
    "hostingProcessInstanceId",
    ...incidentAuditSubjectKeys(requireActionKind(value.actionKind)),
    "actionId",
    "actionKind",
    "outcome",
  ])) {
    throw new TypeError("incident audit event must be exact");
  }
  const named: Readonly<Record<string, unknown>> = value;
  const recorded = {
    eventId: requireNonemptyString(value.eventId, "eventId"),
    actorId: requireNonemptyString(value.actorId, "actorId"),
    recordedAt: requireCanonicalTimestamp(value.recordedAt),
    hostingProcessInstanceId: requireNonemptyString(
      value.hostingProcessInstanceId,
      "hostingProcessInstanceId",
    ),
  };
  const actionId = requireNonemptyString(value.actionId, "actionId");
  const actionKind = requireActionKind(value.actionKind);
  const outcome = requireAuditOutcome(value.outcome);
  if (actionKind === "cancelInstance") return { ...recorded, actionId, actionKind, outcome };
  // The step may stand in an instance the hosting one called, so its occurrence names that instance.
  if (actionKind === "releaseHeldStep") {
    return { ...recorded, heldStepId: decodePublicHeldStepId(named.heldStepId), actionId, actionKind, outcome };
  }
  const incidentId = snapshotIncidentId(named.incidentId);
  return { ...recorded, incidentId, actionId, actionKind, outcome };
}

export function decodeStoredAction(
  bindingJson: unknown,
  state: unknown,
  resultJson: unknown,
): StoredIncidentAction {
  const encodedBinding = requireNonemptyString(bindingJson, "binding_json");
  const binding = snapshotActionBinding(JSON.parse(encodedBinding));
  if (JSON.stringify(binding) !== encodedBinding) {
    throw new TypeError("stored action binding is not canonical JSON");
  }
  const exactState = requireActionState(state);
  const encodedResult = resultJson === null
    ? null
    : requireNonemptyString(resultJson, "result_json");
  const result = encodedResult === null
    ? null
    : snapshotActionResult(JSON.parse(encodedResult));
  if (result !== null && JSON.stringify(result) !== encodedResult) {
    throw new TypeError("stored action result is not canonical JSON");
  }
  if ((result?.state ?? null) !== (exactState === "reserved" || exactState === "submitting" ? null : exactState)) {
    throw new TypeError("stored action state and result disagree");
  }
  if (result !== null && (
    result.actionId !== binding.actionId ||
    !sameJson(result.interaction, binding.interaction)
  )) {
    throw new TypeError("stored action result and binding disagree");
  }
  return { binding, state: exactState, result };
}

/**
 * Whether an action of `kind` is declined while a cancellation of its instance has no final result (owner's decision of 2 January 2027): who
 * cancels wants the work to stop. A cancellation is never held back.
 */
export function waitsForCancel(kind: IncidentActionBinding["interaction"]["kind"]): boolean {
  switch (kind) {
    case "retryIncident":
    case "releaseHeldStep":
      return true;
    case "cancelIncidentProcess":
    case "cancelInstance":
      return false;
  }
}

/** The columns that name what an action is about, which are those of its audit. */
export function subjectColumns(binding: IncidentActionBinding) {
  return incidentAuditSubjectColumns(auditSubject(binding));
}

/**
 * Requires the identity columns a stored action was read with to be those of its binding. The stores select and constrain
 * actions by the columns and submit by the binding, so an action of which the two disagree is damaged.
 */
export function requireActionColumns(
  binding: IncidentActionBinding,
  stored: Readonly<Record<
    | "action_id"
    | "actor_id"
    | "hosting_process_instance_id"
    | "action_kind"
    | keyof ReturnType<typeof subjectColumns>,
    unknown
  >>,
): void {
  const subject = subjectColumns(binding);
  const columns = Object.keys(subject) as (keyof typeof subject)[];
  if (
    stored.action_id !== binding.actionId ||
    stored.actor_id !== binding.actorId ||
    stored.hosting_process_instance_id !== binding.hostingInstance.processInstanceId ||
    columns.some((column) => stored[column] !== subject[column]) ||
    stored.action_kind !== binding.interaction.kind
  ) {
    throw new TypeError("stored incident-action columns disagree");
  }
}

/**
 * What an answer does to the action it is for. Two servers may send one action, so an answer can meet the end another
 * sender recorded, or its uncertainty. A success tells what happened whoever recorded the uncertainty first; a refusal
 * then does not, as the other submission may have committed; and an answer that knows less never undoes one that knows.
 */
export function outcomeEffect(action: StoredIncidentAction, result: IncidentActionResult): "record" | "retain" | "contradict" {
  switch (action.state) {
    case "submitting":
      return "record";
    case "indeterminate":
      return result.state === "committed" ? "record" : "retain";
    case "committed":
    case "rejected":
    case "outcomeUnknown":
      return result.state === "indeterminate" || result.state === "outcomeUnknown" || sameJson(action.result, result)
        ? "retain"
        : "contradict";
    case "reserved":
      return "contradict";
  }
}

export function requireObservation(value: unknown): OperateProcessObservation {
  if (value === "active" || value === "closed" || value === "indeterminate") return value;
  throw new UndecodableValueError("Process observation is invalid");
}

export function compareCanonicalStrings(left: string, right: string): number {
  const leftPoints = Array.from(left, (character) => character.codePointAt(0)!);
  const rightPoints = Array.from(right, (character) => character.codePointAt(0)!);
  const length = Math.min(leftPoints.length, rightPoints.length);
  for (let index = 0; index < length; index += 1) {
    const difference = leftPoints[index]! - rightPoints[index]!;
    if (difference !== 0) return difference < 0 ? -1 : 1;
  }
  return leftPoints.length === rightPoints.length
    ? 0
    : leftPoints.length < rightPoints.length ? -1 : 1;
}

export function sameJson(left: unknown, right: unknown): boolean {
  return JSON.stringify(left) === JSON.stringify(right);
}

export function requirePositiveSafeInteger(value: unknown, label: string): number {
  const decoded = typeof value === "bigint" ? Number(value) : value;
  if (typeof decoded !== "number" || !Number.isSafeInteger(decoded) || decoded <= 0) {
    throw new UndecodableValueError(`${label} must be a positive safe integer`);
  }
  return decoded;
}

export function requireNonemptyString(value: unknown, label: string): string {
  if (typeof value !== "string" || value.length === 0 || !isWellFormedUnicode(value)) {
    throw new UndecodableValueError(`${label} must be a nonempty well-formed Unicode string`);
  }
  return value;
}

function snapshotPublishedOperations(
  value: unknown,
  hostingProcessInstanceId: string,
): IncidentPublishedOperations {
  if (!isRecord(value) || !hasOnlyKeys(value, ["incident", "interactions"]) || !Array.isArray(value.interactions)) {
    throw new TypeError("published incident operations are malformed");
  }
  const incident = snapshotEffectIncident(value.incident);
  if (value.interactions.length !== 1 && value.interactions.length !== 2) {
    throw new TypeError("published incident action set is unsupported");
  }
  const retry = snapshotIncidentActionRequest(value.interactions[0]);
  if (retry.kind !== "retryIncident") throw new TypeError("Retry must be the first incident action");
  requireInteractionMatches(retry, incident.id, hostingProcessInstanceId);
  const cancelValue = value.interactions[1];
  if (cancelValue === undefined) return { incident, interactions: [retry] };
  const cancel = snapshotIncidentActionRequest(cancelValue);
  if (cancel.kind !== "cancelIncidentProcess") throw new TypeError("Cancel must be the second incident action");
  requireInteractionMatches(cancel, incident.id, hostingProcessInstanceId);
  return { incident, interactions: [retry, cancel] };
}

/** What an action on `incident` keeps of it: neither how many inputs there were nor that the step is a Script nor its process. */
export function boundIncident({ effect: { id, descriptor }, calledProcess: _calledProcess, script: _script, ...incident }: EffectIncident): BoundIncident {
  return { ...incident, effect: { id, descriptor, arguments: [] } };
}

function snapshotEffectIncident(value: unknown): EffectIncident {
  if (!isRecord(value)) throw new TypeError("effect incident is malformed or unsupported");
  const isScript = Object.hasOwn(value, "script");
  const isCalled = Object.hasOwn(value, "calledProcess");
  const { calledProcess, script, ...parts } = value;
  if (isScript ? script !== true : Object.hasOwn(value, "scriptFailure")) throw new TypeError("effect incident does not say whether its step is a Script");
  const { inputs, effect, scriptFailure, ...incident } = snapshotIncidentParts(parts, "withheldInputs");
  if (typeof inputs !== "number" || !Number.isSafeInteger(inputs) || inputs < 0) {
    throw new TypeError("effect incident does not count its withheld inputs");
  }
  return { ...incident, effect: { ...effect, withheldInputs: inputs }, ...(isCalled ? { calledProcess: decodeCalledProcess(calledProcess, "effect incident.calledProcess") } : {}), ...(isScript ? { script: true } : {}), ...scriptFailure };
}

function snapshotBoundIncident(value: unknown): BoundIncident {
  const { inputs, effect, scriptFailure, ...incident } = snapshotIncidentParts(value, "arguments");
  if (!Array.isArray(inputs) || inputs.length !== 0) throw new TypeError("incident of an action holds input values");
  return { ...incident, effect: { ...effect, arguments: [] }, ...scriptFailure };
}

/** The parts of an incident in the order of its canonical text; `inputs` is the unread member that tells of the inputs. */
function snapshotIncidentParts(value: unknown, inputsKey: "arguments" | "withheldInputs") {
  const failed = isRecord(value) && Object.hasOwn(value, "scriptFailure");
  if (!isRecord(value) || !hasOnlyKeys(value, ["kind", "id", "effect", ...(failed ? ["scriptFailure"] : [])]) ||
      value.kind !== "effectExecutionFailed" || !isRecord(value.effect) ||
      !hasOnlyKeys(value.effect, ["id", "descriptor", inputsKey]) ||
      !isRecord(value.effect.descriptor) ||
      !hasOnlyKeys(value.effect.descriptor, ["protocol", "operation"])) {
    throw new TypeError("effect incident is malformed or unsupported");
  }
  const id = snapshotIncidentId(value.id);
  const effectId = snapshotOccurrenceId(value.effect.id);
  if (!sameJson(id.effectId, effectId)) {
    throw new TypeError("effect incident identities disagree");
  }
  return {
    kind: "effectExecutionFailed" as const,
    id,
    effect: {
      id: effectId,
      descriptor: {
        protocol: requireNonemptyString(value.effect.descriptor.protocol, "effect protocol"),
        operation: requireNonemptyString(value.effect.descriptor.operation, "effect operation"),
      },
    },
    inputs: value.effect[inputsKey],
    scriptFailure: failed ? { scriptFailure: decodeScriptFailure(value.scriptFailure, "effect incident.scriptFailure") } : {},
  };
}

function snapshotIncidentId(value: unknown): IncidentId {
  if (!isRecord(value) || !hasOnlyKeys(value, ["effectId", "generation"])) {
    throw new TypeError("incident ID must be exact");
  }
  return {
    effectId: snapshotOccurrenceId(value.effectId),
    generation: requirePositiveSafeInteger(value.generation, "incident generation"),
  };
}

function snapshotOccurrenceId(value: unknown) {
  if (!isRecord(value) || !hasOnlyKeys(value, ["processInstanceId", "elementId", "activation"])) {
    throw new TypeError("effect occurrence ID must be exact");
  }
  return {
    processInstanceId: requireNonemptyString(value.processInstanceId, "incident processInstanceId"),
    elementId: requireNonemptyString(value.elementId, "incident elementId"),
    activation: requirePositiveSafeInteger(value.activation, "incident activation"),
  };
}

function requireInteractionMatches(
  interaction: BoundIncidentAction["interaction"],
  incidentId: IncidentId,
  hostingProcessInstanceId: string,
): void {
  if (!sameJson(interaction.incidentId, incidentId) ||
      (interaction.kind === "cancelIncidentProcess" && interaction.processInstanceId !== hostingProcessInstanceId)) {
    throw new TypeError("incident interaction identities disagree");
  }
}

function compareIncidentIds(left: IncidentId, right: IncidentId): number {
  const process = compareCanonicalStrings(left.effectId.processInstanceId, right.effectId.processInstanceId);
  if (process !== 0) return process;
  const element = compareCanonicalStrings(left.effectId.elementId, right.effectId.elementId);
  if (element !== 0) return element;
  return left.effectId.activation - right.effectId.activation || left.generation - right.generation;
}

function snapshotRejectedEngineResult(
  value: Record<string, unknown>,
): Extract<IncidentActionResult, { state: "rejected" }>["engineResult"] {
  switch (value.kind) {
    case "semantic":
      if (!hasOnlyKeys(value, ["kind", "outcome"]) ||
          (value.outcome !== "rolledBack" && value.outcome !== "rejected" &&
           value.outcome !== "semanticFailure" && value.outcome !== "unsupported")) {
        throw new TypeError("semantic rejection is malformed");
      }
      return { kind: "semantic" as const, outcome: value.outcome };
    case "processClosed":
      if (!hasOnlyKeys(value, ["kind", "status"]) ||
          (value.status !== "completed" && value.status !== "cancelled" && value.status !== "failed" &&
           value.status !== "terminated")) {
        throw new TypeError("closed rejection is malformed");
      }
      return { kind: "processClosed" as const, status: value.status };
    case "processStopped":
    case "heldStepOver":
    case "tooManyOpenSteps":
      if (!hasOnlyKeys(value, ["kind"])) throw new TypeError("rejected engine result is malformed");
      return { kind: value.kind };
    default:
      throw new TypeError("rejected engine result is malformed");
  }
}

function requireActionState(value: unknown): StoredIncidentAction["state"] {
  if (value === "reserved" || value === "submitting" || value === "committed" ||
      value === "rejected" || value === "indeterminate" || value === "outcomeUnknown") return value;
  throw new TypeError("incident action state is invalid");
}

function requireActionKind(value: unknown): IncidentActionRequest["kind"] {
  if (value === "retryIncident" || value === "cancelIncidentProcess" || value === "cancelInstance" || value === "releaseHeldStep") return value;
  throw new TypeError("incident action kind is invalid");
}

function requireAuditOutcome(value: unknown): IncidentAuditEvent["outcome"] {
  if (value === "reserved" || value === "committed" || value === "rejected" || value === "indeterminate" ||
      value === "outcomeUnknown") return value;
  throw new TypeError("incident audit outcome is invalid");
}

function requireCanonicalTimestamp(value: unknown): string {
  const timestamp = requireNonemptyString(value, "recordedAt");
  if (!canonicalTimestamp.test(timestamp) || new Date(timestamp).toISOString() !== timestamp) {
    throw new TypeError("recordedAt must be canonical UTC RFC 3339 milliseconds");
  }
  return timestamp;
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function hasOnlyKeys(value: Record<string, unknown>, keys: readonly string[]): boolean {
  const actual = Object.keys(value).toSorted();
  const expected = [...keys].toSorted();
  return actual.length === expected.length && actual.every((key, index) => key === expected[index]);
}

function isWellFormedUnicode(value: string): boolean {
  return !Array.from(value).some((character) => character.codePointAt(0) === undefined) &&
    !/[\uD800-\uDFFF]/u.test(Array.from(value).filter((character) => character.length === 1).join(""));
}
