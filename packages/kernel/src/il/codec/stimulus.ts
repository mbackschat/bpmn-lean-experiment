/**
 * Scenario stimulus codecs, transcribed from `Kernel/IL/Codec/Stimulus.lean`: the scenario contract's input side
 * (`contracts/schemas/scenario.schema.json`), Message channels, occurrence identities and the five stimulus forms,
 * each decoded into the kernel input of the same name, the name of each failure outcome, and an input's issuing user. A stimulus outside these
 * forms refuses the scenario. Every object is read strictly: a key outside its form, a missing required key or a `null`
 * member refuses it with a strict-decoding code (`CodecRefusalCode`).
 */
import {
  CodecRefusalCode,
  accept,
  bindingsFromJson,
  bindingsToJson,
  coded,
  isObject,
  mapDecoded,
  nat,
  objVal,
  objValD,
  refuseDecoding,
  strictly,
  string,
  valueCodec,
  type Decoded,
  type JsonValue,
} from "../codec.js";
import { finiteDouble } from "../double.js";
import { kindTable } from "./value.js";
import {
  ActivationRole,
  AnswerTag,
  CommandActionTag,
  CommandSubjectTag,
  CriterionTargetTag,
  DeliveryTriggerTag,
  EffectOutcomeTag,
  FailureTag,
  HostAnswerTag,
  HostRequestTag,
  InputTag,
  ListenerAnswerTag,
  ListenerEvent,
  ModifyInstructionTag,
  PlacementSiteTag,
  SignalAddressTag,
  SignalReach,
  StartTriggerTag,
  noStartTrigger,
  type Binding,
  type CommandAction,
  type CommandSubject,
  type ConditionChoice,
  type TransientMark,
  VariableTarget,
  type CorrelationMatch,
  type CriterionTarget,
  type Answer,
  type Answers,
  type DeliveryTrigger,
  type EffectOutcome,
  type WorkerReport,
  FailureCauseTag,
  type HostAnswer,
  type HostRequest,
  type ListenerAnswer,
  type ListenerRequest,
  type RecordedFailure,
  type Input,
  type Issuer,
  type MessageChannel,
  type MigrationInstruction,
  type ModifyInstruction,
  type OccurrenceRef,
  type PlacementSite,
  type SignalAddress,
  type ScriptRequest,
  type StartTrigger,
  sameKey,
  scriptAnswers,
  roleMember,
  type UserTaskUpdate,
  UserTaskUpdateTag,
  type VariableOp,
  VariableOpTag,
} from "../../state.js";
import {
  ValueTag, assertNever, compareStrings, withinJavaInt, type DefinitionRef, type ElementId, type Value,
} from "../types.js";

/** A string field read through `getObjValAs?`, which reads an absent key as `null`. */
function stringField(json: unknown, key: string): Decoded<string> {
  return string.decode(objValD(json, key));
}

/** Refuse `json` unless it is an object whose keys are all of `required` and some of `optional`. */
function fieldsRefusal(json: unknown, required: readonly string[], optional: readonly string[] = []): string | null {
  if (!isObject(json)) return `${CodecRefusalCode.Malformed}: object expected`;
  const unknown = Object.keys(json).sort(compareStrings).find((key) => !required.includes(key) && !optional.includes(key));
  if (unknown !== undefined) return `${CodecRefusalCode.UnknownField}: ${unknown}`;
  const missing = required.find((key) => !Object.hasOwn(json, key));
  return missing === undefined ? null : `${CodecRefusalCode.MissingField}: ${missing}`;
}

/** The `kind` of a tagged object, after checking it has its form's keys. */
function kindOf(json: unknown): Decoded<string> {
  if (!isObject(json)) return refuseDecoding(`${CodecRefusalCode.Malformed}: object expected`);
  return Object.hasOwn(json, "kind") ? string.decode(json["kind"]) : refuseDecoding(`${CodecRefusalCode.MissingField}: kind`);
}

/** The scenario contract's `messageChannel` forms (an operation, a direct or an unspecified Message), each with its required members and its reading. */
const channelForms = kindTable<"operationMessage" | "directMessage" | "unspecifiedMessage", Readonly<{
  required: readonly string[]; read: (json: unknown) => Decoded<MessageChannel>;
}>>({
  operationMessage: {
    required: ["kind", "messageId", "interfaceId", "interfaceOperationId"],
    read: (json) => {
      const messageId = stringField(json, "messageId");
      if (!messageId.ok) {
        return messageId;
      }
      const interfaceRef = stringField(json, "interfaceId");
      if (!interfaceRef.ok) {
        return interfaceRef;
      }
      return mapDecoded(stringField(json, "interfaceOperationId"), (operationRef) => ({
        messageId: messageId.value,
        interfaceRef: interfaceRef.value,
        operationRef,
      }));
    },
  },
  directMessage: {
    required: ["kind", "messageId"],
    read: (json) => mapDecoded(stringField(json, "messageId"), (messageId) => ({ messageId, interfaceRef: null, operationRef: null })),
  },
  unspecifiedMessage: {
    required: ["kind"],
    read: () => accept({ messageId: null, interfaceRef: null, operationRef: null }),
  },
});

export function channelFromJson(json: unknown): Decoded<MessageChannel> {
  const kind = kindOf(json);
  if (!kind.ok) {
    return kind;
  }
  const form = channelForms(kind.value);
  if (form === undefined) {
    return refuseDecoding(`unknown message channel kind ${kind.value}`);
  }
  const refusal = fieldsRefusal(json, form.required);
  return refusal === null ? form.read(json) : refuseDecoding(refusal);
}

/** An operation channel needs all three identifiers; otherwise a Message identifier makes a direct channel. */
export function channelToJson(channel: MessageChannel): JsonValue {
  if (channel.messageId === null) {
    return { kind: "unspecifiedMessage" };
  }
  if (channel.interfaceRef !== null && channel.operationRef !== null) {
    return {
      kind: "operationMessage",
      interfaceId: channel.interfaceRef,
      interfaceOperationId: channel.operationRef,
      messageId: channel.messageId,
    };
  }
  return { kind: "directMessage", messageId: channel.messageId };
}

/**
 * An `occurrenceId` object, by process instance, element, activation and the optional `role`: absent is the element's
 * own counter, which has no name, so the wire spells each role one way.
 */
export function occurrenceFromJson(json: unknown): Decoded<OccurrenceRef> {
  const refusal = fieldsRefusal(json, ["processInstanceId", "elementId", "activation"], ["role"]);
  if (refusal !== null) {
    return refuseDecoding(refusal);
  }
  const processInstanceId = stringField(json, "processInstanceId");
  if (!processInstanceId.ok) {
    return processInstanceId;
  }
  const element = stringField(json, "elementId");
  if (!element.ok) {
    return element;
  }
  const role = occurrenceRoleOf(json);
  if (!role.ok) {
    return role;
  }
  return mapDecoded(nat.decode(objValD(json, "activation")), (activation) => ({
    processInstanceId: processInstanceId.value,
    element: element.value,
    activation,
    ...roleMember(role.value),
  }));
}

/** An occurrence's optional `role` member (`Codec.occurrenceFromJson`): absent is `Element`, which has no name. */
function occurrenceRoleOf(json: unknown): Decoded<ActivationRole> {
  const named = (json as Record<string, unknown>)["role"];
  if (named === undefined) return accept(ActivationRole.Element);
  const name = string.decode(named);
  if (!name.ok) return name;
  const role = occurrenceRoles(name.value);
  return role === undefined ? refuseDecoding(`unknown occurrence role ${name.value}`) : accept(role);
}

// An Error exit's counter numbers a compensation run's trigger, which no stimulus addresses.
const occurrenceRoles = kindTable<Exclude<ActivationRole, ActivationRole.Element | ActivationRole.ErrorExit>, ActivationRole>({
  [ActivationRole.MultiInstanceBody]: ActivationRole.MultiInstanceBody,
  [ActivationRole.Job]: ActivationRole.Job,
});

/** A refusal raised inside a decoder and returned by `decoding`: Lean's `Except` early exit. */
class Refusal {
  constructor(readonly refusal: string) {}
}

function get<T>(decoded: Decoded<T>): T {
  if (!decoded.ok) throw new Refusal(decoded.refusal);
  return decoded.value;
}

function decoding<T>(decode: () => T): Decoded<T> {
  try {
    return accept(decode());
  } catch (error) {
    if (error instanceof Refusal) return refuseDecoding(error.refusal);
    throw error;
  }
}

/** `field`, which must be present (`getObjVal?`). */
function present(json: unknown, field: string): unknown {
  return get(objVal(json, field));
}

/** `field` when present, else `undefined`; the contract's optional members, which are never `null`. */
function optionalField(json: unknown, field: string): unknown {
  const raw = objVal(json, field);
  return raw.ok ? raw.value : undefined;
}

function optionalString(json: unknown, field: string): string | null {
  const raw = optionalField(json, field);
  return raw === undefined ? null : get(string.decode(raw));
}

function fields(json: unknown, required: readonly string[], optional: readonly string[] = []): void {
  const refusal = fieldsRefusal(json, required, optional);
  if (refusal !== null) throw new Refusal(refusal);
}

function valueAt(json: unknown): Value {
  return get(strictly(valueCodec.decode, valueCodec.encode, json));
}

function bindingsAt(json: unknown, field: string): readonly Binding[] {
  return get(strictly(bindingsFromJson, bindingsToJson, present(json, field)));
}

function stringList(json: unknown): readonly string[] {
  if (!Array.isArray(json)) throw new Refusal("expected JSON array");
  return json.map((item: unknown) => get(string.decode(item)));
}

/** A Signal address: `name` for a named one, `signalRef` (`{id, namespace?}`) for a QName; a stimulus gives exactly one. */
function signalAddressFromJson(json: unknown): SignalAddress {
  const name = optionalField(json, "name");
  const ref = optionalField(json, "signalRef");
  if (name !== undefined && ref === undefined) return { tag: SignalAddressTag.Named, name: get(string.decode(name)) };
  if (name === undefined && ref !== undefined) {
    fields(ref, ["id"], ["namespace"]);
    return { tag: SignalAddressTag.Qualified, ref: { namespace: optionalString(ref, "namespace"), localName: get(stringField(ref, "id")) } };
  }
  if (name !== undefined) throw new Refusal(`${CodecRefusalCode.Malformed}: a Signal address is a name or a signalRef, not both`);
  throw new Refusal(`${CodecRefusalCode.MissingField}: name`);
}

/** The members `signalAddressFromJson` reads back. */
export function signalAddressToJson(address: SignalAddress): Readonly<Record<string, JsonValue>> {
  switch (address.tag) {
    case SignalAddressTag.Named:
      return { name: address.name };
    case SignalAddressTag.Qualified:
      return { signalRef: { ...(address.ref.namespace === null ? {} : { namespace: address.ref.namespace }), id: address.ref.localName } };
  }
  return assertNever(address);
}

const startTriggers = kindTable<StartTriggerTag, (json: unknown) => StartTrigger>({
  [StartTriggerTag.None]: (json) => {
    fields(json, ["kind"]);
    return noStartTrigger;
  },
  [StartTriggerTag.Timer]: (json) => {
    fields(json, ["kind", "logicalTimeMs"]);
    return { tag: StartTriggerTag.Timer, logicalTimeMs: get(nat.decode(objValD(json, "logicalTimeMs"))) };
  },
  [StartTriggerTag.Message]: (json) => {
    fields(json, ["kind", "channel"], ["payload"]);
    const channel = get(channelFromJson(present(json, "channel")));
    const payload = optionalField(json, "payload");
    return { tag: StartTriggerTag.Message, channel, payload: payload === undefined ? null : valueAt(payload) };
  },
  [StartTriggerTag.Signal]: (json) => {
    fields(json, ["kind", "variables"], ["name", "signalRef"]);
    return { tag: StartTriggerTag.Signal, address: signalAddressFromJson(json), variables: bindingsAt(json, "variables") };
  },
  [StartTriggerTag.Condition]: (json) => {
    fields(json, ["kind"]);
    return { tag: StartTriggerTag.Condition };
  },
});

function startTriggerFromJson(json: unknown): StartTrigger {
  const kind = get(kindOf(json));
  const decode = startTriggers(kind);
  if (decode === undefined) throw new Refusal(`unknown start trigger kind ${kind}`);
  return decode(json);
}

const placementSites = kindTable<PlacementSiteTag, (json: unknown) => PlacementSite>({
  [PlacementSiteTag.Before]: (json) => {
    fields(json, ["kind", "elementId"]);
    return { tag: PlacementSiteTag.Before, element: get(stringField(json, "elementId")) };
  },
  [PlacementSiteTag.After]: (json) => {
    fields(json, ["kind", "elementId"]);
    return { tag: PlacementSiteTag.After, element: get(stringField(json, "elementId")) };
  },
  [PlacementSiteTag.Flow]: (json) => {
    fields(json, ["kind", "flowId"]);
    return { tag: PlacementSiteTag.Flow, flow: get(stringField(json, "flowId")) };
  },
});

function placementSiteFromJson(json: unknown): PlacementSite {
  const kind = get(kindOf(json));
  const decode = placementSites(kind);
  if (decode === undefined) throw new Refusal(`unknown placement site kind ${kind}`);
  return decode(json);
}

const modifyInstructions = kindTable<ModifyInstructionTag, (json: unknown) => ModifyInstruction>({
  [ModifyInstructionTag.Start]: (json) => {
    fields(json, ["kind", "site"], ["ancestor", "variables", "localVariables"]);
    const site = placementSiteFromJson(present(json, "site"));
    const ancestor = optionalField(json, "ancestor");
    return {
      tag: ModifyInstructionTag.Start, site, ancestor: ancestor === undefined ? null : get(occurrenceFromJson(ancestor)),
      variables: optionalBindings(json, "variables"), locals: optionalBindings(json, "localVariables"),
    };
  },
  [ModifyInstructionTag.Cancel]: (json) => {
    fields(json, ["kind", "occurrence"]);
    return { tag: ModifyInstructionTag.Cancel, occurrence: get(occurrenceFromJson(present(json, "occurrence"))) };
  },
  [ModifyInstructionTag.CancelAll]: (json) => {
    fields(json, ["kind", "elementId"], ["current"]);
    return { tag: ModifyInstructionTag.CancelAll, element: get(stringField(json, "elementId")), current: optionalFlag(json, "current") };
  },
});

const userTaskUpdates = kindTable<UserTaskUpdateTag, (json: unknown) => UserTaskUpdate>({
  [UserTaskUpdateTag.Assign]: (json) => {
    fields(json, ["kind"], ["user"]);
    return { tag: UserTaskUpdateTag.Assign, user: optionalString(json, "user") };
  },
  [UserTaskUpdateTag.Claim]: (json) => {
    fields(json, ["kind"], ["user"]);
    return { tag: UserTaskUpdateTag.Claim, user: optionalString(json, "user") };
  },
  [UserTaskUpdateTag.SetOwner]: (json) => {
    fields(json, ["kind"], ["user"]);
    return { tag: UserTaskUpdateTag.SetOwner, user: optionalString(json, "user") };
  },
  [UserTaskUpdateTag.Delegate]: (json) => {
    fields(json, ["kind"], ["user"]);
    return { tag: UserTaskUpdateTag.Delegate, user: optionalString(json, "user") };
  },
  [UserTaskUpdateTag.Resolve]: (json) => {
    fields(json, ["kind"], ["variables"]);
    return { tag: UserTaskUpdateTag.Resolve, variables: optionalBindings(json, "variables") };
  },
  [UserTaskUpdateTag.SetLocals]: (json) => {
    fields(json, ["kind", "values"]);
    return { tag: UserTaskUpdateTag.SetLocals, values: bindingsAt(json, "values") };
  },
  [UserTaskUpdateTag.RemoveLocals]: (json) => {
    fields(json, ["kind", "names"]);
    return { tag: UserTaskUpdateTag.RemoveLocals, names: stringList(objValD(json, "names")) };
  },
});

/** A User Task update; an absent `user` is CIB's `null`. */
function userTaskUpdateFromJson(json: unknown): UserTaskUpdate {
  const kind = get(kindOf(json));
  const decode = userTaskUpdates(kind);
  if (decode === undefined) throw new Refusal(`unknown user task update kind ${kind}`);
  return decode(json);
}

/**
 * A modification's instruction; a start's `ancestor`, `variables` and `localVariables` and a cancellation's `current` are
 * optional, absent as none, `[]`, `[]` and `false`.
 */
function modifyInstructionFromJson(json: unknown): ModifyInstruction {
  const kind = get(kindOf(json));
  const decode = modifyInstructions(kind);
  if (decode === undefined) throw new Refusal(`unknown modification instruction kind ${kind}`);
  return decode(json);
}

/** Lean's `migrationDefinitionFromJson`: a definition a migration plan names, its key and the optional pins. */
function migrationDefinitionFromJson(json: unknown): DefinitionRef {
  fields(json, ["key"], ["version", "versionTag", "deployment", "tenant", "sourceSha256"]);
  const version = optionalField(json, "version");
  const deployment = optionalField(json, "deployment");
  return {
    key: get(stringField(json, "key")), namespace: null, version: version === undefined ? null : get(nat.decode(version)),
    versionTag: optionalString(json, "versionTag"), deployment: deployment === undefined ? null : get(nat.decode(deployment)),
    tenant: optionalString(json, "tenant"), sourceSha256: optionalString(json, "sourceSha256"),
  };
}

/** Lean's `migrationInstructionFromJson`: `updateEventTrigger` is optional, absent as `false`. */
function migrationInstructionFromJson(json: unknown): MigrationInstruction {
  fields(json, ["sourceElementId", "targetElementId"], ["updateEventTrigger"]);
  return {
    source: get(stringField(json, "sourceElementId")), target: get(stringField(json, "targetElementId")),
    updateEventTrigger: optionalFlag(json, "updateEventTrigger"),
  };
}

const commandActions = kindTable<CommandActionTag, (json: unknown) => CommandAction>({
  [CommandActionTag.CompleteUserTask]: (json) => {
    fields(json, ["kind", "values"]);
    return { tag: CommandActionTag.CompleteUserTask, values: bindingsAt(json, "values") };
  },
  [CommandActionTag.RetryIncident]: (json) => {
    fields(json, ["kind", "generation"], ["retries", "dueMs"]);
    const retries = optionalField(json, "retries");
    const dueMs = optionalField(json, "dueMs");
    return {
      tag: CommandActionTag.RetryIncident, generation: get(nat.decode(objValD(json, "generation"))),
      retries: retries === undefined ? 1 : get(nat.decode(retries)), dueMs: dueMs === undefined ? null : get(nat.decode(dueMs)),
    };
  },
  [CommandActionTag.CancelIncidentProcess]: (json) => {
    fields(json, ["kind", "generation"]);
    return { tag: CommandActionTag.CancelIncidentProcess, generation: get(nat.decode(objValD(json, "generation"))) };
  },
  [CommandActionTag.SetVariables]: (json) => {
    fields(json, ["kind", "values"], ["local"]);
    return { tag: CommandActionTag.SetVariables, values: bindingsAt(json, "values"), isLocal: optionalFlag(json, "local") };
  },
  [CommandActionTag.RemoveVariables]: (json) => {
    fields(json, ["kind", "names"], ["local"]);
    return { tag: CommandActionTag.RemoveVariables, names: stringList(objValD(json, "names")), isLocal: optionalFlag(json, "local") };
  },
  [CommandActionTag.RaiseError]: (json) => {
    fields(json, ["kind", "code"], ["message", "variables"]);
    return {
      tag: CommandActionTag.RaiseError, code: get(stringField(json, "code")), message: optionalString(json, "message"),
      variables: optionalBindings(json, "variables"),
    };
  },
  [CommandActionTag.RaiseEscalation]: (json) => {
    fields(json, ["kind", "code"], ["variables"]);
    return { tag: CommandActionTag.RaiseEscalation, code: get(stringField(json, "code")), variables: optionalBindings(json, "variables") };
  },
  [CommandActionTag.Suspend]: (json) => {
    fields(json, ["kind"]);
    return { tag: CommandActionTag.Suspend };
  },
  [CommandActionTag.Activate]: (json) => {
    fields(json, ["kind"]);
    return { tag: CommandActionTag.Activate };
  },
  [CommandActionTag.Modify]: (json) => {
    fields(json, ["kind", "instructions"], ["skipCustomListeners", "skipIoMappings", "cancellationSourceExternal"]);
    const instructions = present(json, "instructions");
    if (!Array.isArray(instructions)) throw new Refusal("expected JSON array");
    return {
      tag: CommandActionTag.Modify, instructions: instructions.map(modifyInstructionFromJson),
      skipCustomListeners: optionalFlag(json, "skipCustomListeners"), skipIoMappings: optionalFlag(json, "skipIoMappings"),
      cancellationSourceExternal: optionalFlag(json, "cancellationSourceExternal"),
    };
  },
  [CommandActionTag.SetJobDuedate]: (json) => {
    fields(json, ["kind"], ["dueMs", "cascade"]);
    // An absent `dueMs` is CIB's `null` date.
    const dueMs = optionalField(json, "dueMs");
    return { tag: CommandActionTag.SetJobDuedate, dueMs: dueMs === undefined ? null : get(nat.decode(dueMs)), cascade: optionalFlag(json, "cascade") };
  },
  [CommandActionTag.RecalculateJobDuedate]: (json) => {
    fields(json, ["kind"], ["creationDateBased"]);
    return { tag: CommandActionTag.RecalculateJobDuedate, creationDateBased: optionalFlag(json, "creationDateBased") };
  },
  [CommandActionTag.DeleteJob]: (json) => {
    fields(json, ["kind"]);
    return { tag: CommandActionTag.DeleteJob };
  },
  [CommandActionTag.CreateIncident]: (json) => {
    fields(json, ["kind", "incidentType"], ["configuration", "message"]);
    return {
      tag: CommandActionTag.CreateIncident, incidentType: get(stringField(json, "incidentType")),
      configuration: optionalString(json, "configuration"), message: optionalString(json, "message"),
    };
  },
  [CommandActionTag.ResolveIncident]: (json) => {
    fields(json, ["kind", "generation"]);
    return { tag: CommandActionTag.ResolveIncident, generation: get(nat.decode(objValD(json, "generation"))) };
  },
  [CommandActionTag.UpdateUserTask]: (json) => {
    fields(json, ["kind", "update"]);
    return { tag: CommandActionTag.UpdateUserTask, update: userTaskUpdateFromJson(present(json, "update")) };
  },
  [CommandActionTag.Migrate]: (json) => {
    fields(json, ["kind", "source", "target", "instructions"], ["variables", "skipCustomListeners", "skipIoMappings"]);
    const instructions = present(json, "instructions");
    if (!Array.isArray(instructions)) throw new Refusal("expected JSON array");
    return {
      tag: CommandActionTag.Migrate,
      plan: {
        source: migrationDefinitionFromJson(present(json, "source")), target: migrationDefinitionFromJson(present(json, "target")),
        instructions: instructions.map(migrationInstructionFromJson), variables: optionalBindings(json, "variables"),
        skipCustomListeners: optionalFlag(json, "skipCustomListeners"), skipIoMappings: optionalFlag(json, "skipIoMappings"),
      },
    };
  },
});

/** The Boolean at `field`: absent is `false`. */
function optionalFlag(json: unknown, field: string): boolean {
  const flag = optionalField(json, field);
  if (flag === undefined) return false;
  if (typeof flag !== "boolean") throw new Refusal("expected JSON boolean");
  return flag;
}

/** Optional bindings at `field`: absent is `[]`. */
function optionalBindings(json: unknown, field: string): readonly Binding[] {
  return optionalField(json, field) === undefined ? [] : bindingsAt(json, field);
}

/** A command's subject: its `occurrence` or its `processInstanceId`, exactly one. */
function commandSubjectFromJson(json: unknown): CommandSubject {
  const occurrence = optionalField(json, "occurrence");
  const instance = optionalField(json, "processInstanceId");
  if (occurrence !== undefined && instance === undefined) return { tag: CommandSubjectTag.Occurrence, ref: get(occurrenceFromJson(occurrence)) };
  if (occurrence === undefined && instance !== undefined) {
    return { tag: CommandSubjectTag.ProcessInstance, processInstanceId: get(stringField(json, "processInstanceId")) };
  }
  if (occurrence !== undefined) throw new Refusal(`${CodecRefusalCode.Malformed}: a command names an occurrence or a processInstanceId, not both`);
  throw new Refusal(`${CodecRefusalCode.MissingField}: occurrence`);
}

function commandActionFromJson(json: unknown): CommandAction {
  const kind = get(kindOf(json));
  const decode = commandActions(kind);
  if (decode === undefined) throw new Refusal(`unknown command action kind ${kind}`);
  return decode(json);
}

const deliveryTriggers = kindTable<DeliveryTriggerTag, (json: unknown) => DeliveryTrigger>({
  [DeliveryTriggerTag.Message]: (json) => {
    fields(json, ["kind", "channel"]);
    return { tag: DeliveryTriggerTag.Message, channel: get(channelFromJson(present(json, "channel"))) };
  },
  [DeliveryTriggerTag.Signal]: (json) => {
    fields(json, ["kind"], ["name", "signalRef"]);
    return { tag: DeliveryTriggerTag.Signal, address: signalAddressFromJson(json), reach: SignalReach.Targeted };
  },
});

function deliveryTriggerFromJson(json: unknown): DeliveryTrigger {
  const kind = get(kindOf(json));
  const decode = deliveryTriggers(kind);
  if (decode === undefined) throw new Refusal(`unknown delivery trigger kind ${kind}`);
  return decode(json);
}

const criterionTargets = kindTable<CriterionTargetTag, (json: unknown) => CriterionTarget>({
  [CriterionTargetTag.ProcessVariable]: (json) => {
    fields(json, ["kind", "name"]);
    return { tag: CriterionTargetTag.ProcessVariable, name: get(stringField(json, "name")) };
  },
  [CriterionTargetTag.LocalVariable]: (json) => {
    fields(json, ["kind", "name"]);
    return { tag: CriterionTargetTag.LocalVariable, name: get(stringField(json, "name")) };
  },
  [CriterionTargetTag.BusinessKey]: (json) => {
    fields(json, ["kind"]);
    return { tag: CriterionTargetTag.BusinessKey };
  },
  [CriterionTargetTag.ProcessInstance]: (json) => {
    fields(json, ["kind"]);
    return { tag: CriterionTargetTag.ProcessInstance };
  },
});

function criterionTargetFromJson(json: unknown): CriterionTarget {
  const kind = get(kindOf(json));
  const decode = criterionTargets(kind);
  if (decode === undefined) throw new Refusal(`unknown correlation target kind ${kind}`);
  return decode(json);
}

function correlationFromJson(json: unknown): CorrelationMatch {
  fields(json, ["target", "expected"]);
  const target = criterionTargetFromJson(present(json, "target"));
  return { target, expected: valueAt(present(json, "expected")) };
}

/** The stimulus forms a population command shares with an instance input, for the population runner. */
export const decodeCorrelation = (json: unknown): Decoded<CorrelationMatch> => decoding(() => correlationFromJson(json));
export const decodeSignalAddress = (json: unknown): Decoded<SignalAddress> => decoding(() => signalAddressFromJson(json));
export const decodeStrictValue = (json: unknown): Decoded<Value> => decoding(() => valueAt(json));
export const decodeBindings = (json: unknown, field: string): Decoded<readonly Binding[]> => decoding(() => bindingsAt(json, field));
/** Optional bindings at `field`: absent is `[]`. */
export const decodeOptionalBindings = (json: unknown, field: string): Decoded<readonly Binding[]> =>
  decoding(() => optionalBindings(json, field));
/** Lean's `optionalIssuer`: an object's optional `issuer`, absent for an unauthenticated call. */
export const decodeOptionalIssuer = (json: unknown): Decoded<Issuer | null> => decoding(() => optionalIssuer(json));
/** Lean's `optionalTransients`: an object's optional `transients`, spread into its value. */
export const decodeOptionalTransients = (json: unknown): Decoded<{ readonly transients?: readonly TransientMark[] }> =>
  decoding(() => optionalTransients(json));

/** Lean's `workerReportFromJson`: a worker's absolute `retries`, and the `variables` and `locals` it writes. */
function workerReportFromJson(json: unknown): WorkerReport {
  fields(json, ["retries", "variables", "locals"]);
  return { retries: get(nat.decode(objValD(json, "retries"))), variables: bindingsAt(json, "variables"), locals: bindingsAt(json, "locals") };
}

/**
 * Lean's `variableOpFromJson`: one variable operation, `{kind, name, value?, activity?}`, its `kind` one of `set`,
 * `setLocal`, `remove`, `removeLocal` and `setIn`, read after its `name`.
 */
const variableOps = kindTable<VariableOpTag, (json: unknown, name: string) => VariableOp>({
  [VariableOpTag.Set]: (json, name) => {
    fields(json, ["kind", "name", "value"]);
    return { tag: VariableOpTag.Set, name, value: valueAt(present(json, "value")) };
  },
  [VariableOpTag.SetLocal]: (json, name) => {
    fields(json, ["kind", "name", "value"]);
    return { tag: VariableOpTag.SetLocal, name, value: valueAt(present(json, "value")) };
  },
  [VariableOpTag.Remove]: (json, name) => {
    fields(json, ["kind", "name"]);
    return { tag: VariableOpTag.Remove, name };
  },
  [VariableOpTag.RemoveLocal]: (json, name) => {
    fields(json, ["kind", "name"]);
    return { tag: VariableOpTag.RemoveLocal, name };
  },
  [VariableOpTag.SetIn]: (json, name) => {
    fields(json, ["kind", "name", "value", "activity"]);
    return {
      tag: VariableOpTag.SetIn, name, value: valueAt(present(json, "value")), activity: get(stringField(json, "activity")),
    };
  },
});

function variableOpFromJson(json: unknown): VariableOp {
  const kind = get(kindOf(json));
  const name = get(stringField(json, "name"));
  const decode = variableOps(kind);
  if (decode === undefined) throw new Refusal(`unknown variable operation kind ${kind}`);
  return decode(json, name);
}

/** Lean's `operationsAt`: the operations under `field`, in order, repeats kept, the order the script made them in. */
function operationsAt(json: unknown, field: string): readonly VariableOp[] {
  const raw = present(json, field);
  if (!Array.isArray(raw)) throw new Refusal("expected JSON array");
  return raw.map(variableOpFromJson);
}

const effectOutcomes = kindTable<EffectOutcomeTag, (json: unknown) => EffectOutcome>({
  [EffectOutcomeTag.Success]: (json) => {
    fields(json, ["kind", "outputs"], ["locals", "operations"]);
    return {
      tag: EffectOutcomeTag.Success, outputs: bindingsAt(json, "outputs"), locals: optionalBindings(json, "locals"),
      operations: optionalField(json, "operations") === undefined ? [] : operationsAt(json, "operations"),
    };
  },
  [EffectOutcomeTag.BusinessFailure]: (json) => {
    fields(json, ["kind", "code", "outputs"], ["message"]);
    const code = get(stringField(json, "code"));
    const message = optionalString(json, "message");
    return { tag: EffectOutcomeTag.BusinessFailure, code, message, outputs: bindingsAt(json, "outputs") };
  },
  [EffectOutcomeTag.TechnicalFailure]: (json) => {
    fields(json, ["kind"], ["message", "worker"]);
    const worker = optionalField(json, "worker");
    return {
      tag: EffectOutcomeTag.TechnicalFailure, message: optionalString(json, "message"),
      worker: worker === undefined ? null : workerReportFromJson(worker), cause: { tag: FailureCauseTag.Reported },
    };
  },
  [EffectOutcomeTag.Unsupported]: (json) => {
    fields(json, ["kind", "code"]);
    return { tag: EffectOutcomeTag.Unsupported, code: get(stringField(json, "code")) };
  },
});

function effectOutcomeFromJson(json: unknown): EffectOutcome {
  const kind = get(kindOf(json));
  const decode = effectOutcomes(kind);
  if (decode === undefined) throw new Refusal(`unknown effect outcome kind ${kind}`);
  return decode(json);
}

/**
 * An input's ranking of competing Conditional items, `conditionChoices`: absent is `[]`; each entry is an object naming
 * one public element, so a later refinement adds a member without reinterpreting an entry.
 */
function conditionChoicesFromJson(json: unknown): readonly ConditionChoice[] {
  const entries = optionalField(json, "conditionChoices");
  if (entries === undefined) return [];
  if (!Array.isArray(entries)) throw new Refusal("expected JSON array");
  return entries.map((entry: unknown) => {
    fields(entry, ["elementId"]);
    return { element: get(stringField(entry, "elementId")) };
  });
}

/** The members `conditionChoicesFromJson` reads back. */
export function conditionChoicesToJson(choices: readonly ConditionChoice[]): JsonValue {
  return choices.map((choice) => ({ elementId: choice.element }));
}

/**
 * An input's issuing user, `{userId, groupIds?}` (`Issuer`): absent `groupIds` is `null`, CIB's null groups, apart from
 * `[]`.
 */
function issuerFromJson(json: unknown): Issuer {
  fields(json, ["userId"], ["groupIds"]);
  const groups = optionalField(json, "groupIds");
  return { userId: get(stringField(json, "userId")), groupIds: groups === undefined ? null : stringList(groups) };
}

/** The members `issuerFromJson` reads back. */
export function issuerToJson(issuer: Issuer): JsonValue {
  return { userId: issuer.userId, ...(issuer.groupIds === null ? {} : { groupIds: [...issuer.groupIds] }) };
}

/** An object's optional `issuer`: absent is an unauthenticated call. */
function optionalIssuer(json: unknown): Issuer | null {
  const issuer = optionalField(json, "issuer");
  return issuer === undefined ? null : issuerFromJson(issuer);
}

const variableTargets = new Map<string, VariableTarget>(Object.values(VariableTarget).map((target) => [target, target]));

/**
 * An object's optional `transients`, the variables it sets for its transaction alone, each `{name, target?, instruction?}`:
 * absent is none, and an absent `target` the object's one list, `variables`.
 */
function optionalTransients(json: unknown): { readonly transients?: readonly TransientMark[] } {
  const entries = optionalField(json, "transients");
  if (entries === undefined) return {};
  if (!Array.isArray(entries)) throw new Refusal("expected JSON array");
  const marks = entries.map((entry: unknown): TransientMark => {
    fields(entry, ["name"], ["target", "instruction"]);
    const name = get(stringField(entry, "name"));
    const named = optionalString(entry, "target");
    const target = named === null ? VariableTarget.Variables : variableTargets.get(named);
    if (target === undefined) throw new Refusal(`unknown variable target ${String(named)}`);
    const instruction = optionalField(entry, "instruction");
    return { name, target, instruction: instruction === undefined ? null : get(nat.decode(instruction)) };
  });
  return marks.length === 0 ? {} : { transients: marks };
}

/** A script request, `{format, source, bindings}`, its bindings in the canonical `bindings` order. */
function scriptRequestFromJson(json: unknown): ScriptRequest {
  fields(json, ["format", "source", "bindings"]);
  return { format: get(stringField(json, "format")), source: get(stringField(json, "source")), bindings: bindingsAt(json, "bindings") };
}

/** The members `scriptRequestFromJson` reads back. */
export function scriptRequestToJson(request: ScriptRequest): JsonValue {
  return { format: request.format, source: request.source, bindings: bindingsToJson(request.bindings) };
}

/** A listener event's wire names (Lean's `listenerEventToJson`). */
const listenerEvents: ReadonlySet<string> = new Set(Object.values(ListenerEvent));

/** A listener request, `{key, holder, event, position, bindings}`, its bindings in the canonical `bindings` order. */
function listenerRequestFromJson(json: unknown): ListenerRequest {
  fields(json, ["key", "holder", "event", "position", "bindings"]);
  const event = get(stringField(json, "event"));
  if (!listenerEvents.has(event)) throw new Refusal(`unknown listener event ${event}`);
  return {
    key: get(stringField(json, "key")), holder: get(stringField(json, "holder")), event: event as ListenerEvent,
    position: get(nat.decode(objValD(json, "position"))), bindings: bindingsAt(json, "bindings"),
  };
}

/** The members `listenerRequestFromJson` reads back. */
export function listenerRequestToJson(request: ListenerRequest): JsonValue {
  return { key: request.key, holder: request.holder, event: request.event, position: request.position, bindings: bindingsToJson(request.bindings) };
}

/**
 * A host request as a harness reports it, `{kind: "script" | "listener", request}`; an answer echoes it beside the answer
 * (`answersFromJson`).
 */
export function hostRequestToJson(request: HostRequest): JsonValue {
  switch (request.tag) {
    case HostRequestTag.Script:
      return { kind: "script", request: scriptRequestToJson(request.payload) };
    case HostRequestTag.Listener:
      return { kind: "listener", request: listenerRequestToJson(request.payload) };
  }
  return assertNever(request);
}

/**
 * Whether an answered value lies in the Script value domain (SCRIPT-SEMANTICS-SPEC, selected contract, item 5): null,
 * for `undefined` and `null` alike, a Boolean, an Integer in Java's `int` range, a finite Double, or a String. The codec
 * reads no program, so the site that takes the answer holds it to the program's bounds (`scriptValue` in
 * `feature/data.ts`).
 */
function scriptDomain(value: Value): boolean {
  switch (value.tag) {
    case ValueTag.Null:
    case ValueTag.Bool:
    case ValueTag.String:
      return true;
    case ValueTag.Int:
      return withinJavaInt(value.value);
    case ValueTag.Double:
      return finiteDouble(value.bits);
    case ValueTag.Decimal:
    case ValueTag.Date:
    case ValueTag.StringList:
    case ValueTag.List:
    case ValueTag.Map:
    case ValueTag.Opaque:
      return false;
  }
  return assertNever(value);
}

/**
 * A host's answer forms: `{kind: "value", value}` inside the Script value domain, `{kind: "thrown", message}` or
 * `{kind: "unsupported", code}`.
 */
const hostAnswers = kindTable<HostAnswerTag, (json: unknown) => HostAnswer>({
  [HostAnswerTag.Value]: (json) => {
    fields(json, ["kind", "value"]);
    const result = valueAt(present(json, "value"));
    if (!scriptDomain(result)) throw new Refusal("script answer outside the Script value domain");
    return { tag: HostAnswerTag.Value, result };
  },
  [HostAnswerTag.Thrown]: (json) => {
    fields(json, ["kind", "message"]);
    return { tag: HostAnswerTag.Thrown, message: get(stringField(json, "message")) };
  },
  [HostAnswerTag.Unsupported]: (json) => {
    fields(json, ["kind", "code"]);
    return { tag: HostAnswerTag.Unsupported, code: get(stringField(json, "code")) };
  },
});

function hostAnswerFromJson(json: unknown): HostAnswer {
  const kind = get(kindOf(json));
  const decode = hostAnswers(kind);
  if (decode === undefined) throw new Refusal(`unknown script answer kind ${kind}`);
  return decode(json);
}

/**
 * A host's answer forms to a listener request: `{kind: "ran", operations}`, `{kind: "raised", code, message?,
 * operations}`, `{kind: "thrown", message}` or `{kind: "unsupported", code}`.
 */
const listenerAnswers = kindTable<ListenerAnswerTag, (json: unknown) => ListenerAnswer>({
  [ListenerAnswerTag.Ran]: (json) => {
    fields(json, ["kind", "operations"]);
    return { tag: ListenerAnswerTag.Ran, operations: operationsAt(json, "operations") };
  },
  [ListenerAnswerTag.Raised]: (json) => {
    fields(json, ["kind", "code", "operations"], ["message"]);
    return {
      tag: ListenerAnswerTag.Raised, code: get(stringField(json, "code")), message: optionalString(json, "message"),
      operations: operationsAt(json, "operations"),
    };
  },
  [ListenerAnswerTag.Thrown]: (json) => {
    fields(json, ["kind", "message"]);
    return { tag: ListenerAnswerTag.Thrown, message: get(stringField(json, "message")) };
  },
  [ListenerAnswerTag.Unsupported]: (json) => {
    fields(json, ["kind", "code"]);
    return { tag: ListenerAnswerTag.Unsupported, code: get(stringField(json, "code")) };
  },
});

function listenerAnswerFromJson(json: unknown): ListenerAnswer {
  const kind = get(kindOf(json));
  const decode = listenerAnswers(kind);
  if (decode === undefined) throw new Refusal(`unknown listener answer kind ${kind}`);
  return decode(json);
}

/** One answer entry, the request as `hostRequestToJson` reported it with the host's answer beside it: `{kind, request, answer}`. */
function answerFromJson(entry: unknown): Answer {
  fields(entry, ["kind", "request", "answer"]);
  const kind = get(kindOf(entry));
  if (kind === AnswerTag.Script) {
    return { tag: AnswerTag.Script, request: scriptRequestFromJson(present(entry, "request")), answer: hostAnswerFromJson(present(entry, "answer")) };
  }
  if (kind === AnswerTag.Listener) {
    return {
      tag: AnswerTag.Listener, request: listenerRequestFromJson(present(entry, "request")), answer: listenerAnswerFromJson(present(entry, "answer")),
    };
  }
  throw new Refusal(`unknown host request kind ${kind}`);
}

/**
 * An input's `answers`, `[{kind, request, answer}]`: absent is `[]`. Two answers to one script request (`sameKey`) or to
 * one listener key refuse the input, so the answer a request reads never depends on the list's order.
 */
function answersFromJson(json: unknown): Answers {
  const entries = optionalField(json, "answers");
  if (entries === undefined) return [];
  if (!Array.isArray(entries)) throw new Refusal("expected JSON array");
  const answers = entries.map(answerFromJson);
  const scripts = scriptAnswers(answers);
  if (scripts.some(([request], index) => scripts.slice(index + 1).some(([other]) => sameKey(other, request)))) {
    throw new Refusal("two answers to one script request");
  }
  const keys = answers.flatMap((entry) => entry.tag === AnswerTag.Listener ? [entry.request.key] : []);
  if (new Set(keys).size !== keys.length) throw new Refusal("two answers to one listener request");
  return answers;
}

/** An object's optional `answers` (`answersFromJson`), its refusal uncoded, as Lean's `Codec.answersFromJson` reads it. */
export function decodeAnswers(json: unknown): Decoded<Answers> {
  return decoding(() => answersFromJson(json));
}

/**
 * The firing a start stimulus states when its trigger is a Timer: the start it names, if any, and the due instant its
 * trigger's logical time gives. A single-instance run checks it before the step (`runStep`).
 */
export type TimerFiring = Readonly<{ startEvent: ElementId | null; dueMs: number }>;

/** What every stimulus states besides its kind's members: its logical time, ranking, issuer and script answers. */
type InputHead = Readonly<{ atMs: number | null; conditionChoices: readonly ConditionChoice[]; issuer: Issuer | null; answers: Answers }>;

/** The variables an input marks transient, read only on a kind that sets variables (`stimulusForms`). */
type Marks = Readonly<{ transients?: readonly TransientMark[] }>;

type InputReader = (json: unknown, head: InputHead & Marks) => readonly [Input, TimerFiring | null];

const occurrenceAt = (json: unknown): OccurrenceRef => get(occurrenceFromJson(present(json, "occurrence")));

const inputs = kindTable<InputTag, InputReader>({
  [InputTag.Start]: (json, head) => {
    const rawTrigger = optionalField(json, "trigger");
    const trigger = rawTrigger === undefined ? null : startTriggerFromJson(rawTrigger);
    const startEvent = optionalString(json, "startEvent");
    const firing = trigger?.tag === StartTriggerTag.Timer ? { startEvent, dueMs: trigger.logicalTimeMs } : null;
    const instanceId = get(stringField(json, "instanceId"));
    const variables = bindingsAt(json, "variables");
    const rawInstructions = optionalField(json, "instructions");
    if (rawInstructions !== undefined && !Array.isArray(rawInstructions)) throw new Refusal("expected JSON array");
    const instructions = (rawInstructions ?? []).map(modifyInstructionFromJson);
    const skipCustomListeners = optionalFlag(json, "skipCustomListeners");
    const skipIoMappings = optionalFlag(json, "skipIoMappings");
    const payload = {
      instanceId, startEvent, variables, trigger: trigger ?? noStartTrigger, businessKey: optionalString(json, "businessKey"), ...head,
      ...(instructions.length === 0 ? {} : { instructions }), ...(skipCustomListeners ? { skipCustomListeners } : {}),
      ...(skipIoMappings ? { skipIoMappings } : {}),
    };
    return [{ tag: InputTag.Start, payload }, firing];
  },
  [InputTag.Command]: (json, head) => {
    const subject = commandSubjectFromJson(json);
    return [{ tag: InputTag.Command, payload: { subject, action: commandActionFromJson(present(json, "action")), ...head } }, null];
  },
  [InputTag.Deliver]: (json, head) => {
    const rawCorrelation = optionalField(json, "correlation");
    if (rawCorrelation !== undefined && !Array.isArray(rawCorrelation)) throw new Refusal("expected JSON array");
    const entries: readonly unknown[] = rawCorrelation ?? [];
    const ref = occurrenceAt(json);
    const trigger = deliveryTriggerFromJson(present(json, "trigger"));
    const correlation = entries.map(correlationFromJson);
    const payload = optionalField(json, "payload");
    const variables = optionalBindings(json, "variables");
    const localVariables = optionalBindings(json, "localVariables");
    const triggeredScopeVariables = optionalBindings(json, "triggeredScopeVariables");
    const delivery = {
      occurrence: ref, trigger, correlation, payload: payload === undefined ? null : valueAt(payload), variables, localVariables,
      triggeredScopeVariables, ...head,
    };
    return [{ tag: InputTag.Deliver, payload: delivery }, null];
  },
  [InputTag.TimerFire]: (json, { transients: _, ...head }) => {
    const ref = occurrenceAt(json);
    const logicalTimeMs = get(nat.decode(objValD(json, "logicalTimeMs")));
    return [{ tag: InputTag.TimerFire, payload: { occurrence: ref, logicalTimeMs, ...head } }, null];
  },
  [InputTag.EffectResult]: (json, head) => {
    const ref = occurrenceAt(json);
    const outcome = effectOutcomeFromJson(present(json, "outcome"));
    return [{ tag: InputTag.EffectResult, payload: { occurrence: ref, outcome, ...head } }, null];
  },
  [InputTag.CancelInstance]: (json, { transients: _, ...head }) => {
    const processInstanceId = get(stringField(json, "processInstanceId"));
    const skipSubprocesses = optionalFlag(json, "skipSubprocesses");
    const skipCustomListeners = optionalFlag(json, "skipCustomListeners");
    const skipIoMappings = optionalFlag(json, "skipIoMappings");
    const externallyTerminated = optionalFlag(json, "externallyTerminated");
    return [{
      tag: InputTag.CancelInstance,
      payload: { processInstanceId, skipSubprocesses, skipCustomListeners, skipIoMappings, externallyTerminated, ...head },
    }, null];
  },
});

function inputFromJson(json: unknown, kind: string, head: InputHead & Marks): readonly [Input, TimerFiring | null] {
  const read = inputs(kind);
  if (read === undefined) throw new Refusal(`unknown stimulus kind ${kind}`);
  return read(json, head);
}

/** Each input kind's required and optional members besides `kind` and `commandId`. */
const stimulusForms = kindTable<InputTag, readonly [readonly string[], readonly string[]]>({
  [InputTag.Start]: [
    ["instanceId", "variables"],
    ["startEvent", "trigger", "businessKey", "at", "conditionChoices", "issuer", "answers", "transients", "instructions", "skipCustomListeners", "skipIoMappings"],
  ],
  [InputTag.Command]: [["action"], ["occurrence", "processInstanceId", "at", "conditionChoices", "issuer", "answers", "transients"]],
  [InputTag.Deliver]: [
    ["occurrence", "trigger"],
    ["correlation", "payload", "variables", "localVariables", "triggeredScopeVariables", "at", "conditionChoices", "issuer", "answers", "transients"],
  ],
  [InputTag.TimerFire]: [["occurrence", "logicalTimeMs"], ["at", "conditionChoices", "issuer", "answers"]],
  [InputTag.EffectResult]: [["occurrence", "outcome"], ["at", "conditionChoices", "issuer", "answers", "transients"]],
  [InputTag.CancelInstance]: [
    ["processInstanceId"],
    ["skipSubprocesses", "skipCustomListeners", "skipIoMappings", "externallyTerminated", "at", "conditionChoices", "issuer", "answers"],
  ],
});

/** One scenario stimulus with the Timer firing it states, every refusal carrying its strict-decoding code. */
export function firingStimulusFromJson(json: unknown): Decoded<readonly [string, Input, TimerFiring | null]> {
  const decoded = decoding(() => {
    const kind = get(kindOf(json));
    const form = stimulusForms(kind);
    if (form !== undefined) fields(json, ["kind", "commandId", ...form[0]], form[1]);
    const commandId = get(stringField(json, "commandId"));
    // `at`, the input's logical time in milliseconds, is optional; absent leaves the clock unchanged.
    const at = optionalField(json, "at");
    const atMs = at === undefined ? null : get(nat.decode(at));
    // `issuer` is decoded on every form, so `step.ts` rejects one a form does not admit (`admitHeadThen`). `answers` are a
    // recorded input's, which only the host's request loop authors; a scenario carries none.
    const [input, firing] = inputFromJson(json, kind, {
      atMs, conditionChoices: conditionChoicesFromJson(json), issuer: optionalIssuer(json), answers: answersFromJson(json),
      ...optionalTransients(json),
    });
    return [commandId, input, firing] as const;
  });
  return decoded.ok ? decoded : refuseDecoding(coded(decoded.refusal));
}

/** One scenario stimulus: its command identifier and the kernel input, every refusal carrying its strict-decoding
 * code. */
export function stimulusFromJson(json: unknown): Decoded<readonly [string, Input]> {
  return mapDecoded(firingStimulusFromJson(json), ([commandId, input]) => [commandId, input] as const);
}

/** The refusal or failure code a failure carries; the wire carries no cause. */
export function failureCode(failure: RecordedFailure): string {
  return failure.code;
}

export function failureName(failure: RecordedFailure): string {
  const tag = failure.tag;
  switch (tag) {
    case FailureTag.Rejected:
      return "rejected";
    case FailureTag.RolledBack:
      return "rolledBack";
    case FailureTag.SemanticFailure:
      return "semanticFailure";
    case FailureTag.Unsupported:
      return "unsupported";
  }
  return assertNever(tag);
}
