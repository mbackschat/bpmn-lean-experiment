import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { compareStrings, readOwn, requireExactKeys, requireNonnegativeSafeInteger, requireObject, requirePositiveSafeInteger, requireString } from "./decoder-primitives.js";
import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import { PublicApiErrorCode, type PublicApiErrorResponse } from "./definitions.js";
import { decodePublicApiErrorResponse } from "./definition-decoders.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import type { PublicProcessInstanceIdentity } from "./process-instances.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

/** How the first failed attempt of the engine at a step ended; what became of the later ones is not told. */
export const FailingInstanceReason = {
  Failed: "failed",
  /** The engine's Worker took the step and gave no result in time. */
  NotFinished: "notFinished",
  /** The release of the engine that took the step cannot continue what an earlier one began. */
  OtherRelease: "otherRelease",
} as const;

export type FailingInstanceReason = typeof FailingInstanceReason[keyof typeof FailingInstanceReason];

/** What the engine runs for all instances of its environment together. */
export const EnginePart = {
  /** It takes every Message, Signal, Timer start and new deployment, one after the other. */
  Ingress: "ingress",
  /** Each knows which of some instances wait for a Message or a Signal. */
  RegistryShard: "registryShard",
  /** Each knows some of the deployed versions and what starts them. */
  KeyShard: "keyShard",
  /** Each holds the program of one deployed version. */
  Deployment: "deployment",
  /** Each is one Timer start that is due. */
  TimerStart: "timerStart",
} as const;

export type EnginePart = typeof EnginePart[keyof typeof EnginePart];

/** Why the engine takes no Message, Signal or new start although it fails at no step of its own. */
export const EngineStandCause = {
  /** What takes them ended, or was never set up. */
  Gone: "gone",
  /** Something the engine keeps its records in ended or was deleted. */
  ShardLost: "shardLost",
  /** A call that the engine needs fails for good. */
  ActionFailed: "actionFailed",
  /** It waits for an instance that does not answer, and goes on by itself only where it looks at it (`InstanceAsk`). */
  InstanceSilent: "instanceSilent",
  /** What it does now takes too long. */
  StepWaits: "stepWaits",
  /** A new deployment takes too long. */
  DeploymentWaits: "deploymentWaits",
} as const;

export type EngineStandCause = typeof EngineStandCause[keyof typeof EngineStandCause];

/** What the engine wants of an instance that does not answer. */
export const InstanceAsk = {
  /** Whether it waits for something, or which Signals it sent. */
  Look: "look",
  /** That it confirms a Message or a Signal. Nobody else can tell whether it took it, so the engine never gives this up. */
  Delivery: "delivery",
  /** That it confirms its own start, which the engine never gives up either. */
  Start: "start",
} as const;

export type InstanceAsk = typeof InstanceAsk[keyof typeof InstanceAsk];

/**
 * A Message by the version it was sent to, `null` where nobody can tell it, and the ID that the model gives it, `null` where it
 * was sent by its name: such a name can come from an instance's data (CIB-INT-0024), and nothing of that is told.
 */
export type PublicToldMessage = DeepReadonly<{ process: { processId: string; version: number } | null; messageId: string | null }>;

/**
 * How often a Message was refused because `instance` did not answer the engine, `null` where the platform has no record of it.
 * Until it does, every Message with that ID to that version is, whichever instance it is for. `answered` tells since when the
 * engine is past the instance, `null` while it is not since the last refusal.
 */
export type PublicUnansweredMessage = DeepReadonly<{
  instance: PublicProcessInstanceIdentity | null;
  process: { processId: string; version: number } | null;
  messageId: string | null;
  refused: number;
  first: string;
  last: string;
  answered: string | null;
}>;

/** How many of these lines the engine tells at most, the newest. */
export const unansweredMessagesShown = 16;

/**
 * `since` is `null` where the engine keeps no time of it. An instance that does not answer is named, `null` where the platform
 * has no record of it, `others` counts those more that the engine knows by now not to answer, and `message` is the Message that
 * waits for it, `null` where a Signal, a Timer or a Condition is the cause.
 */
export type PublicEngineStand = DeepReadonly<
  | { cause: Exclude<EngineStandCause, typeof EngineStandCause.InstanceSilent>; since: string | null }
  | { cause: typeof EngineStandCause.InstanceSilent; since: string; asked: InstanceAsk; instance: PublicProcessInstanceIdentity | null; others: number; message: PublicToldMessage | null }
>;

/** How many the engine holds of something of which it takes only `limit`. */
export type PublicRoom = DeepReadonly<{ held: number; limit: number }>;

/** The engine stops an instance that begins to wait for a Message or a Signal once either is full. */
export type PublicWaitingRoom = DeepReadonly<{
  /** The instances that wait. */
  instances: PublicRoom;
  /** What each of them waits for, a name with its correlation values, counted for each: two instances that wait for one Signal are two. */
  addresses: PublicRoom;
}>;

/**
 * That Signals of an instance did not reach everybody they were for: instances that wait on, or a Process that one would have
 * started. How many were left out nobody knows.
 */
export type PublicCutSignal = DeepReadonly<{
  at: string;
  /** The instance that threw them, `null` where the platform has no record of it. */
  instance: PublicProcessInstanceIdentity | null;
  /** How many instances were reached or begun until then, also by the Signals thrown before in the same cascade. */
  reached: number;
}>;

/** Why a Signal that an instance threw failed at a receiver. */
export const SignalFailureReason = {
  /** A step after the Event reads data that the instance does not have. */
  DataMissing: "dataMissing",
  /** A step after the Event computes something that the engine cannot compute or store. */
  ResultNotStorable: "resultNotStorable",
  /** The receiver would hold or pass on more data at once than the engine takes. */
  TooMuchData: "tooMuchData",
  /** The receiver leads to a Script that names more text than the engine hands to one, or may name any. */
  TooMuchForScript: "tooMuchForScript",
  TooManySteps: "tooManySteps",
  TooManyTimers: "tooManyTimers",
  /** The receiver would wait for a Message that is found by a value of it, and that value is missing, empty or no text. */
  KeyMissing: "keyMissing",
  KeyEmpty: "keyEmpty",
  KeyNotText: "keyNotText",
  /** The receiver had done as much as an instance may at one stretch, and takes the next once a service it waits for has answered, or a moment later where it waits for none. */
  InstanceFull: "instanceFull",
  /** The engine could give the new instance no identity. */
  NoIdentity: "noIdentity",
  /** The engine no longer has the version that the Signal starts, or may start. */
  VersionLost: "versionLost",
  /** The new instance was ended in the engine before it took a step. */
  EndedFromOutside: "endedFromOutside",
  /** The instance gave the engine no answer in time, so nobody knows whether it waited for the Signal. */
  NoAnswer: "noAnswer",
  /** Anything else that a step after the Event failed with. */
  StepFailed: "stepFailed",
} as const;

export type SignalFailureReason = typeof SignalFailureReason[keyof typeof SignalFailureReason];

/**
 * A cause for which Signals of instances failed at the Event `elementId`: the instance that waited there waits on, or the
 * Process that it starts was not started. Whoever threw them went on and was told nothing. `elementId` is `null` alone for a
 * Process that may have had to start, since the engine lost its version and nobody knows which Signals start it, and for an
 * instance that may have waited, since it gave the engine no answer.
 */
export type PublicFailedSignal = DeepReadonly<{
  elementId: string | null;
  /** The version whose instance waited or whose Process was not started, `null` where nobody can tell it. */
  process: { processId: string; version: number } | null;
  reason: SignalFailureReason;
  /** How many receivers failed so, from the `first` to the `last` one. */
  count: number;
  first: string;
  last: string;
  /** The last of them; its instance is `null` where the platform has no record of it, and its Process where the engine did not keep the name. */
  receiver: { kind: "waits" | "mayWait"; instance: PublicProcessInstanceIdentity | null } | { kind: "start"; processId: string | null } | { kind: "mayStart" };
  /** The instance whose Signal the last one failed at, `null` where the platform has no record of it. */
  sender: PublicProcessInstanceIdentity | null;
}>;

/** What the engine says by itself; without its answer `known` is false and the rest empty. */
export type PublicEngineIngress = DeepReadonly<{
  known: boolean;
  /** Why it goes on with nothing. */
  stands: PublicEngineStand[];
  /** `null` where the engine keeps no such record any more, or gave no answer. */
  waiting: PublicWaitingRoom | null;
  /** The newest ones it remembers, the last one first. */
  cutSignals: PublicCutSignal[];
  /** The newest causes it remembers, the last one first. */
  failedSignals: PublicFailedSignal[];
  /** The Messages it refused because an instance did not answer, the last one first. */
  unansweredMessages: PublicUnansweredMessage[];
  /** Since when it counts those, which begins anew from time to time; `null` where nobody counts them. */
  unansweredSince: string | null;
}>;

/** Parts of one kind that stand for one reason, since the engine itself fails at them, at least five times in a row. */
export type PublicStandingEnginePart = DeepReadonly<{
  part: EnginePart;
  reason: FailingInstanceReason;
  /** How many of them were read. */
  count: number;
  /** Since when the first of them stands, as far as it is known; `null` where it is known of none. */
  since: string | null;
}>;

/** An instance whose step the engine itself fails to carry out, at least five times in a row. */
export type PublicFailingInstance = DeepReadonly<{
  instance: PublicProcessInstanceIdentity;
  /** Whether its start was not confirmed yet, so no list of instances shows it. */
  start: boolean;
  reason: FailingInstanceReason;
  /** Since when the step waits to be carried out, `null` where it is not known. */
  since: string | null;
}>;

/**
 * The instances the engine fails to carry on, the longest waiting first and those without a time last. `unnamed` counts the
 * ones of which the platform knows no instance, as an unconfirmed Message start; `more` says that there are others beyond these.
 * `engine` tells of the engine's own parts that stand so, apart from the instances and with a `more` of its own, and in
 * `ingress` what the engine says by itself.
 */
export type PublicFailingInstances = DeepReadonly<{
  instances: PublicFailingInstance[];
  unnamed: number;
  more: boolean;
  engine: { parts: PublicStandingEnginePart[]; more: boolean; ingress: PublicEngineIngress };
}>;

/** `engineUnanswered` (503): the engine, which alone knows them, did not tell them. */
export const FailingInstancesApiErrorCodes = [
  PublicApiErrorCode.InvalidRequest,
  PublicApiErrorCode.MethodNotAllowed,
  PublicApiErrorCode.Forbidden,
  PublicApiErrorCode.EngineUnanswered,
  PublicApiErrorCode.InternalFailure,
] as const;

const failingInstancesBasePath = "/api/v1/failing-instances";

export function failingInstancesPath(): string {
  return failingInstancesBasePath;
}

/** Whether the path is the collection's; a query on it is refused. */
export function matchFailingInstancesPath(pathAndQuery: string): boolean {
  const [pathname, query] = pathAndQuery.split("?", 2);
  if (pathname !== failingInstancesBasePath) return false;
  if (query !== undefined) throw new TypeError("the failing instances take no query");
  return true;
}

// Canonical instants compare as text in the order of time.
export function compareFailingInstances(left: PublicFailingInstance, right: PublicFailingInstance): number {
  return Number(left.since === null) - Number(right.since === null) || compareStrings(left.since ?? "", right.since ?? "") ||
    compareStrings(left.instance.processInstanceId, right.instance.processInstanceId);
}

const partOrder: readonly EnginePart[] = Object.values(EnginePart);
const causeOrder: readonly EngineStandCause[] = Object.values(EngineStandCause);
const failureReasons: readonly SignalFailureReason[] = Object.values(SignalFailureReason);
const reasonOrder: readonly FailingInstanceReason[] = Object.values(FailingInstanceReason);

/** The part most depends on first. */
export function compareStandingEngineParts(left: Pick<PublicStandingEnginePart, "part" | "reason">, right: Pick<PublicStandingEnginePart, "part" | "reason">): number {
  return partOrder.indexOf(left.part) - partOrder.indexOf(right.part) || reasonOrder.indexOf(left.reason) - reasonOrder.indexOf(right.reason);
}

export function decodePublicFailingInstances(value: unknown): PublicFailingInstances {
  const label = "failing instances";
  requireObject(value, label);
  requireExactKeys(value, label, ["engine", "instances", "more", "unnamed"]);
  const items = readOwn(value, "instances");
  if (!Array.isArray(items)) throw new TypeError(`${label}.instances must be an array`);
  const instances = Array.from(items, (item: unknown, index) => decodeFailingInstance(item, `${label}.instances[${index}]`));
  if (instances.some((instance, index) => index > 0 && compareFailingInstances(instances[index - 1]!, instance) >= 0)) {
    throw new TypeError(`${label}.instances must begin with the longest wait, in canonical strict order`);
  }
  return {
    instances,
    unnamed: requireNonnegativeSafeInteger(readOwn(value, "unnamed"), `${label}.unnamed`),
    more: requireBoolean(readOwn(value, "more"), `${label}.more`),
    engine: decodeStandingEngine(readOwn(value, "engine"), `${label}.engine`),
  };
}

export function decodeFailingInstancesApiResponse(
  value: unknown,
): PublicFailingInstances | PublicApiErrorResponse<typeof FailingInstancesApiErrorCodes[number]> {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error")
    ? decodePublicApiErrorResponse(value, FailingInstancesApiErrorCodes)
    : decodePublicFailingInstances(value);
}

function decodeStandingEngine(value: unknown, label: string): PublicFailingInstances["engine"] {
  requireObject(value, label);
  requireExactKeys(value, label, ["ingress", "more", "parts"]);
  const items = readOwn(value, "parts");
  if (!Array.isArray(items)) throw new TypeError(`${label}.parts must be an array`);
  const parts = Array.from(items, (item: unknown, index) => decodeStandingPart(item, `${label}.parts[${index}]`));
  if (parts.some((part, index) => index > 0 && compareStandingEngineParts(parts[index - 1]!, part) >= 0)) {
    throw new TypeError(`${label}.parts must be in canonical strict order`);
  }
  return { parts, more: requireBoolean(readOwn(value, "more"), `${label}.more`), ingress: decodeIngress(readOwn(value, "ingress"), `${label}.ingress`) };
}

function decodeIngress(value: unknown, label: string): PublicEngineIngress {
  requireObject(value, label);
  requireExactKeys(value, label, ["cutSignals", "failedSignals", "known", "stands", "unansweredMessages", "unansweredSince", "waiting"]);
  const known = requireBoolean(readOwn(value, "known"), `${label}.known`);
  const items = readOwn(value, "stands");
  if (!Array.isArray(items)) throw new TypeError(`${label}.stands must be an array`);
  const stands = Array.from(items, (item: unknown, index): PublicEngineStand => {
    const at = `${label}.stands[${index}]`;
    requireObject(item, at);
    const cause = causeOrder.find((one) => one === readOwn(item, "cause"));
    if (cause === undefined) throw new TypeError(`${at}.cause is not public`);
    if (cause === EngineStandCause.InstanceSilent) {
      requireExactKeys(item, at, ["asked", "cause", "instance", "message", "others", "since"]);
      const asked = Object.values(InstanceAsk).find((one) => one === readOwn(item, "asked"));
      if (asked === undefined) throw new TypeError(`${at}.asked is not public`);
      return { cause, since: decodeCanonicalUtcInstant(readOwn(item, "since"), `${at}.since`), asked, instance: decodeNamed(readOwn(item, "instance"), `${at}.instance`),
        others: requireNonnegativeSafeInteger(readOwn(item, "others"), `${at}.others`), message: decodeToldMessage(readOwn(item, "message"), `${at}.message`) };
    }
    requireExactKeys(item, at, ["cause", "since"]);
    return { cause, since: decodeSince(readOwn(item, "since"), at) };
  });
  const waiting = readOwn(value, "waiting") === null ? null : decodeWaitingRoom(readOwn(value, "waiting"), `${label}.waiting`);
  const cuts = readOwn(value, "cutSignals");
  if (!Array.isArray(cuts)) throw new TypeError(`${label}.cutSignals must be an array`);
  const cutSignals = Array.from(cuts, (item: unknown, index) => decodeCutSignal(item, `${label}.cutSignals[${index}]`));
  if (cutSignals.some(({ at }, index) => index > 0 && cutSignals[index - 1]!.at < at)) throw new TypeError(`${label}.cutSignals must begin with the last one`);
  const failures = readOwn(value, "failedSignals");
  if (!Array.isArray(failures)) throw new TypeError(`${label}.failedSignals must be an array`);
  const failedSignals = Array.from(failures, (item: unknown, index) => decodeFailedSignal(item, `${label}.failedSignals[${index}]`));
  if (failedSignals.some(({ last }, index) => index > 0 && failedSignals[index - 1]!.last < last)) throw new TypeError(`${label}.failedSignals must begin with the last one`);
  const unansweredMessages = decodeUnansweredMessages(readOwn(value, "unansweredMessages"), `${label}.unansweredMessages`);
  const unansweredSince = decodeInstantOrNull(readOwn(value, "unansweredSince"), `${label}.unansweredSince`);
  if (unansweredSince === null && unansweredMessages.length > 0) throw new TypeError(`${label}.unansweredMessages must tell since when they are counted`);
  if (!known && (stands.length > 0 || waiting !== null || cutSignals.length > 0 || failedSignals.length > 0 || unansweredSince !== null)) throw new TypeError(`${label} tells what it does not know`);
  if (stands.some(({ cause }, index) => index > 0 && causeOrder.indexOf(stands[index - 1]!.cause) >= causeOrder.indexOf(cause))) {
    throw new TypeError(`${label}.stands must be in canonical strict order`);
  }
  return { known, stands, waiting, cutSignals, failedSignals, unansweredMessages, unansweredSince };
}

function decodeUnansweredMessages(value: unknown, label: string): PublicEngineIngress["unansweredMessages"] {
  if (!Array.isArray(value) || value.length > unansweredMessagesShown) throw new TypeError(`${label} must be an array of at most ${unansweredMessagesShown}`);
  const lines = Array.from(value, (item: unknown, index) => decodeUnansweredMessage(item, `${label}[${index}]`));
  if (lines.some(({ last }, index) => index > 0 && lines[index - 1]!.last < last)) throw new TypeError(`${label} must begin with the last one`);
  return lines;
}

function decodeUnansweredMessage(value: unknown, label: string): PublicUnansweredMessage {
  requireObject(value, label);
  requireExactKeys(value, label, ["answered", "first", "instance", "last", "messageId", "process", "refused"]);
  const [first, last] = [decodeCanonicalUtcInstant(readOwn(value, "first"), `${label}.first`), decodeCanonicalUtcInstant(readOwn(value, "last"), `${label}.last`)];
  if (last < first) throw new TypeError(`${label}.last must not be before its first`);
  const answered = decodeInstantOrNull(readOwn(value, "answered"), `${label}.answered`);
  if (answered !== null && answered < last) throw new TypeError(`${label}.answered must not be before its last`);
  return {
    instance: decodeNamed(readOwn(value, "instance"), `${label}.instance`), process: decodeProcessVersion(readOwn(value, "process"), `${label}.process`),
    messageId: decodeMessageId(readOwn(value, "messageId"), `${label}.messageId`), refused: requirePositiveSafeInteger(readOwn(value, "refused"), `${label}.refused`), first, last, answered,
  };
}

function decodeToldMessage(value: unknown, label: string): PublicToldMessage | null {
  if (value === null) return null;
  requireObject(value, label);
  requireExactKeys(value, label, ["messageId", "process"]);
  return { process: decodeProcessVersion(readOwn(value, "process"), `${label}.process`), messageId: decodeMessageId(readOwn(value, "messageId"), `${label}.messageId`) };
}

function decodeMessageId(value: unknown, label: string): string | null {
  return value === null ? null : requireString(value, label);
}

function decodeInstantOrNull(value: unknown, label: string): string | null {
  return value === null ? null : decodeCanonicalUtcInstant(value, label);
}

function decodeWaitingRoom(value: unknown, label: string): PublicWaitingRoom {
  requireObject(value, label);
  requireExactKeys(value, label, ["addresses", "instances"]);
  return { instances: decodeRoom(readOwn(value, "instances"), `${label}.instances`), addresses: decodeRoom(readOwn(value, "addresses"), `${label}.addresses`) };
}

function decodeRoom(value: unknown, label: string): PublicRoom {
  requireObject(value, label);
  requireExactKeys(value, label, ["held", "limit"]);
  return {
    held: requireNonnegativeSafeInteger(readOwn(value, "held"), `${label}.held`),
    limit: requirePositiveSafeInteger(readOwn(value, "limit"), `${label}.limit`),
  };
}

function decodeCutSignal(value: unknown, label: string): PublicCutSignal {
  requireObject(value, label);
  requireExactKeys(value, label, ["at", "instance", "reached"]);
  return {
    at: decodeCanonicalUtcInstant(readOwn(value, "at"), `${label}.at`),
    instance: decodeNamed(readOwn(value, "instance"), `${label}.instance`),
    reached: requireNonnegativeSafeInteger(readOwn(value, "reached"), `${label}.reached`),
  };
}

function decodeFailedSignal(value: unknown, label: string): PublicFailedSignal {
  requireObject(value, label);
  requireExactKeys(value, label, ["count", "elementId", "first", "last", "process", "reason", "receiver", "sender"]);
  const reason = failureReasons.find((one) => one === readOwn(value, "reason"));
  if (reason === undefined) throw new TypeError(`${label}.reason is not public`);
  const [first, last] = [decodeCanonicalUtcInstant(readOwn(value, "first"), `${label}.first`), decodeCanonicalUtcInstant(readOwn(value, "last"), `${label}.last`)];
  if (last < first) throw new TypeError(`${label}.last must not be before its first`);
  const receiver = decodeSignalReceiver(readOwn(value, "receiver"), `${label}.receiver`);
  const elementId = readOwn(value, "elementId");
  if ((elementId === null) !== (receiver.kind === "mayStart" || receiver.kind === "mayWait")) {
    throw new TypeError(`${label}.elementId must be missing for a version that the engine lost and an instance that gave no answer alone`);
  }
  return {
    elementId: elementId === null ? null : requireString(elementId, `${label}.elementId`), process: decodeProcessVersion(readOwn(value, "process"), `${label}.process`), reason, first, last,
    count: requirePositiveSafeInteger(readOwn(value, "count"), `${label}.count`),
    receiver,
    sender: decodeNamed(readOwn(value, "sender"), `${label}.sender`),
  };
}

function decodeProcessVersion(value: unknown, label: string): PublicFailedSignal["process"] {
  if (value === null) return null;
  requireObject(value, label);
  requireExactKeys(value, label, ["processId", "version"]);
  return { processId: requireString(readOwn(value, "processId"), `${label}.processId`), version: requirePositiveSafeInteger(readOwn(value, "version"), `${label}.version`) };
}

function decodeSignalReceiver(value: unknown, label: string): PublicFailedSignal["receiver"] {
  requireObject(value, label);
  const kind = readOwn(value, "kind");
  if (kind === "waits" || kind === "mayWait") {
    requireExactKeys(value, label, ["instance", "kind"]);
    return { kind, instance: decodeNamed(readOwn(value, "instance"), `${label}.instance`) };
  }
  if (kind === "mayStart") {
    requireExactKeys(value, label, ["kind"]);
    return { kind: "mayStart" };
  }
  requireExactKeys(value, label, ["kind", "processId"]);
  if (kind !== "start") throw new TypeError(`${label}.kind is not public`);
  const processId = readOwn(value, "processId");
  return { kind: "start", processId: processId === null ? null : requireString(processId, `${label}.processId`) };
}

function decodeNamed(instance: unknown, label: string): PublicProcessInstanceIdentity | null {
  return instance === null ? null : decodePublicProcessInstanceIdentity(instance, label);
}

function decodeStandingPart(value: unknown, label: string): PublicStandingEnginePart {
  requireObject(value, label);
  requireExactKeys(value, label, ["count", "part", "reason", "since"]);
  const part = partOrder.find((known) => known === readOwn(value, "part"));
  if (part === undefined) throw new TypeError(`${label}.part is not public`);
  const count = requireNonnegativeSafeInteger(readOwn(value, "count"), `${label}.count`);
  if (count === 0) throw new TypeError(`${label}.count must be positive`);
  return { part, count, ...decodeStanding(value, label) };
}

function decodeFailingInstance(value: unknown, label: string): PublicFailingInstance {
  requireObject(value, label);
  requireExactKeys(value, label, ["instance", "reason", "since", "start"]);
  return {
    instance: decodePublicProcessInstanceIdentity(readOwn(value, "instance"), `${label}.instance`),
    start: requireBoolean(readOwn(value, "start"), `${label}.start`),
    ...decodeStanding(value, label),
  };
}

function decodeStanding(value: object, label: string): Pick<PublicFailingInstance, "reason" | "since"> {
  const reason = reasonOrder.find((known) => known === readOwn(value, "reason"));
  if (reason === undefined) throw new TypeError(`${label}.reason is not public`);
  return { reason, since: decodeSince(readOwn(value, "since"), label) };
}

function decodeSince(value: unknown, label: string): string | null {
  return decodeInstantOrNull(value, `${label}.since`);
}
