import { serializeCanonicalJsonValue } from "./canonical-json.js";
import { readOwn, requireArray, requireExactKeys, requireNonemptyString, requireNullableNonemptyString, requireObject } from "./decoder-primitives.js";
import type { UnnamedEntries } from "./decoder-primitives.js";
import { decodeEngineRefusal } from "./engine-refusals.js";
import type { EngineRefusal } from "./engine-refusals.js";
import type { VariableBinding } from "./execution-publications.js";
import { decodeMessageInstance, decodeSentHead, decodeSentPage, isFinalSendResult, requireSendBindings, requireSendMembers, requireSendName, sendAgainSeconds, sendPaths } from "./sent-commands.js";
import type { MessageInstance, OpenSendResult, SentPlace } from "./sent-commands.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

/**
 * A Signal sent by its name, to every instance that waits for it and every process whose newest version begins with it. A model deployed
 * under the BPMN profile tells its Signals apart by their own identifiers and no name ever reaches it. `variables` are given to every
 * receiver, their names ascending strictly. Two requests are the same as two for a Message are.
 */
export type SendSignalRequest = Readonly<{ name: string; variables?: readonly VariableBinding[] }>;

/** How many of those that failed the list of Signals names for each, and every answer at least. */
export const listedFailedReceivers = 20;

/**
 * How many bytes of JSON those that failed may take in the answer to one Signal. It names everybody whom the engine's own answer names, which
 * takes 192 KiB at most: here an instance stands with its host and so with two identities, in less than twice the bytes.
 */
export const failedReceiversByteLimit = 393_216;

/** The codes by which the engine ends a Signal because of its many receivers, whichever of its limits it met first. */
export const fanOutCutCodes: readonly string[] = Object.freeze(["population-cascade-bound", "host.population.fanOutCapacity", "host.population.historyBudget"]);

/** Somebody whom the Signal did not move on: the instance, which waits on, or the process that did not begin, by its start Event. */
export type FailedReceiver = Readonly<{ refusal: EngineRefusal }> & (
  | Readonly<{ instance: MessageInstance; startEventId: null }>
  | Readonly<{ instance: null; startEventId: string }>
);

/**
 * What became of a Signal. Only under `broadcast`, `undecided` and `mayHaveBeenDelivered` can it have reached somebody.
 *
 * `broadcast`: done and stored by the engine, which counts with its receivers those whom their own Signals reached. Nobody at all is such an
 * end too: a Signal is kept for nobody, and that none was there proves not that none waited. `noLongerWaiting` went on or ended before it came
 * to them, `failed` stayed as they were, and each of the others moved all the same. `failedReceivers` names all of them for whom
 * `failedReceiversByteLimit` has room, in the list of Signals only `listedFailedReceivers`, so those not named are the difference to `failed`.
 * `cutShort`: a command reaches 1,000 at most, and fewer where the identifiers are long or many fail, and these were more, or became more with
 * the Signals of its receivers, so others were left out, whom the engine neither counts nor names, and one of `failed` stands for its end. A new
 * Signal comes to those who failed in the same order, so it may get no further before they are corrected or ended. `startsNotAsked`
 * processes may begin with a Signal that a receiver sent and could not be asked, since the engine has lost their versions; where it met such a one
 * for this Signal itself, nobody was reached (`engineUnable`).
 * `tooManyReceivers`: more than that at the outset, so nobody was reached. The other kinds are those of a Message.
 */
export type SignalResult =
  | Readonly<{
      kind: "broadcast"; delivered: number; started: number; noLongerWaiting: number; failed: number; failedReceivers: readonly FailedReceiver[]; cutShort: boolean; startsNotAsked: number;
    }>
  | Readonly<{ kind: "tooManyReceivers" | "instanceSilent" | "mayHaveBeenDelivered" }>
  | Readonly<{ kind: "refused"; refusal: EngineRefusal }>
  | Readonly<{ kind: "engineUnable"; code: string }>
  | OpenSendResult;

export type FinalSignalResult = Exclude<SignalResult, OpenSendResult>;

/** The answer to a sent Signal and to the question for it, under every status that `sentSignalAnswer` gives. `sentAt` is when the platform first took it. */
export type SentSignal = Readonly<{ commandId: string; sentAt: string; name: string; result: SignalResult }>;

/** One of the Signals sent last, as `ListedMessage` is one of the Messages. */
export type ListedSignal = SentSignal & Readonly<{ sentBy: string }>;

export type PublicSentSignals = Readonly<{ signals: readonly ListedSignal[]; next: SentPlace | null }> & UnnamedEntries;

/** The HTTP status of a Signal's answer, whose body is a `SentSignal` under each of them. What it says of a repeat holds as for `sentMessageAnswer`. */
export function sentSignalAnswer(result: SignalResult): Readonly<{ status: 200 | 409 | 422 | 503; retryAfterSeconds?: number }> {
  switch (result.kind) {
    case "broadcast":
      return { status: 200 };
    case "instanceSilent":
    case "engineUnable":
      return { status: 409 };
    case "tooManyReceivers":
    case "refused":
      return { status: 422 };
    case "undecided":
    case "notTaken":
      return { status: 503, retryAfterSeconds: sendAgainSeconds };
    case "operatorNeeded":
    case "mayHaveBeenDelivered":
      return { status: 503 };
  }
}

export function isFinalSignalResult(result: SignalResult): result is FinalSignalResult {
  return isFinalSendResult<FinalSignalResult>(result);
}

const reachesAll = "A Signal reaches everybody who waits for it and every process that begins with it";
const noTenants = `The platform has no tenants. ${reachesAll}: leave the member out only if that is meant.`;
const ofMessages = `Only a Message takes it. ${reachesAll}.`;

/** What a sender does here who means fewer receivers. A member left out in silence would turn a Signal for one into one for all. */
const narrowingMembers: Readonly<Record<string, string>> = {
  executionId: `${reachesAll}, never one execution alone. To reach one instance, send a Message, for which its model has to wait.`,
  tenantId: noTenants,
  withoutTenantId: noTenants,
  receivers: ofMessages,
  processInstanceId: ofMessages,
  businessKey: ofMessages,
  match: ofMessages,
  matchLocal: ofMessages,
};

/** Reads a request as it was given. What it refuses, `InvalidSendRequestError` tells in a sentence. */
export function decodeSendSignalRequest(value: unknown): SendSignalRequest {
  const request = requireSendMembers(value, "Signal", ["name", "variables"], narrowingMembers);
  return {
    name: requireSendName(request.name, "Signal"),
    ...Object.hasOwn(request, "variables") ? { variables: requireSendBindings("variables", request.variables) } : {},
  };
}

/** The one form of a request, by which a repeat is told from another Signal. */
export function serializeSendSignalRequest(request: SendSignalRequest): Uint8Array {
  return serializeCanonicalJsonValue(decodeSendSignalRequest(request));
}

const signalMembers = ["commandId", "name", "result", "sentAt"];

export function decodeSentSignal(value: unknown): SentSignal {
  const label = "a sent Signal";
  requireObject(value, label);
  requireExactKeys(value, label, signalMembers);
  return readSignal(value, label);
}

export function decodePublicSentSignals(value: unknown): PublicSentSignals {
  const { listed, ...rest } = decodeSentPage(value, "the sent Signals", "signals", (each, one): ListedSignal => {
    requireExactKeys(each, one, [...signalMembers, "sentBy"]);
    const signal = readSignal(each, one);
    if (signal.result.kind === "broadcast" && signal.result.failedReceivers.length > listedFailedReceivers) throw new UndecodableValueError(`${one} names more than a list does`);
    return { ...signal, sentBy: requireNonemptyString(readOwn(each, "sentBy"), `${one}.sentBy`) };
  });
  return { signals: listed, ...rest };
}

function readSignal(value: object, label: string): SentSignal {
  return { ...decodeSentHead(value, label), result: decodeSignalResult(readOwn(value, "result")) };
}

const counts = ["delivered", "started", "noLongerWaiting", "failed", "startsNotAsked"] as const;

export function decodeSignalResult(value: unknown): SignalResult {
  const label = "a Signal's result";
  requireObject(value, label);
  const kind = readOwn(value, "kind");
  const exactly = (...keys: readonly string[]): void => { requireExactKeys(value, label, ["kind", ...keys]); };
  switch (kind) {
    case "broadcast": {
      exactly(...counts, "failedReceivers", "cutShort");
      const [delivered = 0, started = 0, noLongerWaiting = 0, failed = 0, startsNotAsked = 0] = counts.map((member) => requireCount(readOwn(value, member), `${label}.${member}`));
      const failedReceivers = requireArray(readOwn(value, "failedReceivers"), `${label}.failedReceivers`).map((each, index) => decodeFailedReceiver(each, `${label}.failedReceivers[${index}]`));
      if (failedReceivers.length > failed || failedReceivers.length < Math.min(failed, listedFailedReceivers)) throw new UndecodableValueError(`${label}.failedReceivers names more or fewer than an answer does of ${failed}`);
      const cutShort = readOwn(value, "cutShort");
      if (typeof cutShort !== "boolean") throw new UndecodableValueError(`${label}.cutShort must be a boolean`);
      return { kind, delivered, started, noLongerWaiting, failed, failedReceivers, cutShort, startsNotAsked };
    }
    case "tooManyReceivers":
    case "instanceSilent":
    case "mayHaveBeenDelivered":
    case "undecided":
      exactly();
      return { kind };
    case "refused":
      exactly("refusal");
      return { kind, refusal: decodeEngineRefusal(readOwn(value, "refusal"), `${label}.refusal`) };
    case "engineUnable":
    case "notTaken":
    case "operatorNeeded":
      exactly("code");
      return { kind, code: requireNonemptyString(readOwn(value, "code"), `${label}.code`) };
    default:
      throw new UndecodableValueError(`${label}.kind is not public`);
  }
}

function decodeFailedReceiver(value: unknown, label: string): FailedReceiver {
  requireObject(value, label);
  requireExactKeys(value, label, ["instance", "refusal", "startEventId"]);
  const refusal = decodeEngineRefusal(readOwn(value, "refusal"), `${label}.refusal`);
  const instance = readOwn(value, "instance");
  const startEventId = requireNullableNonemptyString(readOwn(value, "startEventId"), `${label}.startEventId`);
  if (instance === null && startEventId !== null) return { instance, startEventId, refusal };
  if (instance !== null && startEventId === null) return { instance: decodeMessageInstance(instance, `${label}.instance`), startEventId, refusal };
  throw new UndecodableValueError(`${label} must name either an instance or a start Event`);
}

function requireCount(value: unknown, label: string): number {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) throw new UndecodableValueError(`${label} must be a natural number`);
  return value;
}

/** The addresses of Signals, as those of Messages (`sentMessagesPath`). */
export const { list: sentSignalsPath, matchList: matchSentSignalsPath, one: sentSignalPath, matchOne: matchSentSignalPath } = sendPaths("/api/v1/signals");
