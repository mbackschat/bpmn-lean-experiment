import { serializeCanonicalJsonValue } from "./canonical-json.js";
import { readOwn, requireExactKeys, requireNonemptyString, requireObject, requireString } from "./decoder-primitives.js";
import type { UnnamedEntries } from "./decoder-primitives.js";
import { InvalidBusinessKeyError, requireBusinessKey } from "./definition-start-command.js";
import { decodeEngineRefusal } from "./engine-refusals.js";
import type { EngineRefusal } from "./engine-refusals.js";
import type { VariableBinding } from "./execution-publications.js";
import {
  decodeMessageInstance, decodeSentHead, decodeSentPage, isFinalSendResult, isSendText, refusedSend, requireSendBindings, requireSendMembers, requireSendName, sendAgainSeconds, sendPaths,
} from "./sent-commands.js";
import type { MessageInstance, OpenSendResult, SentPlace } from "./sent-commands.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

export {
  InvalidSendRequestError as InvalidSendMessageRequestError, SendApiErrorCodes as SentMessageApiErrorCodes, listedNameLength as listedMessageNameLength,
  maximumSendIdentifierLength as maximumMessageCommandIdLength, sendAgainSeconds as sentMessageRetrySeconds, sentPageSize as sentMessagesPageSize,
} from "./sent-commands.js";
export type { SentPlace as SentMessagePlace } from "./sent-commands.js";

/**
 * Whom a Message may reach. `waiting`: an instance that waits for it. `start`: a process that begins with it, which looks at no waiting
 * instance. `waitingOrStart`: an instance that waits, and where none does a process, as CIB Seven correlates. There is no default, since
 * one would start a process for a sender who meant an instance, or none for the other.
 */
export const messageReceivers = ["waitingOrStart", "waiting", "start"] as const;
export type MessageReceivers = typeof messageReceivers[number];

/**
 * A Message sent by its name. The names of each list ascend strictly, as those of a start. An instance receives it only where everything
 * given agrees: `businessKey`, which a process that the Message starts gets as its own, `processInstanceId`, taken with `waiting` only, and
 * the values of `match`, variables of the instance, and `matchLocal`, variables of the waiting step itself. Neither list goes with `start`
 * nor takes a list of texts. `variables` are given to the receiver.
 *
 * Two requests are the same where the members they give are equal, whatever the order and the spaces of the JSON. A member that is left
 * out is not the same as one that is empty.
 */
export type SendMessageRequest = Readonly<{
  name: string;
  receivers: MessageReceivers;
  businessKey?: string;
  processInstanceId?: string;
  match?: readonly VariableBinding[];
  matchLocal?: readonly VariableBinding[];
  variables?: readonly VariableBinding[];
}>;

/** The most bytes of a request. */
export const sendMessageRequestByteLimit = 64 * 1_024;

/**
 * What became of a Message. Nothing changed in an instance under any kind but `delivered`, `started`, `undecided` and
 * `mayHaveBeenDelivered`.
 *
 * `delivered` and `started`: done and stored by the engine. `signalsUnderWay` stands there where the Signals of that step were still on
 * their way when this was answered; the engine brings them to their end by itself, and the answer of a command that stands does not change.
 * `noLongerWaiting`: the one instance that matched went on or ended before the Message reached it. `instanceFull`: it still waits, but had
 * done as much as it may at one stretch. `instanceSilent`: an instance that may be waiting does not answer. `refused`: the same content will
 * not work. `engineUnable`: nobody received it for a reason that lies in the engine, so the same content can succeed under a new identifier,
 * for some codes only after whoever runs the engine acted. `undecided`: nobody knows yet, and the platform does not send it
 * again by itself. `notTaken`: the engine had no room at that moment. `operatorNeeded`: the engine cannot
 * decide before whoever runs it acts. `mayHaveBeenDelivered`: nobody will find out any more, and it is not sent again.
 */
export type MessageResult =
  | Readonly<{ kind: "delivered" | "started"; instance: MessageInstance; signalsUnderWay?: true }>
  | Readonly<{ kind: "noReceiver" | "severalReceivers" }>
  | Readonly<{ kind: "noLongerWaiting" | "instanceFull"; instance: MessageInstance }>
  | Readonly<{ kind: "instanceSilent" | "mayHaveBeenDelivered"; instance: MessageInstance | null }>
  | Readonly<{ kind: "refused"; instance: MessageInstance | null; refusal: EngineRefusal }>
  | Readonly<{ kind: "engineUnable"; code: string }>
  | OpenSendResult;

export type FinalMessageResult = Exclude<MessageResult, OpenSendResult>;

/** The answer to a sent Message and to the question for it, under every status that `sentMessageAnswer` gives. `sentAt` is when the platform first took it. */
export type SentMessage = Readonly<{
  commandId: string;
  sentAt: string;
  name: string;
  receivers: MessageReceivers;
  result: MessageResult;
}>;

/** One of the Messages sent last, with the person who sent it. Of a name that is longer than `listedMessageNameLength` characters only these are given, and "\u2026". One without an answer is `undecided`. */
export type ListedMessage = SentMessage & Readonly<{ sentBy: string; businessKey: string | null }>;

/** The Messages sent last, the last one first. `unnamed` counts those of this page whose record cannot be read, and `next` is `null` where no older ones are. */
export type PublicSentMessages = Readonly<{ messages: readonly ListedMessage[]; next: SentPlace | null }> & UnnamedEntries;

/**
 * The HTTP status of a Message's answer, whose body is a `SentMessage` under each of them. Only a Message that did something has one of
 * success, so that a program that reads the status alone takes no other for it. A 503 with a pause asks for the same request again, which is
 * safe; one without waits for a person. After a 409 or a 422 only a new identifier can end otherwise.
 */
export function sentMessageAnswer(result: MessageResult): Readonly<{ status: 200 | 409 | 422 | 503; retryAfterSeconds?: number }> {
  switch (result.kind) {
    case "delivered":
    case "started":
      return { status: 200 };
    case "noReceiver":
    case "severalReceivers":
    case "noLongerWaiting":
    case "instanceFull":
    case "instanceSilent":
    case "engineUnable":
      return { status: 409 };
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

export function isFinalMessageResult(result: MessageResult): result is FinalMessageResult {
  return isFinalSendResult<FinalMessageResult>(result);
}

const members = ["name", "receivers", "businessKey", "processInstanceId", "match", "matchLocal", "variables"];

/** What CIB Seven calls it, and what a sender does here. One left out in silence could bring a payment to the wrong order. */
const cibMembers: Readonly<Record<string, string>> = {
  messageName: 'Here it is "name".',
  correlationKeys: 'Here it is "match", a list of names and values.',
  localCorrelationKeys: 'Here it is "matchLocal", a list of names and values.',
  processVariables: 'Here it is "variables", a list of names and values.',
  processVariablesLocal: 'The platform has no such member: leave it out, and give values with "variables".',
  processVariablesToTriggeredScope: 'The platform has no such member: leave it out, and give values with "variables".',
  all: "The platform has no such member: a Message reaches one receiver, so send one for each.",
  tenantId: "The platform has no such member, since it has no tenants: leave it out.",
  withoutTenantId: "The platform has no such member, since it has no tenants: leave it out.",
  resultEnabled: "The platform has no such member: leave it out, every answer tells the instance.",
  variablesInResultEnabled: "The platform has no such member: leave it out, and read the variables on the page of the instance.",
};

/** Reads a request as it was given. What it refuses, `InvalidSendRequestError` tells in a sentence. */
export function decodeSendMessageRequest(value: unknown): SendMessageRequest {
  const request = requireSendMembers(value, "Message", members, cibMembers);
  const given = (member: string): boolean => Object.hasOwn(request, member);
  const { receivers } = request;
  const name = requireSendName(request.name, "Message");
  if (!isReceivers(receivers)) throw refusedSend('"receivers" must be "waitingOrStart", "waiting" or "start".');
  const businessKey = given("businessKey") ? { businessKey: readBusinessKey(request.businessKey) } : {};
  if (given("processInstanceId")) {
    if (!isSendText(request.processInstanceId)) throw refusedSend('"processInstanceId" must be the identifier of an instance.');
    if (receivers !== "waiting") throw refusedSend('"processInstanceId" is taken only where "receivers" is "waiting", so that no process starts in place of that instance.');
  }
  const lists: Record<string, readonly VariableBinding[]> = {};
  for (const member of ["match", "matchLocal", "variables"] as const) {
    if (!given(member)) continue;
    const isMatched = member !== "variables";
    if (isMatched && receivers === "start") throw refusedSend(`"${member}" is not taken where "receivers" is "start": it looks for an instance that waits.`);
    const list = requireSendBindings(member, request[member]);
    const texts = isMatched ? list.findIndex(({ value: { kind } }) => kind === "stringList") : -1;
    if (texts >= 0) throw refusedSend(`${member}[${texts}] is a list of texts, by which no instance is found. Match on a text, a whole number, yes or no, or nothing.`);
    lists[member] = list;
  }
  return {
    name, receivers,
    ...businessKey,
    ...isSendText(request.processInstanceId) ? { processInstanceId: request.processInstanceId } : {},
    ...lists,
  };
}

/** The one form of a request, by which a repeat is told from another Message. */
export function serializeSendMessageRequest(request: SendMessageRequest): Uint8Array {
  return serializeCanonicalJsonValue(decodeSendMessageRequest(request));
}

export function decodeSentMessage(value: unknown): SentMessage {
  const label = "a sent Message";
  requireObject(value, label);
  requireExactKeys(value, label, messageMembers);
  return readMessage(value, label);
}

export function decodePublicSentMessages(value: unknown): PublicSentMessages {
  const label = "the sent Messages";
  const { listed, ...rest } = decodeSentPage(value, label, "messages", (each, one): ListedMessage => {
    requireExactKeys(each, one, [...messageMembers, "businessKey", "sentBy"]);
    const businessKey = readOwn(each, "businessKey");
    return { ...readMessage(each, one), sentBy: requireNonemptyString(readOwn(each, "sentBy"), `${one}.sentBy`), businessKey: businessKey === null ? null : requireString(businessKey, `${one}.businessKey`) };
  });
  return { messages: listed, ...rest };
}

const messageMembers = ["commandId", "name", "receivers", "result", "sentAt"];

function readMessage(value: object, label: string): SentMessage {
  const receivers = readOwn(value, "receivers");
  if (!isReceivers(receivers)) throw new UndecodableValueError(`${label}.receivers is not public`);
  return { ...decodeSentHead(value, label), receivers, result: decodeMessageResult(readOwn(value, "result")) };
}

export function decodeMessageResult(value: unknown): MessageResult {
  const label = "a Message's result";
  requireObject(value, label);
  const kind = readOwn(value, "kind");
  const exactly = (...keys: readonly string[]): void => { requireExactKeys(value, label, ["kind", ...keys]); };
  const instance = (): MessageInstance => decodeMessageInstance(readOwn(value, "instance"), `${label}.instance`);
  const instanceOrNone = (): MessageInstance | null => readOwn(value, "instance") === null ? null : instance();
  switch (kind) {
    case "delivered":
    case "started": {
      const isOpen = Object.hasOwn(value, "signalsUnderWay");
      exactly("instance", ...isOpen ? ["signalsUnderWay"] : []);
      if (isOpen && readOwn(value, "signalsUnderWay") !== true) throw new UndecodableValueError(`${label}.signalsUnderWay must be true`);
      return { kind, instance: instance(), ...isOpen ? { signalsUnderWay: true } : {} };
    }
    case "noReceiver":
    case "severalReceivers":
    case "undecided":
      exactly();
      return { kind };
    case "noLongerWaiting":
    case "instanceFull":
      exactly("instance");
      return { kind, instance: instance() };
    case "instanceSilent":
    case "mayHaveBeenDelivered":
      exactly("instance");
      return { kind, instance: instanceOrNone() };
    case "refused":
      exactly("instance", "refusal");
      return { kind, instance: instanceOrNone(), refusal: decodeEngineRefusal(readOwn(value, "refusal"), `${label}.refusal`) };
    case "engineUnable":
    case "notTaken":
    case "operatorNeeded":
      exactly("code");
      return { kind, code: requireNonemptyString(readOwn(value, "code"), `${label}.code`) };
    default:
      throw new UndecodableValueError(`${label}.kind is not public`);
  }
}

function isReceivers(value: unknown): value is MessageReceivers {
  return messageReceivers.some((each) => each === value);
}

function readBusinessKey(value: unknown): string {
  try {
    return requireBusinessKey(value);
  } catch (error: unknown) {
    throw error instanceof InvalidBusinessKeyError ? refusedSend(error.message) : error;
  }
}

/** The address of the Messages sent last, or of those before the place that a page named as its `next`, and that of the one that an identifier names: a `PUT` sends it, and a `GET` asks what became of it. */
export const { list: sentMessagesPath, matchList: matchSentMessagesPath, one: sentMessagePath, matchOne: matchSentMessagePath } = sendPaths("/api/v1/messages");
