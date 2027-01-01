import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import { serializeCanonicalJsonValue } from "./canonical-json.js";
import { readOwn, requireArray, requireExactKeys, requireListKeys, requireNonemptyString, requireNullableNonemptyString, requireObject, requireString } from "./decoder-primitives.js";
import type { UnnamedEntries } from "./decoder-primitives.js";
import { InvalidBusinessKeyError, requireBusinessKey, requireVariableBindings } from "./definition-start-command.js";
import { LegacyPublicApiErrorCodes, PublicApiErrorCode } from "./definitions.js";
import { decodeEngineRefusal } from "./engine-refusals.js";
import type { EngineRefusal } from "./engine-refusals.js";
import type { VariableBinding } from "./execution-publications.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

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

/** How many characters the identifier of a sent Message has at most. */
export const maximumMessageCommandIdLength = 255;

/** The instance that waited or was started, and the one that no other called, which has a page of its own, `null` where the engine did not tell it in time. */
export type MessageInstance = Readonly<{ processInstanceId: string; hostingProcessInstanceId: string | null }>;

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
  // Those after which the same request is sent again stand apart, so that the type of the final ones can leave them out.
  | Readonly<{ kind: "undecided" }>
  | Readonly<{ kind: "notTaken" | "operatorNeeded"; code: string }>;

/** A result after which the same request is never sent again: it is answered with this for as long as the platform keeps it. */
export type FinalMessageResult = Exclude<MessageResult, { kind: "undecided" | "notTaken" | "operatorNeeded" }>;

/** The answer to a sent Message and to the question for it, under every status that `sentMessageAnswer` gives. `sentAt` is when the platform first took it. */
export type SentMessage = Readonly<{
  commandId: string;
  sentAt: string;
  name: string;
  receivers: MessageReceivers;
  result: MessageResult;
}>;

/** A Message's place among those sent last, which the next page goes on from. */
export type SentMessagePlace = Readonly<Pick<SentMessage, "sentAt" | "commandId">>;

/** One of the Messages sent last, with the person who sent it. Of a name that is longer than `listedMessageNameLength` characters only these are given, and "\u2026". One without an answer is `undecided`. */
export type ListedMessage = SentMessage & Readonly<{ sentBy: string; businessKey: string | null }>;

/** The Messages sent last, the last one first. `unnamed` counts those of this page whose record cannot be read, and `next` is `null` where no older ones are. */
export type PublicSentMessages = Readonly<{ messages: readonly ListedMessage[]; next: SentMessagePlace | null }> & UnnamedEntries;

export const sentMessagesPageSize = 50;
export const listedMessageNameLength = 200;

/** Besides the ordinary codes: `conflict` for an identifier that belongs to another Message or person, `forbidden` for a person who may not send this. */
export const SentMessageApiErrorCodes = [...LegacyPublicApiErrorCodes, PublicApiErrorCode.Forbidden] as const;

/** The pause before the same request is sent again, in seconds: the `Retry-After` of an answer that names one. */
export const sentMessageRetrySeconds = 5;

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
      return { status: 503, retryAfterSeconds: sentMessageRetrySeconds };
    case "operatorNeeded":
    case "mayHaveBeenDelivered":
      return { status: 503 };
  }
}

export function isFinalMessageResult(result: MessageResult): result is FinalMessageResult {
  return result.kind !== "undecided" && result.kind !== "notTaken" && result.kind !== "operatorNeeded";
}

/** A request that nothing was sent for. Its message is a sentence for whoever wrote the sender, and quotes no value. */
export class InvalidSendMessageRequestError extends TypeError {
  override readonly name = "InvalidSendMessageRequestError";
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

/** Reads a request as it was given. What it refuses, `InvalidSendMessageRequestError` tells in a sentence. */
export function decodeSendMessageRequest(value: unknown): SendMessageRequest {
  if (value === null || typeof value !== "object" || Array.isArray(value)) throw refusedRequest("The body must be one JSON object.");
  for (const key of Object.keys(value)) {
    if (members.includes(key)) continue;
    const { [key]: instead } = Object.hasOwn(cibMembers, key) ? cibMembers : {};
    throw refusedRequest(`The member "${key.slice(0, 100)}" is not known. ${instead ?? `A Message takes the members ${JSON.stringify(members)}.`}`);
  }
  const request = value as Readonly<Record<string, unknown>>;
  const given = (member: string): boolean => Object.hasOwn(request, member);
  const { name, receivers } = request;
  if (!isNameable(name)) throw refusedRequest('"name" must be the name of the Message, as the model gives it.');
  if (!isReceivers(receivers)) throw refusedRequest('"receivers" must be "waitingOrStart", "waiting" or "start".');
  const businessKey = given("businessKey") ? { businessKey: readBusinessKey(request.businessKey) } : {};
  if (given("processInstanceId")) {
    if (!isText(request.processInstanceId)) throw refusedRequest('"processInstanceId" must be the identifier of an instance.');
    if (receivers !== "waiting") throw refusedRequest('"processInstanceId" is taken only where "receivers" is "waiting", so that no process starts in place of that instance.');
  }
  const lists: Record<string, readonly VariableBinding[]> = {};
  for (const member of ["match", "matchLocal", "variables"] as const) {
    if (!given(member)) continue;
    const isMatched = member !== "variables";
    if (isMatched && receivers === "start") throw refusedRequest(`"${member}" is not taken where "receivers" is "start": it looks for an instance that waits.`);
    lists[member] = bindings(member, request[member], isMatched);
  }
  return {
    name, receivers,
    ...businessKey,
    ...isText(request.processInstanceId) ? { processInstanceId: request.processInstanceId } : {},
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
  requireObject(value, label);
  const unnamed = requireListKeys(value, label, ["messages", "next"]);
  const messages = requireArray(readOwn(value, "messages"), `${label}.messages`).map((each, index): ListedMessage => {
    const one = `${label}.messages[${index}]`;
    requireObject(each, one);
    requireExactKeys(each, one, [...messageMembers, "businessKey", "sentBy"]);
    const businessKey = readOwn(each, "businessKey");
    return { ...readMessage(each, one), sentBy: requireNonemptyString(readOwn(each, "sentBy"), `${one}.sentBy`), businessKey: businessKey === null ? null : requireString(businessKey, `${one}.businessKey`) };
  });
  if (messages.length + (unnamed.unnamed ?? 0) > sentMessagesPageSize) throw new UndecodableValueError(`${label} are more than a page holds`);
  if (messages.some(({ sentAt }, index) => index > 0 && messages[index - 1]!.sentAt < sentAt)) throw new UndecodableValueError(`${label} must begin with the one sent last`);
  const next = readOwn(value, "next");
  return { messages, ...unnamed, next: next === null ? null : decodePlace(next, `${label}.next`) };
}

const messageMembers = ["commandId", "name", "receivers", "result", "sentAt"];

function readMessage(value: object, label: string): SentMessage {
  const receivers = readOwn(value, "receivers");
  if (!isReceivers(receivers)) throw new UndecodableValueError(`${label}.receivers is not public`);
  return {
    commandId: requireNonemptyString(readOwn(value, "commandId"), `${label}.commandId`),
    sentAt: decodeCanonicalUtcInstant(readOwn(value, "sentAt"), `${label}.sentAt`),
    name: requireNonemptyString(readOwn(value, "name"), `${label}.name`),
    receivers,
    result: decodeMessageResult(readOwn(value, "result")),
  };
}

export function decodeMessageResult(value: unknown): MessageResult {
  const label = "a Message's result";
  requireObject(value, label);
  const kind = readOwn(value, "kind");
  const exactly = (...keys: readonly string[]): void => { requireExactKeys(value, label, ["kind", ...keys]); };
  const instance = (): MessageInstance => decodeInstance(readOwn(value, "instance"), `${label}.instance`);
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

function decodePlace(value: unknown, label: string): SentMessagePlace {
  requireObject(value, label);
  requireExactKeys(value, label, ["commandId", "sentAt"]);
  return { sentAt: decodeCanonicalUtcInstant(readOwn(value, "sentAt"), `${label}.sentAt`), commandId: requireNonemptyString(readOwn(value, "commandId"), `${label}.commandId`) };
}

const sentMessagesRoute = "/api/v1/messages";

/** The address of the Messages sent last, or of those before the place that a page named as its `next`. */
export function sentMessagesPath(before?: SentMessagePlace): string {
  return before === undefined ? sentMessagesRoute : `${sentMessagesRoute}?before=${encodeURIComponent(before.sentAt)},${encodeURIComponent(before.commandId)}`;
}

/** `null` for another address. Any query but one place is an `InvalidSendMessageRequestError`. */
export function matchSentMessagesPath(pathname: string, search: string): Readonly<{ before: SentMessagePlace | null }> | null {
  if (pathname !== sentMessagesRoute) return null;
  if (search === "") return { before: null };
  const [, sentAt, commandId] = /^\?before=([^,&]*),([^,&]*)$/u.exec(search) ?? [];
  try {
    return { before: { sentAt: decodeCanonicalUtcInstant(decodeURIComponent(sentAt ?? ""), "before"), commandId: requireCommandId(decodeURIComponent(commandId ?? "")) } };
  } catch {
    throw refusedRequest('The list takes "before" alone, with the time and the identifier that a page named as its "next".');
  }
}

const sentMessageRoute = /^\/api\/v1\/messages\/([^/]*)$/u;

/** The address of the one Message that `commandId` names: a `PUT` sends it, and a `GET` asks what became of it. */
export function sentMessagePath(commandId: string): string {
  return `/api/v1/messages/${encodeURIComponent(requireCommandId(commandId))}`;
}

export function matchSentMessagePath(pathname: string): Readonly<{ commandId: string }> | null {
  const match = sentMessageRoute.exec(pathname);
  if (match === null) return null;
  try {
    return { commandId: requireCommandId(decodeURIComponent(match[1] ?? "")) };
  } catch (cause: unknown) {
    throw cause instanceof InvalidSendMessageRequestError ? cause : refusedRequest("The identifier in the address is no valid URI encoding.");
  }
}

function requireCommandId(value: string): string {
  if (!isNameable(value) || [...value].length > maximumMessageCommandIdLength) {
    throw refusedRequest(`The identifier in the address must have 1 to ${maximumMessageCommandIdLength} characters, none of them NUL. Choose another one.`);
  }
  return value;
}

function bindings(member: string, value: unknown, isMatched: boolean): readonly VariableBinding[] {
  try {
    requireVariableBindings(value, member);
  } catch (error: unknown) {
    if (!(error instanceof UndecodableValueError)) throw error;
    throw refusedRequest(`"${member}" must be a list of names and values in the strictly ascending order of the names: ${error.message}.`);
  }
  const list = isMatched ? value.findIndex((binding) => binding.value.kind === "stringList") : -1;
  if (list >= 0) throw refusedRequest(`${member}[${list}] is a list of texts, by which no instance is found. Match on a text, a whole number, yes or no, or nothing.`);
  return value;
}

function decodeInstance(value: unknown, label: string): MessageInstance {
  requireObject(value, label);
  requireExactKeys(value, label, ["hostingProcessInstanceId", "processInstanceId"]);
  return {
    processInstanceId: requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`),
    hostingProcessInstanceId: requireNullableNonemptyString(readOwn(value, "hostingProcessInstanceId"), `${label}.hostingProcessInstanceId`),
  };
}

function isReceivers(value: unknown): value is MessageReceivers {
  return messageReceivers.some((each) => each === value);
}

function isText(value: unknown): value is string {
  return typeof value === "string" && value.length > 0 && value.isWellFormed();
}

/** No model names a Message with a NUL, and no number of a payment has one. */
function isNameable(value: unknown): value is string {
  return isText(value) && !value.includes("\0");
}

function readBusinessKey(value: unknown): string {
  try {
    return requireBusinessKey(value);
  } catch (error: unknown) {
    throw error instanceof InvalidBusinessKeyError ? refusedRequest(error.message) : error;
  }
}

function refusedRequest(sentence: string): InvalidSendMessageRequestError {
  return new InvalidSendMessageRequestError(sentence);
}
