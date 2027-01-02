import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import { readOwn, requireArray, requireExactKeys, requireListKeys, requireNonemptyString, requireNullableNonemptyString, requireObject } from "./decoder-primitives.js";
import type { UnnamedEntries } from "./decoder-primitives.js";
import { requireVariableBindings } from "./definition-start-command.js";
import { LegacyPublicApiErrorCodes, PublicApiErrorCode } from "./definitions.js";
import type { VariableBinding } from "./execution-publications.js";
import { UndecodableValueError } from "./undecodable-value-error.js";

/** What everything has in common that is sent into the platform from outside by a name, each once under the identifier that its sender chose. */

/** How many characters the identifier of a sending has at most. */
export const maximumSendIdentifierLength = 255;

/** How many of those sent last one page of their list holds, and how many characters of a name it tells. */
export const sentPageSize = 50;
export const listedNameLength = 200;

/** The instance that waited or was started, and the one that no other called, which has a page of its own, `null` where the engine did not tell it in time. */
export type MessageInstance = Readonly<{ processInstanceId: string; hostingProcessInstanceId: string | null }>;

/** The place of one among those sent last, which the next page goes on from. */
export type SentPlace = Readonly<{ sentAt: string; commandId: string }>;

/** The results after which the same request is sent again. Under any other one it never is: it is answered with that for as long as the platform keeps it. */
export type OpenSendResult = Readonly<{ kind: "undecided" }> | Readonly<{ kind: "notTaken" | "operatorNeeded"; code: string }>;

export function isFinalSendResult<Final extends Readonly<{ kind: string }>>(result: Final | OpenSendResult): result is Final {
  return result.kind !== "undecided" && result.kind !== "notTaken" && result.kind !== "operatorNeeded";
}

/** Besides the ordinary codes: `conflict` for an identifier that belongs to another sending or person, `forbidden` for a person who may not send this. */
export const SendApiErrorCodes = [...LegacyPublicApiErrorCodes, PublicApiErrorCode.Forbidden] as const;

/** The pause before the same request is sent again, in seconds: the `Retry-After` of an answer that names one. */
export const sendAgainSeconds = 5;

/** A request that nothing was sent for. Its message is a sentence for whoever wrote the sender, and quotes no value. */
export class InvalidSendRequestError extends TypeError {
  override readonly name = "InvalidSendRequestError";
}

export function refusedSend(sentence: string): InvalidSendRequestError {
  return new InvalidSendRequestError(sentence);
}

/** The addresses of one kind under `route`: its list, and below it each one by its identifier. */
export function sendPaths(route: string) {
  return {
    list: (before?: SentPlace): string => before === undefined ? route : `${route}?before=${encodeURIComponent(before.sentAt)},${encodeURIComponent(before.commandId)}`,
    /** `null` for another address. Any query but one place is an `InvalidSendRequestError`. */
    matchList(pathname: string, search: string): Readonly<{ before: SentPlace | null }> | null {
      if (pathname !== route) return null;
      if (search === "") return { before: null };
      const [, sentAt, commandId] = /^\?before=([^,&]*),([^,&]*)$/u.exec(search) ?? [];
      try {
        return { before: { sentAt: decodeCanonicalUtcInstant(decodeURIComponent(sentAt ?? ""), "before"), commandId: requireSendIdentifier(decodeURIComponent(commandId ?? "")) } };
      } catch {
        throw refusedSend('The list takes "before" alone, with the time and the identifier that a page named as its "next".');
      }
    },
    one: (commandId: string): string => `${route}/${encodeURIComponent(requireSendIdentifier(commandId))}`,
    matchOne(pathname: string): Readonly<{ commandId: string }> | null {
      if (!pathname.startsWith(`${route}/`)) return null;
      const encoded = pathname.slice(route.length + 1);
      if (encoded.includes("/")) return null;
      try {
        return { commandId: requireSendIdentifier(decodeURIComponent(encoded)) };
      } catch (cause: unknown) {
        throw cause instanceof InvalidSendRequestError ? cause : refusedSend("The identifier in the address is no valid URI encoding.");
      }
    },
  };
}

function requireSendIdentifier(value: string): string {
  if (!isNameable(value) || [...value].length > maximumSendIdentifierLength) {
    throw refusedSend(`The identifier in the address must have 1 to ${maximumSendIdentifierLength} characters, none of them NUL. Choose another one.`);
  }
  return value;
}

/** The members of a request for a `noun`, each one of `members`. `instead` tells of a known one of CIB Seven what a sender does here. */
export function requireSendMembers(value: unknown, noun: string, members: readonly string[], instead: Readonly<Record<string, string>>): Readonly<Record<string, unknown>> {
  if (value === null || typeof value !== "object" || Array.isArray(value)) throw refusedSend("The body must be one JSON object.");
  for (const key of Object.keys(value)) {
    if (members.includes(key)) continue;
    const { [key]: sentence } = Object.hasOwn(instead, key) ? instead : {};
    throw refusedSend(`The member "${key.slice(0, 100)}" is not known. ${sentence ?? `A ${noun} takes the members ${JSON.stringify(members)}.`}`);
  }
  return value as Readonly<Record<string, unknown>>;
}

export function requireSendName(value: unknown, noun: string): string {
  if (!isNameable(value)) throw refusedSend(`"name" must be the name of the ${noun}, as the model gives it.`);
  return value;
}

export function requireSendBindings(member: string, value: unknown): readonly VariableBinding[] {
  try {
    requireVariableBindings(value, member);
  } catch (error: unknown) {
    if (!(error instanceof UndecodableValueError)) throw error;
    throw refusedSend(`"${member}" must be a list of names and values in the strictly ascending order of the names: ${error.message}.`);
  }
  return value;
}

export function isSendText(value: unknown): value is string {
  return typeof value === "string" && value.length > 0 && value.isWellFormed();
}

/** No model names a Message or a Signal with a NUL, and no number of a payment has one. */
function isNameable(value: unknown): value is string {
  return isSendText(value) && !value.includes("\0");
}

/** What the answer to every sending tells beside its result. */
export function decodeSentHead(value: object, label: string): Readonly<{ commandId: string; sentAt: string; name: string }> {
  return {
    commandId: requireNonemptyString(readOwn(value, "commandId"), `${label}.commandId`),
    sentAt: decodeCanonicalUtcInstant(readOwn(value, "sentAt"), `${label}.sentAt`),
    name: requireNonemptyString(readOwn(value, "name"), `${label}.name`),
  };
}

/** A page of those sent last, each under `member` read by `decodeOne`. */
export function decodeSentPage<Listed extends Readonly<{ sentAt: string }>>(
  value: unknown, label: string, member: string, decodeOne: (each: object, label: string) => Listed,
): Readonly<{ listed: readonly Listed[]; next: SentPlace | null }> & UnnamedEntries {
  requireObject(value, label);
  const unnamed = requireListKeys(value, label, [member, "next"]);
  const listed = requireArray(readOwn(value, member), `${label}.${member}`).map((each, index): Listed => {
    const one = `${label}.${member}[${index}]`;
    requireObject(each, one);
    return decodeOne(each, one);
  });
  if (listed.length + (unnamed.unnamed ?? 0) > sentPageSize) throw new UndecodableValueError(`${label} are more than a page holds`);
  if (listed.some(({ sentAt }, index) => index > 0 && listed[index - 1]!.sentAt < sentAt)) throw new UndecodableValueError(`${label} must begin with the one sent last`);
  const next = readOwn(value, "next");
  return { listed, ...unnamed, next: next === null ? null : decodePlace(next, `${label}.next`) };
}

function decodePlace(value: unknown, label: string): SentPlace {
  requireObject(value, label);
  requireExactKeys(value, label, ["commandId", "sentAt"]);
  return { sentAt: decodeCanonicalUtcInstant(readOwn(value, "sentAt"), `${label}.sentAt`), commandId: requireNonemptyString(readOwn(value, "commandId"), `${label}.commandId`) };
}

export function decodeMessageInstance(value: unknown, label: string): MessageInstance {
  requireObject(value, label);
  requireExactKeys(value, label, ["hostingProcessInstanceId", "processInstanceId"]);
  return {
    processInstanceId: requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`),
    hostingProcessInstanceId: requireNullableNonemptyString(readOwn(value, "hostingProcessInstanceId"), `${label}.hostingProcessInstanceId`),
  };
}
