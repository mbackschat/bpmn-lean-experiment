import { createHash, timingSafeEqual } from "node:crypto";

import type { ActorContext } from "@bpmn-lean/platform-identity-policy";

import { GatewayGroupsFormat, gatewaySecretHeader } from "./gateway-settings.js";
import type { GatewaySettings } from "./gateway-settings.js";

/** What keeps the headers of a request from naming somebody. */
export const SignInFault = Object.freeze({
  Twice: "twice",
  Secret: "secret",
  Person: "person",
  Groups: "groups",
} as const);

export type SignInFault = typeof SignInFault[keyof typeof SignInFault];

/** The kernel's limit for a person and for a group (`admitIssuer`), so that whoever starts a process here is one that it takes. */
const nameBytes = 255;

/** Who acted in the histories from before a sign-in, where the name stood for anybody. */
const personOfNobody = "demo-user";

/**
 * Whom the gateway names in `rawHeaders`, as Node has them (name, value, name, value, each character one byte), or why it is
 * nobody. This is the only reader of those headers. It never falls back to another person, and leaves out nothing it cannot read.
 */
export function readGatewayPerson(settings: GatewaySettings, rawHeaders: readonly string[]): Readonly<{ actor: ActorContext } | { fault: SignInFault }> {
  const [secrets, persons, groupLists] = [gatewaySecretHeader, settings.personHeader, settings.groupsHeader].map((name) => valuesOf(rawHeaders, name)) as [string[], string[], string[]];
  if (secrets.length > 1) return { fault: SignInFault.Twice };
  const [secret, person, groupList] = [secrets[0], persons[0], groupLists[0]];
  // Before the other two are judged, so that only the gateway itself is ever told to name somebody better.
  if (secret === undefined || !isSecret(settings.secrets, secret)) return { fault: SignInFault.Secret };
  if (persons.length > 1 || groupLists.length > 1) return { fault: SignInFault.Twice };
  const id = person === undefined ? null : textOf(person);
  if (id === null || !isName(id) || id === personOfNobody) return { fault: SignInFault.Person };
  const groups = groupList === undefined ? null : groupsOf(settings.groupsFormat, textOf(groupList));
  if (groups === null || !groups.every(isName)) return { fault: SignInFault.Groups };
  return { actor: { id, groups: [...new Set(groups)] } };
}

/** Every value of the header `name`, which Node's own table of headers would join or leave out. */
export function valuesOf(rawHeaders: readonly string[], name: string): string[] {
  const wanted = name.toLowerCase();
  return rawHeaders.filter((_, index) => index % 2 === 1 && rawHeaders[index - 1]!.toLowerCase() === wanted);
}

/** Compares with every secret, and their digests alone, so that the time tells neither how long one is nor how much of it was right. */
function isSecret(secrets: readonly string[], given: string): boolean {
  const digest = digestOf(given);
  return secrets.map((secret) => timingSafeEqual(digestOf(secret), digest)).includes(true);
}

function digestOf(secret: string): Buffer {
  return createHash("sha256").update(secret, "latin1").digest();
}

/** The text of a header's bytes as UTF-8, `null` where they are none. */
function textOf(value: string): string | null {
  try {
    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(Buffer.from(value, "latin1"));
  } catch {
    return null;
  }
}

/** Whether `name` can be a person's or a group's. `*` is the kernel's sign for everybody. */
function isName(name: string): boolean {
  return name.trim() !== "" && name !== "*" && name.isWellFormed() && !/\p{Cc}/u.test(name) && Buffer.byteLength(name, "utf8") <= nameBytes;
}

/** The groups that `list` names, not checked yet, or `null` where it is no list. An empty one names none, in every form: a gateway that sent the header has spoken of the groups. */
function groupsOf(format: GatewayGroupsFormat, list: string | null): readonly string[] | null {
  if (list === null) return null;
  if (list === "") return [];
  if (format !== GatewayGroupsFormat.Json) return list.split(format).map((group) => group.replace(/^ +| +$/gu, "")).filter((group) => group !== "");
  let parsed: unknown;
  try {
    parsed = JSON.parse(list);
  } catch {
    return null;
  }
  return Array.isArray(parsed) && parsed.every((group) => typeof group === "string") ? parsed : null;
}
