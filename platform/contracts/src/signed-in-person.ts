import type { DeepReadonly } from "@bpmn-lean/contract-types";

import { readOwn, requireArray, requireExactKeys, requireNonemptyString, requireObject } from "./decoder-primitives.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";

/** How people sign in: everybody is the one person of the configuration, or the web server in front says who each one is. */
export const SignInKind = {
  SingleUser: "singleUser",
  Gateway: "gateway",
} as const;
export type SignInKind = typeof SignInKind[keyof typeof SignInKind];

export type PublicSignIn = DeepReadonly<
  | { kind: typeof SignInKind.SingleUser }
  | { kind: typeof SignInKind.Gateway; signOutUrl?: string }
>;

/** As whom the server takes whoever asks. */
export type PublicMe = DeepReadonly<{
  person: string;
  /** Each once, in Unicode scalar order. */
  groups: string[];
  isOperator: boolean;
  signIn: PublicSignIn;
}>;

export function decodePublicMe(value: unknown): PublicMe {
  requireObject(value, "me");
  requireExactKeys(value, "me", ["groups", "isOperator", "person", "signIn"]);
  return {
    person: requireNonemptyString(readOwn(value, "person"), "me.person"),
    groups: requireArray(readOwn(value, "groups"), "me.groups").map((group, index) => requireNonemptyString(group, `me.groups[${String(index)}]`)),
    isOperator: requireBoolean(readOwn(value, "isOperator"), "me.isOperator"),
    signIn: decodeSignIn(readOwn(value, "signIn")),
  };
}

function decodeSignIn(value: unknown): PublicSignIn {
  requireObject(value, "me.signIn");
  const kind = readOwn(value, "kind");
  switch (kind) {
    case SignInKind.SingleUser:
      requireExactKeys(value, "me.signIn", ["kind"]);
      return { kind };
    case SignInKind.Gateway: {
      const hasSignOut = Object.hasOwn(value, "signOutUrl");
      requireExactKeys(value, "me.signIn", hasSignOut ? ["kind", "signOutUrl"] : ["kind"]);
      return { kind, ...(hasSignOut ? { signOutUrl: requireNonemptyString(readOwn(value, "signOutUrl"), "me.signIn.signOutUrl") } : {}) };
    }
    default:
      throw new TypeError("me.signIn.kind is not a public way to sign in");
  }
}

export function mePath(): string {
  return "/api/v1/me";
}

/** For whom an answer was made: on every answer that has a person, in the form of `personHeaderValue`. */
export const personHeaderName = "Bpmn-Person";

/** For whom the page was opened that asks for a change, in the same form. */
export const pagePersonHeaderName = "Bpmn-Page-Person";

/** A person's name as a header carries it, since a header holds no character beyond ASCII safely. */
export function personHeaderValue(person: string): string {
  return encodeURIComponent(person);
}
