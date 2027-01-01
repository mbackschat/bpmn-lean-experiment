import type { DeepReadonly } from "@bpmn-lean/contract-types";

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
