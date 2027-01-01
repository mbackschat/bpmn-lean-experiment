import { DiagnosedFailure, FailureDiagnosis, PublicApiErrorCode, SignInKind, pagePersonHeaderName, personHeaderValue } from "@bpmn-lean/platform-contracts";
import type { PublicSignIn } from "@bpmn-lean/platform-contracts";
import { snapshotActorContext } from "@bpmn-lean/platform-identity-policy";
import type { ActorContext } from "@bpmn-lean/platform-identity-policy";

import { errorResponse } from "./error-response.js";
import { SignInFault, readGatewayPerson, valuesOf } from "./gateway-person.js";
import { gatewaySecretHeader } from "./gateway-settings.js";
import type { GatewaySettings } from "./gateway-settings.js";
import type { ValidatedPublicOrigin } from "./public-origin.js";

/** What is known of a request before any route sees it. With a `refusal` no route ever does; `actor` is `null` where nobody is believed. */
export type Admission = Readonly<{ actor: ActorContext; refusal: null } | { actor: ActorContext | null; refusal: Response }>;

/** What tells who sends a request. */
export type SignIn = Readonly<{
  /** How people sign in here, as the page is told it. */
  told: PublicSignIn;
  /** The headers that are the gateway's alone, in lower case; no route sees them. */
  ownHeaders: ReadonlySet<string>;
  /** `rawHeaders` as Node has them, since its table of headers joins or leaves out what is sent twice. */
  admit(method: string, rawHeaders: readonly string[]): Admission;
}>;

/** Takes everybody who reaches the server as `actor`. */
export function createSingleUserSignIn(actor: ActorContext): SignIn {
  const everybody: Admission = { actor: snapshotActorContext(actor), refusal: null };
  return { told: { kind: SignInKind.SingleUser }, ownHeaders: new Set(), admit: () => everybody };
}

export type GatewaySignInOptions = Readonly<{
  settings: GatewaySettings;
  /** The address that people use, which a browser names as `Origin` with each change. */
  publicOrigin: ValidatedPublicOrigin;
  /** Told of every request without a believable person, by the kind of fault alone. */
  reportRefused: (error: DiagnosedFailure) => void;
}>;

/** Believes what the gateway says of a request, and takes a change from a browser only where its page is ours and was opened for that person. */
export function createGatewaySignIn({ settings, publicOrigin, reportRefused }: GatewaySignInOptions): SignIn {
  return {
    told: { kind: SignInKind.Gateway, ...(settings.signOutUrl === null ? {} : { signOutUrl: settings.signOutUrl }) },
    ownHeaders: new Set([gatewaySecretHeader, settings.personHeader, settings.groupsHeader].map((name) => name.toLowerCase())),
    admit: (method, rawHeaders) => {
      const person = readGatewayPerson(settings, rawHeaders);
      if ("fault" in person) {
        reportRefused(new DiagnosedFailure(diagnosisOf(person.fault)));
        return { actor: null, refusal: refusedPerson(person.fault, valuesOf(rawHeaders, gatewaySecretHeader).length === 1) };
      }
      const isChange = method !== "GET" && method !== "HEAD";
      const refusal = isChange ? refusedChange(publicOrigin, person.actor, rawHeaders) : null;
      return refusal === null ? { actor: person.actor, refusal } : { actor: person.actor, refusal };
    },
  };
}

/**
 * A request with the one right secret came through the gateway. Mostly its settings are then wrong, which no sign-in mends, but one that
 * lets visitors through names nobody where nobody is signed in.
 */
function refusedPerson(fault: SignInFault, hasOneSecret: boolean): Response {
  if (fault === SignInFault.Secret || !hasOneSecret) return errorResponse(401, PublicApiErrorCode.NotSignedIn, "Nobody is signed in.");
  const missing = fault === SignInFault.Person ? "does not say who you are in a form that can be read"
    : fault === SignInFault.Groups ? "does not say in a form that can be read which groups you belong to"
    : "says twice who you are or which groups you belong to";
  return errorResponse(403, PublicApiErrorCode.PersonNotNamed, `The web server in front of this platform ${missing}. If signing in does not help, tell whoever runs the platform.`);
}

/**
 * Why this change is not taken, `null` where it is. A browser sends `Origin` with every change, and `Sec-Fetch-Site` with every
 * request: the second without the first says that the gateway takes `Origin` away, which would leave no change checked.
 */
function refusedChange(publicOrigin: string, actor: ActorContext, rawHeaders: readonly string[]): Response | null {
  const origins = valuesOf(rawHeaders, "origin");
  if (origins.length === 0 && valuesOf(rawHeaders, "sec-fetch-site").length > 0) {
    return errorResponse(403, PublicApiErrorCode.Forbidden, "Nothing was done: the web server in front of this platform does not pass the header Origin on.");
  }
  if (origins.length > 0 && (origins.length > 1 || origins[0] !== publicOrigin)) {
    return errorResponse(403, PublicApiErrorCode.Forbidden, "Nothing was done: the request comes from another address than the one this platform is set up for.");
  }
  const pagePersons = valuesOf(rawHeaders, pagePersonHeaderName);
  if (pagePersons.length === 0 && origins.length === 0) return null;
  return pagePersons.length === 1 && pagePersons[0] === personHeaderValue(actor.id)
    ? null
    : errorResponse(409, PublicApiErrorCode.PersonChanged, "Nothing was done: the page does not say that it was opened for the person who is signed in now. Reload it.");
}

function diagnosisOf(fault: SignInFault): FailureDiagnosis {
  switch (fault) {
    case SignInFault.Twice: return FailureDiagnosis.SignInTwice;
    case SignInFault.Secret: return FailureDiagnosis.SignInSecret;
    case SignInFault.Person: return FailureDiagnosis.SignInPerson;
    case SignInFault.Groups: return FailureDiagnosis.SignInGroups;
  }
}
