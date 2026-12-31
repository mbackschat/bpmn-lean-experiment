/**
 * The refusals time alone ends. Such a refusal says nothing about the request, only about the moment it came, so the
 * host's clients throw it as they throw a lost connection: a caller that records verdicts records none, and may make the
 * request again unchanged. Every other refusal is an answer, which a repeat meets again until an operator changes the
 * settings or another request what the refuser holds; `registrationRefusedForGood` names those of a registration that
 * nothing changes.
 */
import { CapacityBound, capacityCode, passingRefuser, type Refuser } from "./capacity.js";
import { drainingCodes } from "./population.js";
import {
  deploymentCapacityCode, deploymentDigestBoundCode, deploymentKeysBoundCode, deploymentMessageStartsBoundCode,
  deploymentRequestConflictCode, deploymentRequestIdBoundCode, messageStartNameBoundCode, processKeyBoundCode,
} from "./population-registration.js";

/**
 * The refuser did not take the request: it ran nothing of it, changed nothing and recorded no answer, and `code` names
 * what it had no room for. A registration included: the ingress holds its room while the deployment's Workflow starts.
 */
export class NotTakenError extends Error {
  override readonly name = "NotTakenError";

  /** `waitsForService`: the instance would take the request but for services that have yet to answer, which can take days. Never of an ingress. */
  constructor(readonly code: string, readonly waitsForService = false) {
    super(`the host could not take the request at that moment (${code})`);
  }
}

/**
 * Of a `NotTakenError` no refuser threw: each Run the client asked in turn continued as new without ever accepting the
 * input, and showed so when it was asked again after it had closed; and the chain remembers no commit of it.
 */
export const chainMovedOnCode = "host.chain.movedOn";

/** Of a `NotTakenError` no refuser threw either: a Worker skipped the request each time it was sent (`skipped-update.ts`). */
export const inputSkippedCode = "host.worker.inputSkipped";

/**
 * The host refused this sending for good, as `code` says, and whether it took an earlier sending of the same request could
 * not be read: `cause` is that read's failure. So the refusal is no word on the request, and a caller records none; the
 * request may be made again.
 */
export class EarlierUnreadError extends Error {
  override readonly name = "EarlierUnreadError";

  constructor(readonly code: string, cause: unknown) {
    super(`the host refused the request (${code}), and whether it took an earlier sending of it could not be read`, { cause });
  }
}

/** Whether `refuser`'s refusal `code` ends without another request or an operator: a passing bound's or a draining queue's. */
export function endsByItself(refuser: Refuser, code: string): boolean {
  return drainingCodes.has(code) ||
    Object.values(CapacityBound).some((bound) => passingRefuser[bound] === refuser && capacityCode(bound) === code);
}

/** Of these every sending of the request meets the same one, whenever it arrives. */
const lastingRegistrationCodes: ReadonlySet<string> = new Set([
  // The request's content alone.
  capacityCode(CapacityBound.Program), capacityCode(CapacityBound.ElementIdentifier), deploymentRequestIdBoundCode,
  deploymentDigestBoundCode, processKeyBoundCode, messageStartNameBoundCode, deploymentKeysBoundCode, deploymentMessageStartsBoundCode,
  // The identifier's record, written once, and a count that never falls.
  deploymentRequestConflictCode, deploymentCapacityCode,
]);

/**
 * Whether the unrecorded refusal `code` of a registration holds for every sending of the request. Any other one, a code
 * this list does not know included, judged the settings that one sending named, or what other deployments left in the
 * registry as it came: an earlier sending may be registering at that moment, or still arrive and be taken, so whoever
 * records verdicts records none. So it is with a program that the Worker cannot read (`malformed-program`): the server that
 * sent it compiled it, so the Worker is of another release, and a later one may read it. The kernel's refusals need no place
 * here, since the request's record keeps them.
 */
export function registrationRefusedForGood(code: string): boolean {
  return lastingRegistrationCodes.has(code);
}

/** `answer`, unless it is `refuser`'s refusal for the moment only, which is thrown. */
export function unlessNotTaken<T extends object>(refuser: Refuser, answer: T | { readonly refused: string }): T | { readonly refused: string } {
  if ("refused" in answer && endsByItself(refuser, answer.refused)) throw new NotTakenError(answer.refused);
  return answer;
}
