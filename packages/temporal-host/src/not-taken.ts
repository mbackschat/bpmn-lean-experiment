/**
 * The refusals time alone ends. Such a refusal says nothing about the request, only about the moment it came, so the
 * host's clients throw it as they throw a lost connection: a caller that records verdicts records none, and may make the
 * request again unchanged. Every other refusal is an answer, which a repeat would meet again.
 */
import { CapacityBound, capacityCode, passingRefuser, type Refuser } from "./capacity.js";
import { drainingCodes } from "./population.js";

/**
 * The refuser did not take the request: it ran nothing of it, changed nothing and recorded no answer, and `code` names
 * what it had no room for. A registration included: the ingress holds its room while the deployment's Workflow starts.
 */
export class NotTakenError extends Error {
  override readonly name = "NotTakenError";

  constructor(readonly code: string) {
    super(`the host could not take the request at that moment (${code})`);
  }
}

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

/** `answer`, unless it is `refuser`'s refusal for the moment only, which is thrown. */
export function unlessNotTaken<T extends object>(refuser: Refuser, answer: T | { readonly refused: string }): T | { readonly refused: string } {
  if ("refused" in answer && endsByItself(refuser, answer.refused)) throw new NotTakenError(answer.refused);
  return answer;
}
