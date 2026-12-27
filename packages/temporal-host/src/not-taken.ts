/**
 * The refusals time alone ends. Such a refusal says nothing about the request, only about the moment it came, so the
 * host's clients throw it as they throw a lost connection: a caller that records verdicts records none, and may make the
 * request again unchanged. Every other refusal is an answer, which a repeat would meet again.
 */
import { CapacityBound, capacityCode, passingRefuser, type Refuser } from "./capacity.js";
import { drainingCodes } from "./population.js";

/**
 * The refuser did not take the request: it ran nothing of it and recorded no answer, and `code` names what it had no
 * room for. A refused command changed nothing. A refused registration may have used up a deploy ordinal, since the
 * ingress asks for room again once the deployment's Workflow runs (`startedDeployment`, `population.ts`): its repeat then
 * takes a further ordinal and starts a further Workflow. While no other deployment followed, the repeat should instead
 * take up the ordinal already used, whose Workflow holds the same program.
 */
export class NotTakenError extends Error {
  override readonly name = "NotTakenError";

  constructor(readonly code: string) {
    super(`the host could not take the request at that moment (${code})`);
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
