import { PublicApiErrorCode } from "@bpmn-lean/platform-contracts";

/**
 * Whether the same person gets the same answer however often they ask: the one of `isRefusedReading`, or that the platform takes nothing
 * because of who is signed in. Known by its name, since the parts of the page that are loaded later have classes of their own.
 */
export function isLastingAnswer(cause: unknown): boolean {
  return isRefusedReading(cause) || (cause instanceof Error && cause.name === "NotAdmittedError");
}

/**
 * Whether `cause` is the platform's own word that this person may not read what was asked for, or that it does not exist. That is an
 * answer: it takes the place of what is shown, and asking again changes nothing. A bare 403 or 404 comes from something in between,
 * as a proxy gives one while the server is started anew, and its error has no `code`.
 */
export function isRefusedReading(cause: unknown): cause is Error {
  if (!(cause instanceof Error) || !("status" in cause) || !("code" in cause)) return false;
  return (cause.status === 403 && cause.code === PublicApiErrorCode.Forbidden) || (cause.status === 404 && cause.code === PublicApiErrorCode.NotFound);
}
