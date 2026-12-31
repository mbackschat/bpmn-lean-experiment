import { PublicApiErrorCode } from "@bpmn-lean/platform-contracts";

/**
 * Whether `cause` is the platform's own word that this person may not read what was asked for, or that it does not exist. That is an
 * answer: it takes the place of what is shown, and asking again changes nothing. A bare 403 or 404 comes from something in between,
 * as a proxy gives one while the server is started anew, and its error has no `code`.
 */
export function isRefusedReading(cause: unknown): cause is Error {
  if (!(cause instanceof Error) || !("status" in cause) || !("code" in cause)) return false;
  return (cause.status === 403 && cause.code === PublicApiErrorCode.Forbidden) || (cause.status === 404 && cause.code === PublicApiErrorCode.NotFound);
}
