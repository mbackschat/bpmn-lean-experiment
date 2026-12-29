import type { PublicApiErrorCatalogCode } from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "./definitions-api.ts";

const refusalStatus: Partial<Record<PublicApiErrorCatalogCode, number>> = {
  invalidRequest: 400,
  forbidden: 403,
  notFound: 404,
  methodNotAllowed: 405,
  conflict: 409,
  versionNotRestorable: 409,
  engineDeploymentsFull: 409,
  payloadTooLarge: 413,
  unsupportedMediaType: 415,
  formValueIncompatible: 422,
  formValidationFailed: 422,
  engineVersionsUnavailable: 503,
  incidentSnapshotUnavailable: 503,
  workSnapshotUnavailable: 503,
  listCeilingExceeded: 503,
};

/**
 * Whether an error answer proves that this submission sent nothing new, now or later, so that its action may be released.
 *
 * It does not say that nothing is stored under the action ID: 403, 404 and 409 can name an ID that another request bound,
 * and a completion refused with 409 may be reserved, but lost its claim before it was sent. The 503 answers say that
 * the server got no snapshot, or not which versions the engine has, and it needs either before it reserves or stores.
 *
 * Only a first submission can be refused. The answer to a repeat says nothing about the earlier submission, which may
 * still be on its way, or stored and no longer matched by the state the server judged now. A completion whose repeat is
 * stopped for a changed value is released all the same, but not as refused (`resolveCompletionError`).
 */
export function refusesSubmission(
  error: Readonly<{ status: number; code: PublicApiErrorCatalogCode }>,
  submittedBefore: boolean,
): boolean {
  return !submittedBefore && refusalStatus[error.code] === error.status;
}

export const lookBeforeDeployingAgain =
  "The version may be stored all the same: look for it under Definitions before you deploy it again, which stores another version.";

/**
 * What `sent` answers. A failure that does not prove that nothing was done also says `advice`: what to do before sending it
 * again, which may depend on the failure. `submittedBefore` is that of `refusesSubmission`.
 */
export async function adviseUnlessRefused<Answer>(
  advice: string | ((cause: unknown) => string),
  submittedBefore: boolean,
  sent: Promise<Answer>,
): Promise<Answer> {
  try {
    return await sent;
  } catch (cause: unknown) {
    if (cause instanceof DefinitionApiError && refusesSubmission(cause, submittedBefore)) throw cause;
    const message = cause instanceof Error ? cause.message : "Unknown platform failure";
    throw new Error(`${/[.!?]$/u.test(message) ? message : `${message}.`} ${typeof advice === "string" ? advice : advice(cause)}`, { cause });
  }
}

const inFlight = new WeakMap<object, Promise<unknown>>();

/** Sends an action once at a time: whoever submits it meanwhile gets the same answer, so no late one undoes another. */
export function submitOnce<Result>(action: object, send: () => Promise<Result>): Promise<Result> {
  const running = inFlight.get(action);
  if (running !== undefined) return running as Promise<Result>;
  const submission = send().finally(() => { inFlight.delete(action); });
  inFlight.set(action, submission);
  return submission;
}
