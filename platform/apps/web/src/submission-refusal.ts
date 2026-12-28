import type { PublicApiErrorCatalogCode } from "@bpmn-lean/platform-contracts";

const refusalStatus: Partial<Record<PublicApiErrorCatalogCode, number>> = {
  invalidRequest: 400,
  forbidden: 403,
  notFound: 404,
  methodNotAllowed: 405,
  conflict: 409,
  payloadTooLarge: 413,
  unsupportedMediaType: 415,
  formValueIncompatible: 422,
  formValidationFailed: 422,
  incidentSnapshotUnavailable: 503,
  workSnapshotUnavailable: 503,
  listCeilingExceeded: 503,
};

/**
 * Whether an error answer proves that this submission sent nothing new, now or later, so that its action may be released.
 *
 * It does not say that nothing is stored under the action ID: 403, 404 and 409 can name an ID that another request bound,
 * and a completion refused with 409 may be reserved, but lost its claim before it was sent. The 503 answers say that
 * the server got no snapshot, which it needs before it reserves.
 *
 * Only a first submission can be refused. The answer to a repeat says nothing about the earlier submission, which may
 * still be on its way, or stored and no longer matched by the state the server judged now.
 */
export function refusesSubmission(
  error: Readonly<{ status: number; code: PublicApiErrorCatalogCode }>,
  submittedBefore: boolean,
): boolean {
  return !submittedBefore && refusalStatus[error.code] === error.status;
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
