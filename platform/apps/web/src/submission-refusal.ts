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
};

/**
 * Whether an error answer proves that the server neither sent an action nor ever will.
 *
 * Only the first submission of an action ID can be refused: the answer to a repeat says nothing about an earlier
 * submission, which may still be on its way, or stored and no longer matched by the state the server judged now.
 * A completion refused with 409 may have been reserved, but it lost its claim before it was sent and stays unsent.
 */
export function refusesSubmission(
  error: Readonly<{ status: number; code: PublicApiErrorCatalogCode }>,
  submittedBefore: boolean,
): boolean {
  return !submittedBefore && refusalStatus[error.code] === error.status;
}
