import type { PublicApiErrorCode, PublicApiErrorResponse } from "@bpmn-lean/platform-contracts";

type ErrorCode = typeof PublicApiErrorCode[keyof typeof PublicApiErrorCode];

/** An error that the server answers itself, ahead of or instead of a module's route. */
export function errorResponse(status: number, code: ErrorCode, message: string): Response {
  const body: PublicApiErrorResponse<ErrorCode> = { error: { code, message } };
  return Response.json(body, { status, headers: { "content-type": "application/json; charset=utf-8" } });
}
