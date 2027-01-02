/**
 * One unexpected failure an HTTP boundary answered with `500 internalFailure`, or with the `503` its route defines for a
 * read that the failure made unavailable.
 *
 * `path` is the URL pathname only: the query string, headers and body may carry business data and never reach the operator log.
 * `error` is the caught value untouched, so the sink decides how to render it.
 *
 * The recovery at a server's start answers no request and reports here too, with `START` as its method. A list that is
 * answered without an instance it could not read reports that instance here, once when it begins to be missing.
 */
export type InternalFailureReport = Readonly<{
  route: string;
  method: string;
  path: string;
  error: unknown;
}>;

/**
 * Receives each {@link InternalFailureReport} on the request path, after the failure and before it is answered.
 *
 * It must not throw. Every HTTP boundary requires one and none defaults to a no-op: a silent default would recreate the
 * defect this type exists for, a 500 whose cause nobody can read.
 */
export type InternalFailureReporter = (report: InternalFailureReport) => void;

/** What reading the body of a request fails with whose client left, or lost its connection, before it had sent all of it. */
export class RequestBrokenOffError extends Error {
  override readonly name = "RequestBrokenOffError";

  constructor(options?: ErrorOptions) {
    super("the request broke off before its body was whole", options);
  }
}

/** Whether `error` says no more than that the request broke off, which is no failure of the server. */
export function isRequestBrokenOff(error: unknown): boolean {
  return causesOf(error).some((each) => each instanceof RequestBrokenOffError);
}

/** Whether `error` says no more than that a read was given up because nobody waits for its answer any more. */
export function isReadGivenUp(error: unknown, signal: AbortSignal | null | undefined): boolean {
  return signal?.aborted === true && causesOf(error).includes(signal.reason);
}

/**
 * Reports one caught failure, building the report from the request so no caller can leak its query string. Two are none: a
 * request that broke off, and a read given up because nobody waits for its answer any more, whose error then has the
 * reason of the request's signal as its cause.
 */
export function reportInternalFailure(
  reporter: InternalFailureReporter,
  route: string,
  request: Readonly<{ method: string; url: string; signal?: AbortSignal }>,
  error: unknown,
): void {
  if (isRequestBrokenOff(error) || isReadGivenUp(error, request.signal)) return;
  reporter({
    route,
    method: request.method,
    path: new URL(request.url).pathname,
    error,
  });
}

/** `error` and its causes, each once, so that a chain that leads back to itself ends. */
function causesOf(error: unknown): readonly unknown[] {
  const found = new Set<unknown>();
  for (let at = error; at !== undefined && !found.has(at); at = at instanceof Error ? at.cause : undefined) found.add(at);
  return [...found];
}
