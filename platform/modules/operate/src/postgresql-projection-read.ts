import type { ProjectionRead } from "@bpmn-lean/platform-contracts";

export const PostgresqlProjectionReadKind = Object.freeze({
  Available: "available",
  NotFound: "notFound",
  Unavailable: "unavailable",
} as const);

export type PostgresqlProjectionReadKind =
  typeof PostgresqlProjectionReadKind[keyof typeof PostgresqlProjectionReadKind];

export type PostgresqlProjectionRead<Value> =
  | Readonly<{
      kind: typeof PostgresqlProjectionReadKind.Available;
      read: ProjectionRead<Value>;
    }>
  | Readonly<{ kind: typeof PostgresqlProjectionReadKind.NotFound }>
  | UnavailableProjectionRead;

/** `cause` is set only when a failure nobody expects made the read unavailable, which the HTTP boundary then reports. */
export type UnavailableProjectionRead = Readonly<{
  kind: typeof PostgresqlProjectionReadKind.Unavailable;
  cause?: unknown;
}>;

/** The projection is behind, too old or not made yet: an ordinary state that a later observation ends. */
export class ProjectionNotCurrentError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "ProjectionNotCurrentError";
  }
}

export function unavailableProjectionRead(error?: unknown): UnavailableProjectionRead {
  return error === undefined || error instanceof ProjectionNotCurrentError
    ? { kind: PostgresqlProjectionReadKind.Unavailable }
    : { kind: PostgresqlProjectionReadKind.Unavailable, cause: error };
}

/**
 * Decides for the page of an instance, its export and the step metrics alike what becomes of a state that was confirmed too long ago: they are
 * not shown. Returns `confirmedAt` (`historyConfirmedAtSql`), a time of the database or `null` where nobody knows one.
 */
export function requireConfirmedState(confirmedAt: unknown, nowEpochMs: number, maxAgeMs: number): number {
  if (confirmedAt === null) throw new ProjectionNotCurrentError("nobody knows when the state was confirmed last");
  const confirmedAtEpochMs = Number(confirmedAt);
  if (!Number.isSafeInteger(confirmedAtEpochMs) || confirmedAtEpochMs < 0) throw new TypeError("the time at which the state was confirmed is damaged");
  if (confirmedAtEpochMs > nowEpochMs) throw new ProjectionNotCurrentError("the state was confirmed at a time to come");
  if (nowEpochMs - confirmedAtEpochMs > maxAgeMs) throw new ProjectionNotCurrentError("the state was confirmed too long ago");
  return confirmedAtEpochMs;
}

export function requireProjectionMaximumAge(value: number): number {
  if (!Number.isSafeInteger(value) || value < 1) {
    throw new TypeError("projection maximum age must be a positive safe integer");
  }
  return value;
}
