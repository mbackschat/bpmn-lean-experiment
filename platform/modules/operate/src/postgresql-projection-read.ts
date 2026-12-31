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

/**
 * `cause` is set only when a failure nobody expects made the read unavailable, which the HTTP boundary then reports. `why` is one sentence
 * for whoever asked, where the read itself knows the reason and it is none of those failures.
 */
export type UnavailableProjectionRead = Readonly<{
  kind: typeof PostgresqlProjectionReadKind.Unavailable;
  cause?: unknown;
  why?: string;
}>;

/** The projection is behind, too old or not made yet: an ordinary state that a later observation ends. The answer tells `message` to whoever asked. */
export class ProjectionNotCurrentError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "ProjectionNotCurrentError";
  }
}

export function unavailableProjectionRead(error: unknown): UnavailableProjectionRead {
  return error instanceof ProjectionNotCurrentError
    ? { kind: PostgresqlProjectionReadKind.Unavailable, why: error.message }
    : { kind: PostgresqlProjectionReadKind.Unavailable, cause: error };
}

/**
 * Decides for the page of an instance, its export and the step metrics alike what becomes of a state that was confirmed too long ago: they are
 * not shown. Returns `confirmedAt` (`historyConfirmedAtSql`), a time of the database, 0 where the history was never whole, or `null` where
 * nobody knows one. `of` names in the reason what the state is of.
 */
export function requireConfirmedState(confirmedAt: unknown, nowEpochMs: number, maxAgeMs: number, of: string): number {
  if (confirmedAt === null) throw new ProjectionNotCurrentError(`The platform does not know when the state of ${of} was last confirmed, as after an update.`);
  const confirmedAtEpochMs = Number(confirmedAt);
  if (!Number.isSafeInteger(confirmedAtEpochMs) || confirmedAtEpochMs < 0) throw new TypeError("the time at which the state was confirmed is damaged");
  if (confirmedAtEpochMs > nowEpochMs) throw new ProjectionNotCurrentError(`The state of ${of} was confirmed at a time that is still to come, as after the clock of the database was put back.`);
  if (nowEpochMs - confirmedAtEpochMs > maxAgeMs) {
    if (confirmedAtEpochMs === 0) throw new ProjectionNotCurrentError(`The platform has not read the whole history of ${of} yet.`);
    throw new ProjectionNotCurrentError(`The state of ${of} was last confirmed ${duration(nowEpochMs - confirmedAtEpochMs)} ago, and none older than ${duration(maxAgeMs)} is shown.`);
  }
  return confirmedAtEpochMs;
}

/** Begun seconds count as whole ones, so that an age above a limit never reads like the limit. */
function duration(ms: number): string {
  const seconds = Math.ceil(ms / 1_000);
  if (seconds > 120) return `${String(Math.floor(seconds / 60))} minutes`;
  return seconds === 1 ? "1 second" : `${String(seconds)} seconds`;
}

export function requireProjectionMaximumAge(value: number): number {
  if (!Number.isSafeInteger(value) || value < 1) {
    throw new TypeError("projection maximum age must be a positive safe integer");
  }
  return value;
}
