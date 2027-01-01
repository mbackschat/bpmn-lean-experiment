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
 * When a state was confirmed last, however long ago: whoever shows an old one tells its age with it. Refuses one of which that is not known.
 * `confirmedAt` (`historyConfirmedAtSql`) is a time of the database, 0 where the history was never whole, or `null` where nobody knows one.
 * `of` names in the reason what the state is of.
 */
export function requireConfirmedState(confirmedAt: unknown, nowEpochMs: number, of: string): number {
  if (confirmedAt === null) throw new ProjectionNotCurrentError(`The platform does not know when the state of ${of} was last confirmed, as after an update.`);
  const confirmedAtEpochMs = Number(confirmedAt);
  if (!Number.isSafeInteger(confirmedAtEpochMs) || confirmedAtEpochMs < 0) throw new TypeError("the time at which the state was confirmed is damaged");
  if (confirmedAtEpochMs > nowEpochMs) throw new ProjectionNotCurrentError(`The state of ${of} was confirmed at a time that is still to come, as after the clock of the database was put back.`);
  if (confirmedAtEpochMs === 0) throw new ProjectionNotCurrentError(`The platform has not read the whole history of ${of} yet.`);
  return confirmedAtEpochMs;
}

/**
 * For what may not be old even where its age is told: an export, which is kept as a file without it, and an instance that counts as new.
 * `why` is given the age and the permitted one in words.
 */
export function requirePermittedAge(sinceEpochMs: number, nowEpochMs: number, maxAgeMs: number, why: (age: string, permitted: string) => string): void {
  if (nowEpochMs - sinceEpochMs > maxAgeMs) throw new ProjectionNotCurrentError(why(duration(nowEpochMs - sinceEpochMs), duration(maxAgeMs)));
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
