import type { ProjectionRead } from "@bpmn-lean/platform-contracts";
import { historyConfirmedAtSql } from "@bpmn-lean/platform-recovery-runtime";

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

/** When the history of an instance was last read whole, over its rows `process` and `execution`. A registration begins with its own time, which is none of a reading. */
export function lastReadAtSql(process: string, execution: string): string {
  return `CASE WHEN ${execution}.head_revision > 0 THEN NULLIF(${process}.history_read_at_epoch_ms, 0) END`;
}

/**
 * The time for `stateConfirmedAt`, as an expression. Of an instance that is closed without a stored end the reading is deleted, and no
 * other comes. What is left is the noted time of its last reading, which may lie minutes before that reading and never after it. One that may
 * go on is read anew instead, as after an update.
 */
export function stateConfirmedAtSql(process: string, execution: string): string {
  return `COALESCE(${historyConfirmedAtSql(process)}, CASE WHEN ${process}.observation = 'closed' THEN ${lastReadAtSql(process, execution)} END)`;
}

/** Why nobody can tell how old a state is. */
export enum Undated {
  Unknown = "unknown",
  StillToCome = "stillToCome",
  NeverWhole = "neverWhole",
}

/**
 * When a state was confirmed last, however long ago: whoever shows an old one tells its age with it. It alone decides which state can be
 * dated, for one instance as for many. `confirmedAt` (`stateConfirmedAtSql`) is a time of the database, 0 where the history was never whole,
 * or `null` where nobody knows one.
 */
export function stateConfirmedAt(confirmedAt: unknown, nowEpochMs: number): number | Undated {
  if (confirmedAt === null) return Undated.Unknown;
  const confirmedAtEpochMs = Number(confirmedAt);
  if (!Number.isSafeInteger(confirmedAtEpochMs) || confirmedAtEpochMs < 0) throw new TypeError("the time at which the state was confirmed is damaged");
  if (confirmedAtEpochMs > nowEpochMs) return Undated.StillToCome;
  return confirmedAtEpochMs === 0 ? Undated.NeverWhole : confirmedAtEpochMs;
}

/** `stateConfirmedAt` of a state that is refused where nobody knows it. `of` names in the reason what the state is of. */
export function requireConfirmedState(confirmedAt: unknown, nowEpochMs: number, of: string): number {
  const at = stateConfirmedAt(confirmedAt, nowEpochMs);
  switch (at) {
    case Undated.Unknown:
      throw new ProjectionNotCurrentError(`The platform does not know when the state of ${of} was last confirmed, as after an update.`);
    case Undated.StillToCome:
      throw new ProjectionNotCurrentError(`The state of ${of} was confirmed at a time that is still to come, as after the clock of the database was put back.`);
    case Undated.NeverWhole:
      throw new ProjectionNotCurrentError(`The platform has not read the whole history of ${of} yet.`);
    default:
      return at;
  }
}

/**
 * For what may not be old even where its age is told: an export, which is kept as a file without it.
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
