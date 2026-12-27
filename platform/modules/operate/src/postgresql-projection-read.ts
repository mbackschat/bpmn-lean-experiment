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

export function requireProjectionMaximumAge(value: number): number {
  if (!Number.isSafeInteger(value) || value < 1) {
    throw new TypeError("projection maximum age must be a positive safe integer");
  }
  return value;
}
