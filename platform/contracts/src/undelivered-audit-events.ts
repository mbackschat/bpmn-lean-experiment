import { DamagedEntryKind, DiagnosedFailure, FailureDiagnosis } from "./diagnosed-failure.js";

type AuditEventKind = typeof DamagedEntryKind.WorkAuditEvent | typeof DamagedEntryKind.IncidentAuditEvent;

/** What a look at the action history tells its caller while an event that cannot be read holds back the delivery of the local mode. */
export const AuditDeliveryStandsStillMessage =
  "The action history cannot be shown now, because it does not match everything that was done. No action is lost. Try again in a moment. If it stays so, tell whoever runs the platform: the log of the server or of the recovery Worker says why.";

/** What a look at the action history tells its caller where its records contradict each other and nobody can say which is right. */
export const ActionHistoryUnusableMessage =
  "The action history cannot be shown, because its records do not agree and the platform cannot tell which is right. Every task and every action goes on and is recorded. Trying again does not help: tell whoever runs the platform. The log of the server says why, and the backup and restore guide says under \"If a single record cannot be read\" how to look up who did what meanwhile.";

/**
 * The events of `rows` in their order, up to the first that nobody can read, so that no event is passed over. Where that is the very
 * first, it is thrown, named by its place alone.
 */
export function readableAuditEvents<Row extends Readonly<Record<string, unknown>>, Item>(
  kind: AuditEventKind, rows: readonly Row[], decode: (row: Row) => Item, isDamage: (error: unknown) => boolean,
): readonly Item[] {
  const items: Item[] = [];
  for (const row of rows) {
    try {
      items.push(decode(row));
    } catch (cause: unknown) {
      if (items.length > 0) break;
      // PostgreSQL's driver gives a bigint as text.
      const ordinal = typeof row.ordinal === "string" ? Number(row.ordinal) : row.ordinal as number;
      throw new DiagnosedFailure(isDamage(cause) ? FailureDiagnosis.AuditEventDamaged : FailureDiagnosis.RecordNotUnderstood, {
        entry: { kind, ...(Number.isSafeInteger(ordinal) ? { ordinal } : {}) }, cause,
      });
    }
  }
  return items;
}

/** Whether `error` tells that the delivery stands still at an event that cannot be read. A failure of a database is none of these. */
export function isUnreadableAuditEvent(error: unknown): error is DiagnosedFailure {
  return error instanceof DiagnosedFailure
    && (error.entry?.kind === DamagedEntryKind.WorkAuditEvent || error.entry?.kind === DamagedEntryKind.IncidentAuditEvent);
}

/**
 * Whether `error` ended a look at a history of which no record can be used: they contradict each other beyond single entries, or the local
 * mode has already delivered an event with another text.
 */
export function isHistoryUnusable(error: unknown): boolean {
  if (!(error instanceof Error && error.cause instanceof DiagnosedFailure)) return false;
  return error.cause.diagnosis === FailureDiagnosis.ActionHistoryDisagrees;
}
