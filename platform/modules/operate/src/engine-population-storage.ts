import type { KnownEnginePopulation } from "./engine-population.js";

/** The columns of the row both stores keep, in the order in which `storedEnginePopulation` gives their values. */
export const enginePopulationColumns = `first_run_id, recorded_at_epoch_ms, same_since_epoch_ms, seen_run_started_at_epoch_ms, seen_history_length,
  seen_at_epoch_ms, older_since_epoch_ms`;

/** What a write takes from the row it proposes when there is one already, in either store's SQL. */
export const replacedEnginePopulationSql = `revision = excluded.revision, looked_at_epoch_ms = excluded.looked_at_epoch_ms,
  first_run_id = excluded.first_run_id, recorded_at_epoch_ms = excluded.recorded_at_epoch_ms, same_since_epoch_ms = excluded.same_since_epoch_ms,
  seen_run_started_at_epoch_ms = excluded.seen_run_started_at_epoch_ms, seen_history_length = excluded.seen_history_length,
  seen_at_epoch_ms = excluded.seen_at_epoch_ms, older_since_epoch_ms = excluded.older_since_epoch_ms`;

export function storedEnginePopulation(known: KnownEnginePopulation | null): readonly (string | number | null)[] {
  return known === null ? [null, null, null, null, null, null, null] : [
    known.firstRunId, known.recordedAtEpochMs, known.sameSinceEpochMs, known.seenRunStartedAtEpochMs, known.seenHistoryLength,
    known.seenAtEpochMs, known.olderSinceEpochMs,
  ];
}

/** The row's revision and engine; PostgreSQL tells a bigint as text. */
export function readEnginePopulationRow(row: Readonly<Record<string, unknown>> | undefined): Readonly<{ revision: number; known: KnownEnginePopulation | null }> {
  if (row === undefined) return { revision: 0, known: null };
  const revision = whole(row.revision);
  if (row.first_run_id === null) return { revision, known: null };
  if (typeof row.first_run_id !== "string" || row.first_run_id.length === 0) throw new TypeError("the stored engine has no first Run");
  return { revision, known: {
    firstRunId: row.first_run_id, recordedAtEpochMs: whole(row.recorded_at_epoch_ms), sameSinceEpochMs: wholeOrNull(row.same_since_epoch_ms),
    seenRunStartedAtEpochMs: whole(row.seen_run_started_at_epoch_ms), seenHistoryLength: whole(row.seen_history_length),
    seenAtEpochMs: whole(row.seen_at_epoch_ms), olderSinceEpochMs: wholeOrNull(row.older_since_epoch_ms),
  } };
}

function wholeOrNull(value: unknown): number | null {
  return value === null ? null : whole(value);
}

function whole(value: unknown): number {
  const number = typeof value === "string" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number) || number < 0) throw new TypeError("the stored engine has a value that is no whole number");
  return number;
}
