/** The time of a statement by the clock of the database, in milliseconds. */
export const nowSql = "(SELECT floor(extract(epoch FROM statement_timestamp()) * 1000)::bigint)";

/** A stored time after this one is from before the clock was put back. Less than a second a clock may be corrected at any time. */
export const latestTimeSql = (now: string): string => `${now} + 1000`;

/** Whether an instance was read, by its row `reading`. A reading of a time to come is from before the clock was put back and counts as none, as in `fresh_readings`. */
export const isReadSql = (reading: string): string => `COALESCE(${reading}.read_at_epoch_ms <= ${latestTimeSql(nowSql)}, false)`;
