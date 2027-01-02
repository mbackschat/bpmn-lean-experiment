/** The days of history of each stored version, which decide when its ended instances may go. */
import { UndecodableValueError } from "@bpmn-lean/platform-contracts";
import type { StatedHistoryDays, VersionHistoryDays } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

import type { DefinitionReference } from "./contracts.js";
import { encodePostgresqlText } from "./postgresql-definition-values.js";

const table = "bpmn_platform.definition_history_days";
const nowSql = "floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint";

/** How long a file that cannot be read rests until somebody looks again. Only another release reads it otherwise, or a repair of the store. */
export const unreadHistoryDaysRestMs = 86_400_000;

/**
 * The versions whose file is to be read for its days now. An index over the unread rows answers this, so the versions that were read cost
 * nothing, however many there are. One without a row is not among them until `MissingHistoryDays` has added it.
 */
export const unreadHistoryDaysSql = `SELECT process_id, version FROM ${table} WHERE kind = 'notRead' AND read_again_at_epoch_ms <= ${nowSql}`;

/** With the version itself. Without `stated` the version waits for a recovery Worker, which reads its file. */
export async function insertPostgresqlHistoryDays(session: PostgresqlSession, { processId, version }: DefinitionReference, stated: StatedHistoryDays | undefined): Promise<void> {
  await session.query({
    text: `INSERT INTO ${table} (process_id, version, kind, days, stated, read_again_at_epoch_ms) VALUES ($1, $2, $3, $4, $5, $6)`,
    values: [encodePostgresqlText(processId), version, ...stated === undefined ? ["notRead", null, null, 0] : [...statedValues(stated), null]],
  });
}

/** Keeps what was read of a version from before the days were stored; `null` lets its file rest (`unreadHistoryDaysRestMs`). What is stored already stays. */
export async function recordPostgresqlHistoryDays(session: PostgresqlSession, { processId, version }: DefinitionReference, stated: StatedHistoryDays | null): Promise<void> {
  const place = [encodePostgresqlText(processId), version];
  await session.query(stated === null
    ? { text: `UPDATE ${table} SET read_again_at_epoch_ms = ${nowSql} + $3 WHERE process_id = $1 AND version = $2 AND kind = 'notRead'`, values: [...place, unreadHistoryDaysRestMs] }
    : { text: `UPDATE ${table} SET kind = $3, days = $4, stated = $5, read_again_at_epoch_ms = NULL WHERE process_id = $1 AND version = $2 AND kind = 'notRead'`, values: [...place, ...statedValues(stated)] });
}

/** How long a failed attempt to add the missing rows rests. */
const missingRowsRestMs = 3_600_000;

/**
 * Adds the rows of versions that have none. One of which no other record tells is left out until the engine has taken it: a disk may have
 * damaged its name, and a row under that name would keep the repair of the backup guide from writing the right one. A server from before the table can still store such a version while the new release runs
 * beside it, and the file of one without a row would never be read. That takes a look at every version, so a Worker does it when it begins
 * and once a day, and not in the question that it asks several times a second. `now` is in milliseconds of a clock that is never set back.
 */
export class MissingHistoryDays {
  #dueAtMs = -Infinity;

  constructor(private readonly options: Readonly<{ runtime: Pick<PostgresqlRuntime, "query">; now: () => number; reportFailure: (error: unknown) => void }>) {}

  async addWhenDue(): Promise<void> {
    const { runtime, now, reportFailure } = this.options;
    const nowMs = now();
    if (nowMs < this.#dueAtMs) return;
    try {
      await runtime.query({
        text: `INSERT INTO ${table} (process_id, version, kind, read_again_at_epoch_ms) SELECT process_id, version, 'notRead', 0 FROM bpmn_platform.definition_versions AS one
          WHERE NOT EXISTS (SELECT 1 FROM ${table} AS own WHERE own.process_id = one.process_id AND own.version = one.version)
            AND (EXISTS (SELECT 1 FROM bpmn_platform.definition_processes AS other WHERE other.process_id = one.process_id AND other.version = one.version)
              OR EXISTS (SELECT 1 FROM bpmn_platform.definition_engine_registrations AS other WHERE other.process_id = one.process_id AND other.version = one.version))
          ON CONFLICT DO NOTHING`,
      });
      this.#dueAtMs = nowMs + unreadHistoryDaysRestMs;
    } catch (error: unknown) {
      this.#dueAtMs = nowMs + missingRowsRestMs;
      reportFailure(error);
    }
  }
}

/** A version without a row (`MissingHistoryDays`) is one that nobody has read. */
export async function readPostgresqlHistoryDays(session: Pick<PostgresqlSession, "query">, { processId, version }: DefinitionReference): Promise<VersionHistoryDays> {
  const { rows: [row] } = await session.query({
    text: `SELECT kind, days, stated FROM ${table} WHERE process_id = $1 AND version = $2`, values: [encodePostgresqlText(processId), version],
  });
  return row === undefined ? { kind: "notRead" } : decodeHistoryDays(row);
}

function statedValues(stated: StatedHistoryDays): readonly [string, number | null, Uint8Array | null] {
  switch (stated.kind) {
    case "days":
      return [stated.kind, stated.days, null];
    case "none":
      return [stated.kind, null, null];
    case "notUnderstood":
      return [stated.kind, null, encodePostgresqlText(stated.text)];
  }
}

function decodeHistoryDays({ kind, days, stated }: PostgresqlRow): VersionHistoryDays {
  if (kind === "days" && Number.isSafeInteger(days) && (days as number) >= 0) return { kind, days: days as number };
  if (kind === "notUnderstood" && stated instanceof Uint8Array) return { kind, text: decodeExactText(stated) };
  if (kind === "none" || kind === "notRead") return { kind };
  // Read as "none" it would let an operator's default delete what the model may ask to keep.
  throw new UndecodableValueError("the stored days of history of a version are damaged");
}
