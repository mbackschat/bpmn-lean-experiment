import type { ActionHistoryIndexLoss } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import type { AuditFilter } from "./audit-filter.js";
import { isUnreadableRecord } from "./postgresql-audit-record.js";
import { decodeAuditInteger } from "./postgresql-audit-values.js";
import { HistoryName } from "./postgresql-history-damage.js";

type Column = "actor_id" | "action_kind" | "hosting_process_instance_id" | "task_process_instance_id" | "incident_process_instance_id" | "ordinal";

/** An index by which looks find the entries of a selection. `isNullable` says that its first column can be empty, as that of an event from before migration 0052. */
type HistoryIndex = Readonly<{ name: string; columns: readonly Column[]; isNullable?: true }>;

/** A record, its key, by which the check reads each entry, and every other index that a look asks. */
type IndexedRecord = Readonly<{ table: string; key: string; indexes: readonly HistoryIndex[] }>;

const indexedRecords: Readonly<Record<HistoryName, readonly IndexedRecord[]>> = {
  [HistoryName.Work]: [{
    table: "bpmn_platform.audit_work_events", key: "bpmn_platform.audit_work_events_pkey", indexes: [
      { name: "bpmn_platform.audit_work_actor_ordinal_idx", columns: ["actor_id", "ordinal"] },
      { name: "bpmn_platform.audit_work_actor_kind_ordinal_idx", columns: ["actor_id", "action_kind", "ordinal"] },
      { name: "bpmn_platform.audit_work_host_ordinal_idx", columns: ["hosting_process_instance_id", "ordinal"] },
      { name: "bpmn_platform.audit_work_task_process_ordinal_idx", columns: ["task_process_instance_id", "ordinal"] },
    ],
  }, {
    table: "bpmn_platform.work_audit_outbox", key: "bpmn_platform.work_audit_outbox_pkey", indexes: [
      { name: "bpmn_platform.work_audit_outbox_host_ordinal_idx", columns: ["hosting_process_instance_id", "ordinal"], isNullable: true },
    ],
  }],
  [HistoryName.Incident]: [{
    table: "bpmn_platform.audit_incident_events", key: "bpmn_platform.audit_incident_events_pkey", indexes: [
      { name: "bpmn_platform.audit_incident_actor_ordinal_idx", columns: ["actor_id", "ordinal"] },
      { name: "bpmn_platform.audit_incident_actor_kind_ordinal_idx", columns: ["actor_id", "action_kind", "ordinal"] },
      { name: "bpmn_platform.audit_incident_kind_ordinal_idx", columns: ["action_kind", "ordinal"] },
      { name: "bpmn_platform.audit_incident_host_ordinal_idx", columns: ["hosting_process_instance_id", "ordinal"] },
      { name: "bpmn_platform.audit_incident_process_ordinal_idx", columns: ["incident_process_instance_id", "ordinal"] },
    ],
  }, {
    table: "bpmn_platform.operate_incident_action_audit_outbox", key: "bpmn_platform.operate_incident_action_audit_outbox_pkey", indexes: [
      { name: "bpmn_platform.operate_incident_action_audit_outbox_host_ordinal_idx", columns: ["hosting_process_instance_id", "ordinal"], isNullable: true },
    ],
  }],
};

/** The values of the last entry that was counted, in the order of the index. */
type Place = readonly (string | null)[];

/** Before the entries whose first column is empty, which an index holds behind all others and which no comparison with a value finds. */
const beforeEmpty: Place = [null, "0"];

/** How many entries each index holds that is counted to its end, null where the database could not read it or has no such index in use, and how far the next one is counted. */
export type IndexCounting = Readonly<{ counted: Readonly<Record<string, number | null>>; under: Readonly<{ entries: number; after: Place }> | null }>;

export const noIndexCounted: IndexCounting = { counted: {}, under: null };

/** How many entries one statement counts, few enough that it keeps them in the working memory that PostgreSQL has by default. */
const partLength = 25_000;

/**
 * Goes on counting the entries up to `through` by each index of `history`, until all are counted or `isOver` after a part. An entry that an index
 * lost is missing in every selection that is found by it, and nothing else tells.
 */
export async function countedFurther(
  database: Pick<PostgresqlRuntime, "transaction">, history: HistoryName, through: number, { counted: before, under }: IndexCounting, isOver: () => boolean,
): Promise<Readonly<{ counting: IndexCounting; losses: readonly ActionHistoryIndexLoss[] | null }>> {
  const counted: Record<string, number | null> = { ...before };
  let place = under;
  for (const { table, index } of inCountingOrder(history)) {
    if (Object.hasOwn(counted, index.name)) continue;
    let [entries, after]: [number, Place | null] = [place?.entries ?? 0, place?.after ?? null];
    place = null;
    while (!Object.hasOwn(counted, index.name)) {
      const part = await countedPart(database, table, index, through, after);
      entries += part?.entries ?? 0;
      after = part?.last ?? null;
      if (after === null) counted[index.name] = part === null ? null : entries;
      else if (after !== beforeEmpty && isOver()) return { counting: { counted, under: { entries, after } }, losses: null };
    }
  }
  return { counting: { counted, under: null }, losses: lossesOf(history, counted) };
}

/** The key of a table last: whatever is gone from it meanwhile is then rather missed than taken for a loss of another index. */
function inCountingOrder(history: HistoryName): readonly Readonly<{ table: string; index: HistoryIndex }>[] {
  return indexedRecords[history].flatMap(({ table, key, indexes }) => [...indexes, { name: key, columns: ["ordinal"] } satisfies HistoryIndex].map((index) => ({ table, index })));
}

/** What the indexes hold less than the key of their table. Where that cannot be read the check has told its entries as damaged. */
function lossesOf(history: HistoryName, counted: IndexCounting["counted"]): readonly ActionHistoryIndexLoss[] {
  return indexedRecords[history].flatMap(({ table, key, indexes }) => {
    const all = counted[key] ?? null;
    return all === null ? [] : indexes.map(({ name }) => {
      const held = counted[name] ?? null;
      return { index: name, table, entries: held === null ? null : Math.max(0, all - held) };
    }).filter(({ entries }) => entries !== 0);
  });
}

/** How many of the `losses` that a check stored concern a look with `filters`, since PostgreSQL may find its entries by that index. */
export function incompleteIndexes(history: HistoryName, losses: readonly Pick<ActionHistoryIndexLoss, "index">[], filters: readonly AuditFilter[]): number {
  const asked = new Set(filters.flatMap(({ columns }) => columns.map(([column]) => column)));
  const serving = indexedRecords[history].flatMap(({ indexes }) => indexes).filter(({ columns }) => columns.every((column) => column === "ordinal" || asked.has(column)));
  return serving.filter(({ name }) => losses.some(({ index }) => index === name)).length;
}

/** Counts the entries behind `after`, of which `last` is the last, or null where none is left. The answer is null where the database cannot read the index or has none in use. */
async function countedPart(
  database: Pick<PostgresqlRuntime, "transaction">, table: string, { name, columns, isNullable }: HistoryIndex, through: number, after: Place | null,
): Promise<Readonly<{ entries: number; last: Place | null }> | null> {
  const [first] = columns;
  const list = columns.join(", ");
  const values: unknown[] = [through];
  const behind = (from: number) => columns.slice(from).map((column, index) => {
    values.push(after![from + index]);
    const parameter = `$${String(values.length)}`;
    return column === "ordinal" ? `${parameter}::bigint` : column === "action_kind" ? `${parameter}::text` : `decode(${parameter}, 'hex')`;
  }).join(", ");
  const isAmongEmpty = after !== null && after[0] === null;
  const begins = after === null ? isNullable === true ? `${first!} IS NOT NULL` : "true"
    : isAmongEmpty ? `${first!} IS NULL AND ordinal > ${behind(1)}` : `(${list}) > (${behind(0)})`;
  const shown = columns.map((column) => column === "ordinal" ? "ordinal::text" : column === "action_kind" ? "action_kind" : `encode(${column}, 'hex')`).join(", ");
  let row: PostgresqlRow | undefined;
  try {
    row = await database.transaction(async (session) => {
      // Left to choose, PostgreSQL reads and sorts a small table, and the index goes uncounted. Without the index it would sort the whole table for each part.
      const { rows: [settings] } = await session.query<PostgresqlRow>({
        text: `SELECT COALESCE((SELECT indisvalid FROM pg_index WHERE indexrelid = to_regclass($1)), false) AS is_usable,
          ${["seqscan", "bitmapscan", "sort", "incremental_sort"].map((way) => `set_config('enable_${way}', 'off', true)`).join(", ")}`, values: [name],
      });
      return settings?.is_usable !== true ? undefined : (await session.query<PostgresqlRow>({ values, text: `
        WITH part AS MATERIALIZED (SELECT ${list} FROM ${table} WHERE ${begins} ORDER BY ${list} LIMIT ${String(partLength)})
        SELECT (SELECT count(*) FROM part WHERE ordinal <= $1::bigint)::text AS counted, (SELECT ARRAY[${shown}] FROM part OFFSET ${String(partLength - 1)}) AS last
      ` })).rows[0];
    });
  } catch (error: unknown) {
    if (!isUnreadableRecord(error)) throw error;
    return null;
  }
  if (row === undefined) return null;
  const last = (row.last ?? null) as Place | null;
  return { entries: decodeAuditInteger(row.counted, "entries of an index"), last: last ?? (isNullable === true && !isAmongEmpty ? beforeEmpty : null) };
}
