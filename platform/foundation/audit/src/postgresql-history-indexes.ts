import type { ActionHistoryIndexLoss } from "@bpmn-lean/platform-contracts";
import { sqlStateOf } from "@bpmn-lean/platform-postgresql-runtime";
import type { PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import type { AuditFilter } from "./audit-filter.js";
import { isUnreadableRecord } from "./postgresql-history-parts.js";
import { decodeAuditInteger } from "./postgresql-audit-values.js";
import { HistoryName } from "./postgresql-history-damage.js";

type Column = "actor_id" | "action_kind" | "hosting_process_instance_id" | "task_process_instance_id" | "incident_process_instance_id" | "ordinal";

/** An index by which looks find the entries of a selection. Only its first column can be empty, as that of an operator's action about a whole instance, which has no incident. */
type HistoryIndex = Readonly<{ name: string; columns: readonly [Column, ...Column[]] }>;

/** A record, its key, by which the check reads each entry, and every other index that a look asks. */
type IndexedRecord = Readonly<{ table: string; key: string; indexes: readonly HistoryIndex[] }>;

export const indexedRecords: Readonly<Record<HistoryName, readonly IndexedRecord[]>> = {
  [HistoryName.Work]: [{
    table: "bpmn_platform.audit_work_events", key: "bpmn_platform.audit_work_events_pkey", indexes: [
      { name: "bpmn_platform.audit_work_actor_ordinal_idx", columns: ["actor_id", "ordinal"] },
      { name: "bpmn_platform.audit_work_actor_kind_ordinal_idx", columns: ["actor_id", "action_kind", "ordinal"] },
      { name: "bpmn_platform.audit_work_host_ordinal_idx", columns: ["hosting_process_instance_id", "ordinal"] },
      { name: "bpmn_platform.audit_work_task_process_ordinal_idx", columns: ["task_process_instance_id", "ordinal"] },
    ],
  }, {
    table: "bpmn_platform.work_audit_outbox", key: "bpmn_platform.work_audit_outbox_pkey", indexes: [
      { name: "bpmn_platform.work_audit_outbox_host_ordinal_idx", columns: ["hosting_process_instance_id", "ordinal"] },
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
      { name: "bpmn_platform.operate_incident_action_audit_outbox_host_ordinal_idx", columns: ["hosting_process_instance_id", "ordinal"] },
    ],
  }],
};

/** The values of the last entry that was counted, in the order of the index. */
type Place = readonly (string | null)[];

/** Before the entries whose first column is empty, which an index holds behind all others and which no comparison with a value finds. */
const beforeEmpty: Place = [null];

/** Stands for the number of an index where the database refused to count and did not say that it is the index which it cannot read. */
const refused = "refused";
type Held = number | null | typeof refused;

/**
 * How many entries each index holds that is counted to its end, null where the database cannot read it or has no such index in use, and how far
 * the next one is counted, `length` entries a statement. `suspected` are the indexes that lacked some at the first count, while they are counted again.
 */
export type IndexCounting = Readonly<{
  counted: Readonly<Record<string, Held>>;
  under: Readonly<{ entries: number; after: Place | null; length: number }> | null;
  suspected: readonly string[] | null;
}>;

/** The indexes that hold fewer entries than their table or are of no use, and the tables of which one could not be counted, because the database cannot read an entry of the table. */
export type FoundByCounting = Readonly<{ losses: readonly ActionHistoryIndexLoss[]; uncountedTables: readonly string[] }>;

export const noIndexCounted: IndexCounting = { counted: {}, under: null, suspected: null };

/** How many entries one statement counts at most, few enough that it keeps them in the working memory that PostgreSQL has by default. */
const longestPart = 25_000;
/** After a statement that took less, the next one counts twice as many. */
const quickMs = 250;

/**
 * Goes on counting the entries up to `through` by each index of `history`, until all are counted or `isOver` after a part. An entry that an index
 * lost is missing in every selection that is found by it, and nothing else tells. Where one holds fewer than its table, the table is counted once
 * more, since an entry that was put back meanwhile stands only in what was counted after that.
 */
export async function countedFurther(
  database: Pick<PostgresqlRuntime, "transaction">, history: HistoryName, through: number, { counted, under, suspected }: IndexCounting, isOver: () => boolean,
): Promise<Readonly<{ counting: IndexCounting; found: FoundByCounting | null }>> {
  for (;;) {
    const next = inCountingOrder(history).find(({ index }) => !Object.hasOwn(counted, index.name));
    if (next === undefined) {
      const { losses: lacking, uncountedTables } = foundBy(history, counted);
      const losses = lacking.filter(({ index }) => suspected?.includes(index) !== false);
      if (suspected !== null || losses.length === 0) return { counting: { counted, under, suspected }, found: { losses, uncountedTables } };
      suspected = losses.map(({ index }) => index);
      const again = new Set(inCountingOrder(history).filter(({ table }) => losses.some((loss) => loss.table === table)).map(({ index }) => index.name));
      counted = Object.fromEntries(Object.entries(counted).filter(([name]) => !again.has(name)));
      continue;
    }
    const { table, index } = next;
    const { entries, after, length } = under ?? { entries: 0, after: null, length: longestPart };
    const beganAtMs = Date.now();
    const part = await countedPart(database, table, index, { through, after, length });
    if (part === "tooLong") under = { entries, after, length: Math.ceil(length / 2) };
    else if (part === null || part === refused || part.last === null) {
      counted = { ...counted, [index.name]: part === null || part === refused ? part : entries + part.entries };
      under = null;
    } else under = { entries: entries + part.entries, after: part.last, length: Date.now() - beganAtMs < quickMs ? Math.min(longestPart, 2 * length) : length };
    if (under !== null && (part === "tooLong" || under.after !== beforeEmpty) && isOver()) return { counting: { counted, under, suspected }, found: null };
  }
}

/** The indexes of a record with its key as the last: whatever is gone from it while they are counted is then rather missed than taken for a loss of another one. */
export function indexesOf({ key, indexes }: IndexedRecord): readonly HistoryIndex[] {
  return [...indexes, { name: key, columns: ["ordinal"] }];
}

function inCountingOrder(history: HistoryName): readonly Readonly<{ table: string; index: HistoryIndex }>[] {
  return indexedRecords[history].flatMap((record) => indexesOf(record).map((index) => ({ table: record.table, index })));
}

/**
 * What the indexes hold less than the key of their table, or than the fullest of them where the key is of no use. What the key itself lacks the
 * check has told as damaged or missing entries, since it reads them by it.
 *
 * Where the database refused to count by an index, its words do not tell whose fault that is: it names the table too if an index leads behind the
 * end of a sound one, and nothing at all for an entry with a damaged header. The key leads to every entry, so where it was counted to its end the
 * table can be read, and the index is at fault; the other indexes show the same of the key. Otherwise nobody knows, and building the indexes anew
 * would fail at that entry, which the check has told as damaged.
 */
function foundBy(history: HistoryName, counted: IndexCounting["counted"]): FoundByCounting {
  const records = indexedRecords[history].map((record) => {
    const numberIn = (name: string) => typeof counted[name] === "number" ? counted[name] : null;
    const ofKey = numberIn(record.key);
    const fullest = Math.max(-1, ...record.indexes.map(({ name }) => numberIn(name) ?? -1));
    const isUncounted = (name: string) => counted[name] === refused && (name === record.key ? fullest === -1 : ofKey === null);
    const names = indexesOf(record).map(({ name }) => name);
    const losses = names.filter((name) => !isUncounted(name)).map((name) => {
      const held = numberIn(name);
      return { index: name, table: record.table, entries: held === null ? null : Math.max(0, (ofKey ?? fullest) - held) };
    }).filter(({ entries }) => entries !== 0);
    return { losses, uncountedTables: names.some(isUncounted) ? [record.table] : [] };
  });
  return { losses: records.flatMap(({ losses }) => losses), uncountedTables: records.flatMap(({ uncountedTables }) => uncountedTables) };
}

/** How many of the `losses` that a check stored concern a look with `filters`. PostgreSQL can find its entries by every index whose first column it asks for, and reads each by the key. */
export function incompleteIndexes(history: HistoryName, losses: readonly Pick<ActionHistoryIndexLoss, "index">[], filters: readonly AuditFilter[]): number {
  const asked = new Set<string>(["ordinal", ...filters.flatMap(({ columns }) => columns.map(([column]) => column))]);
  return indexedRecords[history].flatMap(indexesOf).filter(({ name, columns: [first] }) => asked.has(first) && losses.some(({ index }) => index === name)).length;
}

/**
 * Counts the `length` entries behind `after`, of which `last` is the last, or null where none is left. The answer is null where the database cannot
 * read the index or has none in use, and `refused` where it cannot read something else, or does not say what. It is "tooLong"
 * where the database ended the statement, as one that has to read each entry from a slow disk: a table that was just put back from a backup
 * cannot be counted in its index alone.
 */
async function countedPart(
  database: Pick<PostgresqlRuntime, "transaction">, table: string, { name, columns }: HistoryIndex, { through, after, length }: Readonly<{ through: number; after: Place | null; length: number }>,
): Promise<Readonly<{ entries: number; last: Place | null }> | "tooLong" | typeof refused | null> {
  const [first, ...others] = columns;
  const list = listSql(columns);
  const values: unknown[] = [through];
  const behind = (compared: readonly Column[], place: Place) => `(${listSql(compared)}) > (${listSql(compared.map((column, index) => {
    values.push(place[index]);
    const parameter = `$${String(values.length)}`;
    return column === "ordinal" ? `${parameter}::bigint` : column === "action_kind" ? `${parameter}::text` : `decode(${parameter}, 'hex')`;
  }))})`;
  const isAmongEmpty = after?.[0] === null;
  const begins = after === null ? `${first} IS NOT NULL` : !isAmongEmpty ? behind(columns, after)
    : after.length === 1 ? `${first} IS NULL` : `${first} IS NULL AND ${behind(others, after.slice(1))}`;
  const shown = listSql(columns.map((column) => column === "ordinal" ? "ordinal::text" : column === "action_kind" ? "action_kind" : `encode(${column}, 'hex')`));
  let row: PostgresqlRow | undefined;
  let indexPath: unknown;
  try {
    row = await database.transaction(async (session) => {
      // Left to choose, PostgreSQL reads and sorts a small table, and the index goes uncounted. Without the index it would sort the whole table for
      // each part. It ends the statement after half of the time that the connection has, and so before the driver, which would cut the connection.
      const { rows: [settings] } = await session.query<PostgresqlRow>({
        text: `SELECT COALESCE((SELECT indisvalid FROM pg_index WHERE indexrelid = to_regclass($1)), false) AS is_usable, pg_relation_filepath(to_regclass($1)) AS index_path,
          ${listSql(["seqscan", "bitmapscan", "sort", "incremental_sort"].map((way) => `set_config('enable_${way}', 'off', true)`))},
          set_config('statement_timeout', (SELECT (setting::bigint / 2)::text FROM pg_settings WHERE name = 'statement_timeout'), true)`, values: [name],
      });
      indexPath = settings?.index_path;
      return settings?.is_usable !== true ? undefined : (await session.query<PostgresqlRow>({ values, plannedAnew: true, text: `
        WITH part AS MATERIALIZED (SELECT ${list} FROM ${table} WHERE ${begins} ORDER BY ${list} LIMIT ${String(length)})
        SELECT (SELECT count(*) FROM part WHERE ordinal <= $1::bigint)::text AS counted, (SELECT ARRAY[${shown}] FROM part OFFSET ${String(length - 1)}) AS last
      ` })).rows[0];
    });
  } catch (error: unknown) {
    if (sqlStateOf(error) === "57014" && length > 1) return "tooLong";
    if (!isUnreadableRecord(error)) throw error;
    return sqlStateOf(error) === indexCorrupted || [indexPath, name.slice(name.indexOf(".") + 1)].some((own) => typeof own === "string" && names(error, own)) ? null : refused;
  }
  if (row === undefined) return null;
  return { entries: decodeAuditInteger(row.counted, "entries of an index"), last: (row.last ?? (isAmongEmpty ? null : beforeEmpty)) as Place | null };
}

/** The expressions as a list of SQL. */
function listSql(expressions: readonly string[]): string {
  return expressions.map((expression, index) => index === 0 ? expression : `, ${expression}`).join("");
}

/** PostgreSQL's code for an index whose content contradicts itself. */
const indexCorrupted = "XX002";

/** Whether the message of the database has this name or path of a file in it, which stands there alike in every language. */
function names(error: unknown, own: string): boolean {
  const message = error instanceof Error ? error.message : "";
  return message.split(own).slice(1).some((behind) => !/^\w/u.test(behind));
}
