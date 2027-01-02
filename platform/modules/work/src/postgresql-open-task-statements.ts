/** The statements of the pages of the open tasks. The database picks the rows by the columns that `stored-open-task.ts` writes beside each task. */
import type { TaskScopes } from "@bpmn-lean/platform-identity-policy";
import type { PostgresqlQuery, PostgresqlRow } from "@bpmn-lean/platform-postgresql-runtime";
import { isReadSql, joinByKeySql, owedActionsValueSql } from "@bpmn-lean/platform-recovery-runtime";

import { boundedKey, TaskPart } from "./task-order.js";
import type { TaskOrder, TaskPlace } from "./task-order.js";

/** By what a task of a page is found again. */
export type RememberedTask = Readonly<Record<"section" | "holder_key" | typeof order[number], unknown>>;

export const rememberedTask = (row: PageRow): RememberedTask => ({
  section: row.section, holder_key: row.holder_key, rank: row.rank, stands_back: row.stands_back, place: row.place, task_process_instance_id: row.task_process_instance_id, element_id: row.element_id,
  activation: row.activation,
});

export type PageRow = PostgresqlRow & Readonly<{
  tasks_of_list: unknown;
  /** Of a search: a business key could not be read of a task that it did not find. */
  lacks_keys: unknown;
  /** 0 for the actor's own tasks, 1 for free ones and 2 in the list of claimed ones, and with all that follows `null` where the page has no task. */
  section: unknown;
  holder_key: unknown;
  holder: unknown;
  rank: unknown;
  stands_back: unknown;
  place: unknown;
  process_instance_id: unknown;
  task_process_instance_id: unknown;
  element_id: unknown;
  activation: unknown;
  observation: unknown;
  read_at_epoch_ms: unknown;
  is_read: unknown;
  later_actions: unknown;
  claim_generation: unknown;
}>;

export const openTasks = "bpmn_platform.work_open_tasks";
const order = ["rank", "stands_back", "place", "task_process_instance_id", "element_id", "activation"] as const;
const orderTypes = ["smallint", "boolean", "bigint", "bytea", "bytea", "bigint"] as const;
export const inOrder = order.toString();
export const pageKeys = `holder_key, ${inOrder}`;

export const lastBytes = "decode(repeat('ff', 3000), 'hex')";

/**
 * True of every row, by the conditions of the table. Where PostgreSQL has analyzed the table it knows that they leave nothing out. Where it has
 * not, as after a restore, it takes a range for one row in 200. Without them it expected so many rows that it collected all tasks of a group, or of
 * all people, before it counted the first thousand (runs 53267841188 and 53270802670). They only help on columns by which the index is searched: an
 * included one leaves the number of rows to fetch as large as before. Behind a place they have no lower end, since a scan begins at the
 * first one that it is given, and that would be the beginning of the group in place of the place.
 */
export const anyRankSql = (after: TaskPlace | null): string => after === null ? "rank BETWEEN 0 AND 100" : "rank <= 100";

const comparedSql = (columns: string, types: readonly string[], first: number): string => `(${columns}) > (${types.map((type, index) => `$${String(first + index)}::${type}`).toString()})`;
/** That a row comes after the place whose values are the parameters from the number `first` on. Both indexes have the columns in this order. */
export const afterSql = (first: number): string => `AND ${comparedSql(inOrder, orderTypes, first)}`;
/** The same among the tasks of all holders, whose key is the first of these values. */
export const afterClaimedSql = (first: number): string => comparedSql(pageKeys, ["bytea", ...orderTypes], first);

export const orderValues = ({ rank, standsBack, place, processInstanceId, elementId, activation }: TaskOrder): readonly unknown[] =>
  [rank, standsBack, place, Buffer.from(processInstanceId), Buffer.from(elementId), activation];

/** What somebody holds. Whom the model names needs no group for it (`TaskAuthorizationPolicy`). */
export const ownSql = "holder_key = $3 AND (group_key = ANY ($4::bytea[]) OR is_named)";

/** `$3` and `$4` of a statement of the inbox. The tasks that name no group are stored with an empty one. */
export const scopeValues = ({ holder, groups }: TaskScopes): readonly unknown[] => [boundedKey(holder), groups.map((group) => boundedKey(group ?? ""))];

/**
 * The page with what a server needs to show it. Everything beside the page is looked up by its key, and `counted` is there also where the page has
 * no task. `$1` is how many rows are read and `$2` how far the list is counted.
 */
export const withPage = (parts: string): string => `
  WITH ${parts}
  SELECT counted.*, page.*, process.process_instance_id, process.observation, reading.read_at_epoch_ms, ${isReadSql("reading")} AS is_read, ${owedActionsValueSql("reading")} AS later_actions,
    task.holder, task.group_id, task.named_person, task.shown_json, task.shown_form, task.shown_hash, claim.claim_generation, claim.actor_id
  FROM counted
  LEFT JOIN page ON true
  ${joinByKeySql("bpmn_platform.work_processes", "process", "process.population_ordinal = page.place")}
  ${joinByKeySql("bpmn_platform.instance_readings", "reading", "reading.process_instance_id = process.process_instance_id")}
  ${joinByKeySql(openTasks, "task", ofTask("task.process_instance_id", "task"))}
  ${joinByKeySql("bpmn_platform.work_claims", "claim", ofTask("claim.hosting_process_instance_id", "claim"))}
  ORDER BY page.section, page.holder_key, ${order.map((column) => `page.${column}`).toString()}
`;

/** That a row of `table` is of the task of a row of the page, whose instance is the one at its place. */
function ofTask(hosting: string, table: string): string {
  return ["task_process_instance_id", "element_id", "activation"].reduce((all, column) => `${all} AND ${table}.${column} = page.${column}`, `${hosting} = process.process_instance_id`);
}

/**
 * First what the actor holds and then the free tasks of their groups. Of each group at most one page is read, in the order of the index, and these
 * are sorted together. The count goes through them in the same way and stops once it has enough. The groups are one
 * value, so the statement is the same for somebody in none and for somebody in very many.
 */
export function inboxQuery({ holder, groups }: TaskScopes, after: TaskPlace | null, rows: number, countTo: number): PostgresqlQuery {
  const afterPlace = after === null ? "" : afterSql(5);
  const ofGroups = (columns: string, limit: string, from: TaskPlace | null) => `SELECT of_group.* FROM unnest($4::bytea[]) AS mine (id)
      CROSS JOIN LATERAL (SELECT ${columns} FROM ${openTasks} WHERE holder_key IS NULL AND group_key = mine.id AND ${anyRankSql(from)} ${from === null ? "" : afterPlace} ORDER BY ${inOrder} LIMIT ${limit}) AS of_group`;
  const free = (from: TaskPlace | null) => `free AS MATERIALIZED (${ofGroups(pageKeys, "$1", from)} ORDER BY ${inOrder} LIMIT $1)`;
  const own = `own AS MATERIALIZED (SELECT ${pageKeys} FROM ${openTasks} WHERE ${ownSql} AND ${anyRankSql(after)} ${afterPlace} ORDER BY ${inOrder} LIMIT $1)`;
  return {
    text: withPage(`
      counted AS MATERIALIZED (
        SELECT LEAST($2::bigint, (SELECT count(*) FROM (${ofGroups("rank", "$2", null)} LIMIT $2) AS free_ones)
          + (SELECT count(*) FROM (SELECT rank FROM ${openTasks} WHERE ${ownSql} AND ${anyRankSql(null)} ORDER BY ${inOrder} LIMIT $2) AS own_ones)) AS tasks_of_list
      ),
      ${after?.part === TaskPart.Free ? `${free(after)}, page AS MATERIALIZED (SELECT 1 AS section, free.* FROM free)` : `${own}, ${free(null)},
      page AS MATERIALIZED (SELECT 0 AS section, own.* FROM own UNION ALL SELECT 1 AS section, free.* FROM free ORDER BY section, ${inOrder} LIMIT $1)`}
    `),
    values: [rows, countTo, ...scopeValues({ holder, groups }), ...(after === null ? [] : orderValues(after.order))],
  };
}

/**
 * Every task that somebody holds, by who holds it. The bytes of names in UTF-8 are in the order of their characters, of which the first 200 count.
 * Behind a place come the further tasks of the same holder and then those of the later ones, at most one page of each, sorted together.
 */
export function claimedQuery(after: TaskPlace | null, rows: number, countTo: number): PostgresqlQuery {
  const claimed = (columns: string, from: string, limit: string) => `SELECT ${columns} FROM ${openTasks} WHERE holder_key IS NOT NULL AND holder_key ${from} ORDER BY holder_key, ${inOrder} LIMIT ${limit}`;
  const ofAll = (lowest: string) => `${lowest} AND holder_key <= ${lastBytes} AND ${anyRankSql(null)}`;
  return {
    text: withPage(`
      counted AS MATERIALIZED (SELECT count(*) AS tasks_of_list FROM (${claimed("rank", ofAll(">= ''::bytea"), "$2")}) AS claimed_ones),
      ${after === null ? "" : `of_same AS MATERIALIZED (${claimed(pageKeys, `= $3::bytea AND ${anyRankSql(after)} ${afterSql(4)}`, "$1")}),`}
      of_others AS MATERIALIZED (${claimed(pageKeys, ofAll(after === null ? ">= ''::bytea" : "> $3::bytea"), "$1")}),
      page AS MATERIALIZED (${after === null ? "" : "SELECT 2 AS section, of_same.* FROM of_same UNION ALL "}SELECT 2 AS section, of_others.* FROM of_others ORDER BY holder_key, ${inOrder} LIMIT $1)
    `),
    values: [rows, countTo, ...(after?.part === TaskPart.Claimed ? [after.holderKey, ...orderValues(after.order)] : [])],
  };
}

/** The tasks of a page that was read before, as they are now, in the same order. One that is gone comes without what is stored of it. */
export function againQuery(rows: readonly RememberedTask[]): PostgresqlQuery {
  const columns = ["section", "holder_key", ...order] as const;
  const types = ["integer", "bytea", ...orderTypes] as const;
  return {
    text: withPage(`
      counted AS MATERIALIZED (SELECT NULL::bigint AS tasks_of_list),
      page (${columns.toString()}) AS MATERIALIZED (SELECT asked.* FROM unnest(${types.map((type, index) => `$${String(index + 1)}::${type}[]`).toString()}) AS asked)
    `),
    values: columns.map((column) => rows.map((row) => row[column])),
  };
}

/** What the engine told of the tasks of `rows`, for those whose text cannot be used. */
export function storedTasksQuery(rows: readonly PageRow[]): PostgresqlQuery {
  return {
    text: `
      SELECT process.process_instance_id, process.public_instance_json, process.work_locator, process.observation, task.task_process_instance_id, task.element_id, task.activation,
        task.task_json, task.structured_task_json, task.worklist_priority, NULL AS claim_generation, NULL AS actor_id
      FROM ${openTasks} AS task
      JOIN bpmn_platform.work_processes AS process ON process.process_instance_id = task.process_instance_id
      WHERE (task.process_instance_id, task.task_process_instance_id, task.element_id, task.activation) IN (SELECT asked.* FROM unnest($1::bytea[], $2::bytea[], $3::bytea[], $4::bigint[]) AS asked)
    `,
    values: [rows.map((row) => row.process_instance_id), rows.map((row) => row.task_process_instance_id), rows.map((row) => row.element_id), rows.map((row) => row.activation)],
  };
}
