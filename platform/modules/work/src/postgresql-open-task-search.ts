/**
 * The search in the lists of open tasks. What a search looks at stands beside each task in the form in which it is compared (`search_text`), and an
 * index has it in the order of the list. So a word that many tasks have ends after as many matches as are counted, and one that few have goes
 * through the entries of the actor's groups and through no row (run 53271786815 on 450,000 open tasks).
 */
import { missingWords } from "@bpmn-lean/platform-contracts";
import type { TaskScopes } from "@bpmn-lean/platform-identity-policy";
import type { PostgresqlQuery, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { anyKeySql, joinByKeySql } from "@bpmn-lean/platform-recovery-runtime";

import { afterClaimedSql, afterSql, anyRankSql, inOrder, lastBytes, openTasks, orderValues, ownSql, pageKeys, scopeValues, withPage } from "./postgresql-open-task-statements.js";
import { TaskPart } from "./task-order.js";
import type { TaskPlace } from "./task-order.js";

/** That each word is a part of `column`. The words are the parameters from the number `first` on. */
const hasWords = (column: string, words: readonly string[], first: number): string => everyOf(words.map((_, index) => `strpos(${column}, $${String(first + index)}::text) > 0`));
const everyOf = (conditions: readonly string[]): string => conditions.reduce((all, one) => `${all} AND ${one}`);
const allOf = (queries: readonly string[]): string => queries.reduce((all, one) => `${all} UNION ALL ${one}`);

/** An entry of the index has no room for a very long text, which then stays in its row (`find_text` in migration 0067). */
const textForms = [["short", "find_text IS NOT NULL", "find_text"], ["long", "find_text IS NULL", "search_text"]] as const;

/** The keys of a free task. Nobody holds it, and the column for that is not in the index, so asking for it would read the row of each. */
const freeKeys = `NULL::bytea AS holder_key, ${inOrder}`;

/**
 * Whether one of the tasks `among` lacks a business key and does not match, over the few that lack one. Only these are looked for first, and a subquery with an
 * OFFSET stays one: together with the rest PostgreSQL took half of all tasks to lack one where nothing was analyzed yet, and went through every task
 * of the groups by another index (run 53302039815).
 */
const lacksKeysSql = (among: string, isFound: string): string => `EXISTS (
          SELECT 1 FROM (SELECT holder_key, group_key, is_named, search_text FROM ${openTasks} WHERE lacks_keys AND ${anyKeySql("group_key")} OFFSET 0) AS lacking WHERE (${among}) AND NOT (${isFound})
        )`;

/**
 * As the page of the inbox without a search: what the actor holds and then the free tasks of their groups, here of those that have every one of `words`.
 * Of each group as many matches are looked for as are counted. A later page is taken from these, and only of a group that has more matches is it looked for
 * behind the place, so that a rare word goes through the group once. `lacks_keys` says that a task that does not match has a key that could not be read.
 */
export function inboxSearchQuery({ holder, groups }: TaskScopes, words: readonly string[], after: TaskPlace | null, rows: number, countTo: number): PostgresqlQuery {
  const firstWord = 5;
  const place = afterSql(firstWord + words.length);
  const inGroup = (groupsOf: string, isForm: string, column: string, behind: string, limit: string) => `SELECT of_group.* FROM ${groupsOf} AS mine (id)
        CROSS JOIN LATERAL (SELECT group_key, ${freeKeys} FROM ${openTasks} WHERE holder_key IS NULL AND group_key = mine.id AND ${isForm} AND ${anyRankSql(behind === "" ? null : after)} AND ${hasWords(column, words, firstWord)} ${behind} ORDER BY ${inOrder} LIMIT ${limit}) AS of_group`;
  const found = textForms.map(([form, isForm, column]) => `found_${form} AS MATERIALIZED (${inGroup("unnest($4::bytea[])", isForm, column, "", "$2")})`);
  const isBehind = after?.part === TaskPart.Free;
  const parts = textForms.flatMap(([form, isForm, column]) => !isBehind ? [] : [
    `more_${form} (id) AS MATERIALIZED (SELECT group_key FROM found_${form} GROUP BY group_key HAVING count(*) >= $2)`,
    `behind_${form} AS MATERIALIZED (${inGroup(`more_${form}`, isForm, column, place, "$1")})`,
  ]);
  const free = allOf(textForms.map(([form]) => !isBehind ? `SELECT ${pageKeys} FROM found_${form}`
    : `SELECT ${pageKeys} FROM found_${form} WHERE group_key NOT IN (SELECT id FROM more_${form}) ${place} UNION ALL SELECT ${pageKeys} FROM behind_${form}`));
  const own = (behind: string, limit: string) => `SELECT ${pageKeys} FROM ${openTasks} WHERE ${ownSql} AND ${hasWords("search_text", words, firstWord)} ${behind} ORDER BY ${inOrder} LIMIT ${limit}`;
  return {
    text: withPage(`
      ${found.toString()}, found_own AS MATERIALIZED (${own("", "$2")}),
      counted AS MATERIALIZED (
        SELECT LEAST($2::bigint, (SELECT count(*) FROM found_own) + (SELECT count(*) FROM found_short) + (SELECT count(*) FROM found_long)) AS tasks_of_list,
          ${lacksKeysSql(`holder_key IS NULL AND group_key = ANY ($4::bytea[]) OR ${ownSql}`, hasWords("search_text", words, firstWord))} AS lacks_keys
      ),
      ${parts.map((part) => `${part}, `).join("")}
      free AS MATERIALIZED (${free}),
      ${isBehind ? "" : `own AS MATERIALIZED (${after === null ? "SELECT * FROM found_own" : own(place, "$1")}),`}
      page AS MATERIALIZED (${isBehind ? "" : "SELECT 0 AS section, own.* FROM own UNION ALL "}SELECT 1 AS section, free.* FROM free ORDER BY section, ${inOrder} LIMIT $1)
    `),
    values: [rows, countTo, ...scopeValues({ holder, groups }), ...words, ...(after === null ? [] : orderValues(after.order))],
  };
}

/**
 * The same of all tasks that somebody holds. `holders` has for each word the holders in whose names it occurs, by their keys. The index gives the tasks in
 * their order, and the text of each is looked up by its key until there are enough. Asked in one step PostgreSQL expected too few matches for that and went
 * through the free tasks as well, which may be a hundred times as many (run 53302039815).
 */
export function claimedSearchQuery(words: readonly string[], holders: readonly (readonly Uint8Array[])[], after: TaskPlace | null, rows: number, countTo: number): PostgresqlQuery {
  const isFound = (table: string) => everyOf(words.map((_, index) => `(strpos(${table}.search_text, $${String(3 + index)}::text) > 0 OR ${table}.holder_key = ANY ($${String(3 + words.length + index)}::bytea[]))`));
  const first = 3 + 2 * words.length;
  const columns = pageKeys.split(/,\s*/u);
  const found = (from: string, limit: string) => `SELECT held.* FROM (
        SELECT ${pageKeys} FROM ${openTasks} WHERE holder_key IS NOT NULL AND ${from} AND holder_key <= ${lastBytes} AND ${anyRankSql(null)} ORDER BY ${pageKeys} OFFSET 0) AS held ${joinByKeySql(openTasks, "task", everyOf(columns.map((column) => `task.${column} = held.${column}`)))}
      WHERE ${isFound("task")} ORDER BY ${columns.map((column) => `held.${column}`).toString()} LIMIT ${limit}`;
  return {
    text: withPage(`
      found AS MATERIALIZED (${found("holder_key >= ''::bytea", "$2")}),
      counted AS MATERIALIZED (
        SELECT (SELECT count(*) FROM found) AS tasks_of_list, ${lacksKeysSql("holder_key IS NOT NULL", isFound("lacking"))} AS lacks_keys
      ),
      page AS MATERIALIZED (SELECT 2 AS section, of_page.* FROM (${after === null ? `SELECT * FROM found ORDER BY ${pageKeys} LIMIT $1` : found(`${afterClaimedSql(first)} AND holder_key >= $${String(first)}::bytea`, "$1")}) AS of_page)
    `),
    values: [rows, countTo, ...words, ...holders, ...(after?.part === TaskPart.Claimed ? [after.holderKey, ...orderValues(after.order)] : [])],
  };
}

/** The whole names of all who hold a task, each found by a step of its own through the index, however many tasks they hold. */
const holdersSql = `
  WITH RECURSIVE named AS (
    SELECT * FROM (SELECT holder_key, holder FROM ${openTasks} WHERE holder_key IS NOT NULL ORDER BY holder_key LIMIT 1) AS first_one
    UNION ALL
    SELECT next_one.* FROM named CROSS JOIN LATERAL (SELECT task.holder_key, task.holder FROM ${openTasks} AS task WHERE task.holder_key > named.holder_key ORDER BY task.holder_key LIMIT 1) AS next_one
  )
  SELECT holder_key, holder FROM named
`;

/** For each of `words` the holders in whose names it occurs. A name can be too long to stand beside each of its tasks, and changes with each claim. */
export async function holdersByWord(runtime: Pick<PostgresqlRuntime, "query">, words: readonly string[]): Promise<readonly (readonly Uint8Array[])[]> {
  const { rows } = await runtime.query({ text: holdersSql });
  const holders = rows.map(({ holder_key: key, holder }) => [key as Uint8Array, Buffer.from(holder as Uint8Array).toString()] as const);
  return words.map((word) => holders.flatMap(([key, name]) => missingWords([word], [name]).length === 0 ? [key] : []));
}
