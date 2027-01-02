/** The statements of a search in the lists of open tasks, in two forms: over the text beside each task, and over an index that holds it. */
import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";

export const tasks = "bpmn_platform.work_open_tasks";
const order = ["rank", "stands_back", "place", "task_process_instance_id", "element_id", "activation"] as const;
const inOrder = order.toString();

/**
 * What the second form needs. An entry of an index has room for about 2,700 bytes, so a longer text stays in its row, which a small index finds.
 * The last index serves both forms: hardly any task lacks a key that could not be read.
 */
export const textColumn = `ALTER TABLE ${tasks} ADD COLUMN find_text text GENERATED ALWAYS AS (
  CASE WHEN octet_length(search_text) + octet_length(task_process_instance_id) + octet_length(element_id) <= 2200 THEN search_text END) STORED`;
export const textIndexes = [
  `CREATE INDEX work_open_tasks_text_idx ON ${tasks} (group_key, ${inOrder}) INCLUDE (find_text) WHERE holder_key IS NULL AND find_text IS NOT NULL`,
  `CREATE INDEX work_open_tasks_long_text_idx ON ${tasks} (group_key, ${inOrder}) WHERE holder_key IS NULL AND find_text IS NULL`,
] as const;
export const lacksKeysIndex = `CREATE INDEX work_open_tasks_lacks_keys_idx ON ${tasks} (group_key) WHERE lacks_keys`;

/** Where the text stands that a search of the inbox looks at. */
export const TextForm = { Row: "row", Index: "index" } as const;
export type TextForm = typeof TextForm[keyof typeof TextForm];

export type Searcher = Readonly<{ holder: Buffer; groups: readonly Buffer[] }>;

const every = (conditions: readonly string[]): string => conditions.reduce((all, one) => `${all} AND ${one}`);
/** That each word is a part of `column`. The words are the parameters from the number `first` on. */
const hasWords = (column: string, words: readonly string[], first: number): string => every(words.map((_, index) => `strpos(${column}, $${String(first + index)}::text) > 0`));
const ownSql = "holder_key = $3 AND (group_key = ANY ($4::bytea[]) OR is_named)";

/**
 * The first `rows` matches in the order of the list, how many there are up to `countTo`, and whether a task that does not match lacks a key. Of each
 * group no more matches are read than are counted. So a word that many tasks have ends soon, and one that few have goes through all tasks of the groups.
 */
export function searchInbox(form: TextForm, { holder, groups }: Searcher, words: readonly string[], rows: number, countTo: number): PostgresqlQuery {
  const inGroups = (name: string, isIn: string, column: string) => `${name} AS MATERIALIZED (
      SELECT of_group.* FROM unnest($4::bytea[]) AS mine (id)
      CROSS JOIN LATERAL (SELECT ${inOrder} FROM ${tasks} WHERE holder_key IS NULL AND group_key = mine.id ${isIn} AND ${hasWords(column, words, 5)} ORDER BY ${inOrder} LIMIT $2) AS of_group
    )`;
  const parts = form === TextForm.Row ? [inGroups("free", "", "search_text")]
    : [inGroups("short", "AND find_text IS NOT NULL", "find_text"), inGroups("long", "AND find_text IS NULL", "search_text"), "free AS MATERIALIZED (SELECT * FROM short UNION ALL SELECT * FROM long)"];
  return {
    text: `
      WITH ${parts.toString()},
      own AS MATERIALIZED (SELECT ${inOrder} FROM ${tasks} WHERE ${ownSql} AND ${hasWords("search_text", words, 5)} ORDER BY ${inOrder} LIMIT $2),
      page AS MATERIALIZED (SELECT 0 AS section, own.* FROM own UNION ALL SELECT 1 AS section, free.* FROM free ORDER BY section, ${inOrder} LIMIT $1)
      SELECT LEAST($2::bigint, (SELECT count(*) FROM own) + (SELECT count(*) FROM free)) AS tasks_found,
        EXISTS (SELECT 1 FROM ${tasks} WHERE lacks_keys AND holder_key IS NULL AND group_key = ANY ($4::bytea[]) AND NOT (${hasWords("search_text", words, 5)}))
          OR EXISTS (SELECT 1 FROM ${tasks} WHERE lacks_keys AND ${ownSql} AND NOT (${hasWords("search_text", words, 5)})) AS lacks_keys,
        page.*
      FROM (SELECT 1) AS always LEFT JOIN page ON true ORDER BY page.section, ${order.map((column) => `page.${column}`).toString()}
    `,
    values: [rows, countTo, holder, groups, ...words],
  };
}

/** The whole names of all who hold a task, each found by its own step through the index. */
export const holdersSql = `
  WITH RECURSIVE named AS (
    (SELECT holder_key, holder FROM ${tasks} WHERE holder_key IS NOT NULL ORDER BY holder_key LIMIT 1)
    UNION ALL
    SELECT next_one.* FROM named CROSS JOIN LATERAL (SELECT task.holder_key, task.holder FROM ${tasks} AS task WHERE task.holder_key > named.holder_key ORDER BY task.holder_key LIMIT 1) AS next_one
  )
  SELECT holder_key, holder FROM named
`;

/** The same of all held tasks. `holders` has for each word the holders in whose names it occurs. */
export function searchClaimed(words: readonly string[], holders: readonly (readonly unknown[])[], rows: number, countTo: number): PostgresqlQuery {
  const isFound = every(words.map((_, index) => `(strpos(search_text, $${String(3 + index)}::text) > 0 OR holder_key = ANY ($${String(3 + words.length + index)}::bytea[]))`));
  return {
    text: `
      WITH found AS MATERIALIZED (SELECT holder_key, ${inOrder} FROM ${tasks} WHERE holder_key IS NOT NULL AND ${isFound} ORDER BY holder_key, ${inOrder} LIMIT $2)
      SELECT (SELECT count(*) FROM found) AS tasks_found, EXISTS (SELECT 1 FROM ${tasks} WHERE lacks_keys AND holder_key IS NOT NULL AND NOT (${isFound})) AS lacks_keys, page.*
      FROM (SELECT 1) AS always LEFT JOIN (SELECT * FROM found ORDER BY holder_key, ${inOrder} LIMIT $1) AS page ON true ORDER BY page.holder_key, ${order.map((column) => `page.${column}`).toString()}
    `,
    values: [rows, countTo, ...words, ...holders],
  };
}
