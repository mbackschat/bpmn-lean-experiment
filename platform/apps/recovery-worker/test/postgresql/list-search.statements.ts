/** The search in the open tasks over an index that holds their texts, as run 53271786815 decided for it. */
import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";

export const tasks = "bpmn_platform.work_open_tasks";
const order = ["rank", "stands_back", "place", "task_process_instance_id", "element_id", "activation"] as const;
const inOrder = order.toString();

/**
 * What the second form needs. An entry of an index has room for about 2,700 bytes, so a longer text stays in its row, which a small index finds.
 * Hardly any task lacks a key that could not be read.
 */
export const textColumn = `ALTER TABLE ${tasks} ADD COLUMN find_text text GENERATED ALWAYS AS (
  CASE WHEN octet_length(search_text) + octet_length(task_process_instance_id) + octet_length(element_id) <= 2200 THEN search_text END) STORED`;
export const textIndexes = [
  `CREATE INDEX work_open_tasks_text_idx ON ${tasks} (group_key, ${inOrder}) INCLUDE (find_text) WHERE holder_key IS NULL AND find_text IS NOT NULL`,
  `CREATE INDEX work_open_tasks_long_text_idx ON ${tasks} (group_key, ${inOrder}) WHERE holder_key IS NULL AND find_text IS NULL`,
] as const;
export const lacksKeysIndex = `CREATE INDEX work_open_tasks_lacks_keys_idx ON ${tasks} (group_key) WHERE lacks_keys`;

export type Searcher = Readonly<{ holder: Buffer; groups: readonly Buffer[] }>;

const every = (conditions: readonly string[]): string => conditions.reduce((all, one) => `${all} AND ${one}`);
/** That each word is a part of `column`. The words are the parameters from the number `first` on. */
const hasWords = (column: string, words: readonly string[], first: number): string => every(words.map((_, index) => `strpos(${column}, $${String(first + index)}::text) > 0`));
const ownSql = "holder_key = $3 AND (group_key = ANY ($4::bytea[]) OR is_named)";

/**
 * The first `rows` matches in the order of the list, how many there are up to `countTo`, and whether a task that does not match lacks a key. Of each
 * group no more matches are read than are counted. So a word that many tasks have ends soon, and one that few have goes through all tasks of the groups.
 */
export function searchInbox({ holder, groups }: Searcher, words: readonly string[], rows: number, countTo: number): PostgresqlQuery {
  const inGroups = (name: string, isIn: string, column: string) => `${name} AS MATERIALIZED (
      SELECT of_group.* FROM unnest($4::bytea[]) AS mine (id)
      CROSS JOIN LATERAL (SELECT ${inOrder} FROM ${tasks} WHERE holder_key IS NULL AND group_key = mine.id ${isIn} AND ${hasWords(column, words, 5)} ORDER BY ${inOrder} LIMIT $2) AS of_group
    )`;
  const parts = [inGroups("short", "AND find_text IS NOT NULL", "find_text"), inGroups("long", "AND find_text IS NULL", "search_text"), "free AS MATERIALIZED (SELECT * FROM short UNION ALL SELECT * FROM long)"];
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
