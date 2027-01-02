/**
 * A LEFT JOIN of `table` as `name` that looks the rows up for each row before it. `key` compares them with that row, and `table` has an
 * index over it.
 *
 * In a plain join PostgreSQL chooses how the rows are found, by how many it expects. Where the tables were filled since they were last
 * analyzed, as those of the lists are for a while after an update, it expects a few and compares every row with every other: 12.5 million rows
 * and 1.4 seconds at 5,000 instances (2026-12-31), four times that at twice as many. A subquery with an OFFSET stays one, so there is no such choice here.
 */
export function joinByKeySql(table: string, name: string, key: string): string {
  return `LEFT JOIN LATERAL (SELECT * FROM ${table} AS ${name} WHERE ${key} OFFSET 0) AS ${name} ON true`;
}
