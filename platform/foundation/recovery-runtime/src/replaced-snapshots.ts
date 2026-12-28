import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";

/** The tables of one list that is read as numbered snapshots, by their names in SQL. */
export type SnapshotTables = Readonly<{
  /** One row, whose `completed_generation` names the snapshot that is read. */
  control: string;
  /** One row for each snapshot. */
  generations: string;
  /** Rows that refer to a snapshot, and rows that refer to those. */
  items: string;
  contents: string;
}>;

/** The rows of one portion: few enough for a statement's time limit, and enough that millions are gone within the hour. */
export const replacedSnapshotRows = 5_000;

/** A SELECT that finds a row while there is a snapshot nobody needs any more. */
export function replacedSnapshotsPending({ control, generations }: SnapshotTables): string {
  return `
    SELECT 1
    FROM ${generations} AS replaced
    WHERE replaced.generation < (SELECT completed_generation FROM ${control} WHERE singleton = true)
  `;
}

/**
 * Deletes one portion of the replaced snapshots, at most `rows` rows of one table, and says how many. Run it in a transaction
 * of its own. It ends with the first table that had any, so that one large delete is all it does.
 *
 * Replaced is what is older than the complete snapshot. Readers, writers and the marks taken over from an earlier reading
 * use the complete snapshot or the one being built, whose number is higher, and a statement that began before its snapshot
 * was replaced still sees it whole. The complete number only grows, so one that is out of date deletes too little and never
 * too much, and no lock on the control row is needed. The lock on the oldest replaced snapshot makes portions follow one
 * another: of two at once the later one would find the rows it chose gone and take that for the end of their table.
 */
export async function deleteReplacedSnapshots(
  session: PostgresqlSession,
  { control, generations, items, contents }: SnapshotTables,
  rows: number = replacedSnapshotRows,
): Promise<number> {
  const complete = (await session.query({
    text: `
      SELECT (SELECT completed_generation FROM ${control} WHERE singleton = true) AS completed_generation
      FROM ${generations}
      WHERE generation < (SELECT completed_generation FROM ${control} WHERE singleton = true)
      ORDER BY generation LIMIT 1
      FOR UPDATE
    `,
  })).rows[0]?.completed_generation;
  if (complete === undefined) return 0;
  // A row goes before the one it refers to, so a snapshot of which a part is gone always has its own row still.
  for (const table of [contents, items, generations]) {
    const { rowCount } = await session.query({
      text: `
        DELETE FROM ${table}
        WHERE ctid = ANY (ARRAY(
          SELECT ctid FROM ${table} WHERE generation < $1 ORDER BY generation LIMIT $2
        ))
      `,
      values: [complete, rows],
    });
    if (rowCount !== null && rowCount > 0) return rowCount;
  }
  return 0;
}
