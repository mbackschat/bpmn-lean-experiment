/** The questions of `DefinitionCallRepository` for both databases, which differ in how a list of names is given and where the tables stand. */
type Dialect = Readonly<{
  schema: string;
  /** The names given as the parameter `place`. */
  names: (place: string) => string;
}>;

export const sqliteCalls: Dialect = { schema: "", names: (place) => `SELECT value FROM json_each(${place})` };
export const postgresqlCalls: Dialect = { schema: "bpmn_platform.", names: (place) => `SELECT unnest(${place}::text[])` };

const registeredColumns = "processes.process_id, processes.version, processes.engine_versions_json, processes.calls_json";

/** The versions that `isAsked` accepts, among those that the engine has. */
export const registeredProcessesSql = ({ schema }: Dialect, isAsked: string): string => `
  SELECT ${registeredColumns} FROM ${schema}definition_processes AS processes
  WHERE processes.engine_versions_json IS NOT NULL AND ${isAsked}
`;

export const newestProcessesSql = ({ schema, names }: Dialect, asked: string): string => `
  SELECT newest.name, newest.number, newest.process_id, newest.version, processes.declared_json, processes.direct_json
  FROM ${schema}definition_newest_processes AS newest
  INNER JOIN ${schema}definition_processes AS processes ON processes.process_id = newest.process_id AND processes.version = newest.version
  WHERE newest.name IN (${names(asked)})
`;

export const reachedByNewestSql = ({ schema, names }: Dialect, asked: string): string => `
  SELECT DISTINCT newest.name, reached.called, reached.called_number FROM ${schema}definition_newest_processes AS newest
  INNER JOIN ${schema}definition_reached_processes AS reached
    ON reached.process_id = newest.process_id AND reached.version = newest.version AND reached.caller = newest.name
  WHERE newest.name IN (${names(asked)})
`;

/** The part of `callersInForceSql` after a place in its order, or all of it where `behind` is null. */
export const afterCaller = (behind: string, caller: string): string => `(${behind} IS NULL OR behind < ${behind} OR (behind = ${behind} AND caller > ${caller}))`;

/** One row at least, for the counts; a row without a caller is none. The callers with something newer to call come first, then by name. */
export const callersInForceSql = ({ schema, names }: Dialect, { called, isAfter, limit }: Readonly<{ called: string; isAfter: string; limit: string }>): string => `
  WITH in_force AS MATERIALIZED (
    SELECT reached.caller, reached.caller_number, reached.process_id, reached.version,
      MAX(CASE WHEN reached.called_number < asked.number THEN 1 ELSE 0 END) AS behind
    FROM ${schema}definition_newest_processes AS asked
    INNER JOIN ${schema}definition_reached_processes AS reached ON reached.called = asked.name
    INNER JOIN ${schema}definition_newest_processes AS newest
      ON newest.name = reached.caller AND newest.process_id = reached.process_id AND newest.version = reached.version
    WHERE asked.name IN (${names(called)})
    GROUP BY reached.caller, reached.caller_number, reached.process_id, reached.version
  ), counted AS (
    SELECT COUNT(*) AS total, COALESCE(SUM(behind), 0) AS total_behind FROM in_force
  ), page AS (
    SELECT * FROM in_force WHERE ${isAfter} ORDER BY behind DESC, caller ASC LIMIT ${limit}
  )
  SELECT counted.total, counted.total_behind, page.caller, page.caller_number, page.process_id, page.version, page.behind
  FROM counted LEFT JOIN page ON 1 = 1 ORDER BY page.behind DESC, page.caller ASC
`;

export const olderCallersSql = ({ schema, names }: Dialect, { called, limit }: Readonly<{ called: string; limit: string }>): string => `
  SELECT caller, caller_number, process_id, version, COUNT(*) OVER () AS total FROM (
    SELECT DISTINCT reached.caller, reached.caller_number, reached.process_id, reached.version FROM ${schema}definition_reached_processes AS reached
    WHERE reached.called IN (${names(called)}) AND NOT EXISTS (
      SELECT 1 FROM ${schema}definition_newest_processes AS newest
      WHERE newest.name = reached.caller AND newest.process_id = reached.process_id AND newest.version = reached.version
    )
  ) AS older ORDER BY caller ASC, caller_number DESC, version DESC LIMIT ${limit}
`;

/** Of two versions with one number, as after Temporal was put back to an older state, the later one counts. */
export const isNewer = `(excluded.number, excluded.version) >= (held.number, held.version)`;
