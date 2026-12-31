/** The questions of `DefinitionCallRepository` for both databases, which differ in how a list of names is given and where the tables stand. */
type Dialect = Readonly<{
  schema: string;
  /** The names given as the parameter `place`. */
  names: (place: string) => string;
}>;

export const sqliteCalls: Dialect = { schema: "", names: (place) => `SELECT value FROM json_each(${place})` };
export const postgresqlCalls: Dialect = { schema: "bpmn_platform.", names: (place) => `SELECT unnest(${place}::text[])` };

const registeredColumns = "processes.process_id, processes.version, processes.declared_json, processes.engine_versions_json, processes.calls_json";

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
    FROM ${schema}definition_reached_processes AS reached
    LEFT JOIN ${schema}definition_newest_processes AS asked ON asked.name = reached.called
    INNER JOIN ${schema}definition_newest_processes AS newest
      ON newest.name = reached.caller AND newest.process_id = reached.process_id AND newest.version = reached.version
    WHERE reached.called IN (${names(called)})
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

/** The questions of `replacingFile`; `declared`, `processId` and `version` are the places of its parameters. */
export const replacingFileSql = ({ schema, names }: Dialect, { declared, processId, version }: Readonly<Record<"declared" | "processId" | "version", string>>): string => `
  SELECT newest.name, newest.process_id, newest.version FROM ${schema}definition_newest_processes AS newest
  INNER JOIN ${schema}definition_processes AS later ON later.process_id = newest.process_id AND later.version = newest.version
  WHERE newest.name IN (${names(declared)}) AND newest.process_id <> ${processId} AND later.saved_order > COALESCE((
    SELECT own.saved_order FROM ${schema}definition_processes AS own WHERE own.process_id = ${processId} AND own.version = ${version}
  ), 0)
  ORDER BY later.saved_order DESC, newest.name ASC LIMIT 1
`;

/**
 * The place in the order of saving of a version about to be stored: the next one, or for a lost version that comes back the place of its
 * successors, which it stood before. It is empty where those are from before the platform kept the order.
 */
export const savedOrderSql = ({ schema }: Dialect, { next, processId, version }: Readonly<Record<"next" | "processId" | "version", string>>): string => `
  SELECT CASE WHEN COUNT(*) = 0 THEN ${next} WHEN COUNT(*) = COUNT(processes.saved_order) THEN MIN(processes.saved_order) END
  FROM ${schema}definition_versions AS successor LEFT JOIN ${schema}definition_processes AS processes
    ON processes.process_id = successor.process_id AND processes.version = successor.version
  WHERE successor.process_id = ${processId} AND successor.version > ${version}
`;

/** Of two versions with one number, as after Temporal was put back to an older state, the later one counts. */
export const isNewer = `(excluded.number, excluded.version) >= (held.number, held.version)`;
