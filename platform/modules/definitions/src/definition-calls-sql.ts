/** The questions of `DefinitionCallRepository` for both databases, which differ in how they read JSON and where the tables stand. */
type JsonReading = Readonly<{
  schema: string;
  /** The elements of the JSON array in `column` as rows named `alias`. */
  elements: (column: string, alias: string) => string;
  /** The text at `path` of an element. */
  text: (alias: string, ...path: readonly string[]) => string;
  integer: (alias: string, ...path: readonly string[]) => string;
}>;

export const sqliteJson: JsonReading = {
  schema: "",
  elements: (column, alias) => `json_each(${column}) AS ${alias}`,
  text: (alias, ...path) => `json_extract(${alias}.value, '$${path.map((name) => `.${name}`).reduce((all, one) => all + one)}')`,
  integer: (alias, ...path) => sqliteJson.text(alias, ...path),
};

export const postgresqlJson: JsonReading = {
  schema: "bpmn_platform.",
  elements: (column, alias) => `jsonb_array_elements(${column}::jsonb) AS ${alias}(value)`,
  text: (alias, ...path) => `(${alias}.value #>> ARRAY[${path.map((name) => `'${name}'`).toString()}])`,
  integer: (alias, ...path) => `${postgresqlJson.text(alias, ...path)}::bigint`,
};

const columns = "processes.process_id, processes.version, processes.engine_versions_json, processes.calls_json";

const registered = ({ schema }: JsonReading): string => `
  ${schema}definition_processes AS processes INNER JOIN ${schema}definition_engine_registrations AS registration
    ON registration.process_id = processes.process_id AND registration.version = processes.version AND registration.state = 'registered'
      AND processes.engine_versions_json IS NOT NULL
`;

/** Of two versions with one number, as after Temporal was put back to an older state, the later one counts. */
const newest = (json: JsonReading): string => `
  newest AS (
    SELECT DISTINCT process_id, version FROM (
      SELECT processes.process_id, processes.version, ROW_NUMBER() OVER (
        PARTITION BY ${json.text("number", "processId")} ORDER BY ${json.integer("number", "version")} DESC, processes.version DESC
      ) AS place
      FROM ${registered(json)}, ${json.elements("processes.engine_versions_json", "number")}
    ) AS numbered WHERE place = 1
  )
`;

export const newestProcessesSql = (json: JsonReading): string => `
  WITH ${newest(json)}
  SELECT ${columns} FROM ${json.schema}definition_processes AS processes
  INNER JOIN newest ON newest.process_id = processes.process_id AND newest.version = processes.version
  ORDER BY processes.process_id ASC, processes.version ASC
`;

/** `isAsked` tells whether the name given to it is one of those asked for. */
export const olderCallersSql = (json: JsonReading, isAsked: (name: string) => string, limit: string): string => `
  WITH ${newest(json)}
  SELECT ${columns}, COUNT(*) OVER () AS total FROM ${registered(json)}
  WHERE NOT EXISTS (SELECT 1 FROM newest WHERE newest.process_id = processes.process_id AND newest.version = processes.version)
    AND EXISTS (SELECT 1 FROM ${json.elements("processes.calls_json", "call")} WHERE ${isAsked(json.text("call", "called", "processId"))})
  ORDER BY processes.process_id ASC, processes.version DESC LIMIT ${limit}
`;

export const registeredProcessesSql = (json: JsonReading, [processId, version]: readonly [string, string]): string =>
  `SELECT ${columns} FROM ${registered(json)} WHERE processes.process_id = ${processId} AND processes.version = ${version}`;
