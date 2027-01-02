/** One SQL owner supplies fresh tables and the supported prior-schema comparison. */
export const definitionSourceOverlaySqliteColumns = [
  "source_overlay_id TEXT",
  "source_overlay_sha256 TEXT CHECK (source_overlay_sha256 IS NULL OR (length(source_overlay_sha256) = 64 AND source_overlay_sha256 NOT GLOB '*[^0-9a-f]*'))",
] as const;
const definitionSourceOverlaySqliteColumnsSql =
  `${definitionSourceOverlaySqliteColumns[0]},\n      ${definitionSourceOverlaySqliteColumns[1]}`;

export const definitionVersionsTableSql = `
      CREATE TABLE definition_versions (
        process_id TEXT NOT NULL,
        version INTEGER NOT NULL CHECK (version > 0),
        source_kind TEXT NOT NULL CHECK (source_kind = 'bpmnSource'),
        source_id TEXT NOT NULL,
        source_sha256 TEXT NOT NULL CHECK (
          length(source_sha256) = 64
          AND source_sha256 NOT GLOB '*[^0-9a-f]*'
        ),
        source_byte_length INTEGER NOT NULL CHECK (source_byte_length >= 0),
        source_declared_encoding TEXT,
        source_decoded_as TEXT CHECK (
          source_decoded_as IS NULL OR source_decoded_as = 'UTF-8'
        ),
      ${definitionSourceOverlaySqliteColumnsSql},
        semantic_profile TEXT NOT NULL,
        start_capabilities_json TEXT NOT NULL CHECK (
          length(start_capabilities_json) > 0
        ),
        human_task_catalog_json TEXT,
        PRIMARY KEY (process_id, version)
      ) STRICT
    `;

/** The engine's answer for a stored version; a version without a row is pending. */
export const definitionEngineRegistrationsTableSql = `
    CREATE TABLE IF NOT EXISTS definition_engine_registrations (
      process_id TEXT NOT NULL,
      version INTEGER NOT NULL CHECK (version > 0),
      state TEXT NOT NULL CHECK (state IN ('registered', 'refused')),
      refusal_code TEXT,
      CHECK (
        (state = 'registered' AND refusal_code IS NULL)
        OR (state = 'refused' AND length(refusal_code) > 0)
      ),
      PRIMARY KEY (process_id, version),
      FOREIGN KEY (process_id, version) REFERENCES definition_versions (process_id, version)
    ) STRICT
  `;

/** The number of a registered version at an engine, named by its first Run; a version without a row was not asked for there yet. */
export const definitionEngineDeploymentsTableSql = `
    CREATE TABLE IF NOT EXISTS definition_engine_deployments (
      first_run_id TEXT NOT NULL CHECK (length(first_run_id) > 0),
      process_id TEXT NOT NULL,
      version INTEGER NOT NULL CHECK (version > 0),
      deployment_id INTEGER NOT NULL CHECK (deployment_id >= 0),
      PRIMARY KEY (first_run_id, process_id, version),
      UNIQUE (first_run_id, deployment_id),
      FOREIGN KEY (process_id, version) REFERENCES definition_versions (process_id, version)
    ) STRICT
  `;

/** The DMN files of the stored versions; a version without a row has none. */
export const definitionDecisionFilesTableSql = `
    CREATE TABLE IF NOT EXISTS definition_decision_files (
      process_id TEXT NOT NULL,
      version INTEGER NOT NULL CHECK (version > 0),
      name TEXT NOT NULL CHECK (length(name) > 0),
      sha256 TEXT NOT NULL CHECK (length(sha256) = 64 AND sha256 NOT GLOB '*[^0-9a-f]*'),
      byte_length INTEGER NOT NULL CHECK (byte_length > 0),
      decisions_json TEXT NOT NULL CHECK (json_type(decisions_json) = 'array'),
      PRIMARY KEY (process_id, version, name),
      FOREIGN KEY (process_id, version) REFERENCES definition_versions (process_id, version)
    ) STRICT
  `;

/**
 * What a stored version declares and calls, why the engine last refused it for its calls (`refusal_json`), and once it is registered
 * the engine's own numbers of its processes and the versions its calls reach. `calls_json` and `direct_json` stay empty where the engine
 * lost the calls. `saved_order` tells across all processes which version was stored after which. A version from before the table has no row,
 * and one without `declared_json` once a later caller calls it: only its number and those of the processes called are known then.
 * The two other tables follow from registered versions and answer who calls a process without reading every version:
 * which version of each process is the newest, and which versions in other files each process of a version reaches.
 */
export const definitionProcessesTableSql = `
    CREATE TABLE IF NOT EXISTS definition_processes (
      process_id TEXT NOT NULL,
      version INTEGER NOT NULL CHECK (version > 0),
      declared_json TEXT CHECK (declared_json IS NULL OR json_type(declared_json) = 'array'),
      saved_order INTEGER CHECK (saved_order > 0),
      called_json TEXT NOT NULL CHECK (json_type(called_json) = 'array'),
      engine_versions_json TEXT CHECK (engine_versions_json IS NULL OR json_type(engine_versions_json) = 'array'),
      calls_json TEXT CHECK (calls_json IS NULL OR json_type(calls_json) = 'object'),
      direct_json TEXT CHECK (direct_json IS NULL OR json_type(direct_json) = 'array'),
      refusal_json TEXT,
      PRIMARY KEY (process_id, version),
      FOREIGN KEY (process_id, version) REFERENCES definition_versions (process_id, version)
    ) STRICT;
    CREATE TABLE IF NOT EXISTS definition_newest_processes (
      name TEXT NOT NULL PRIMARY KEY,
      number INTEGER NOT NULL CHECK (number > 0),
      process_id TEXT NOT NULL,
      version INTEGER NOT NULL,
      FOREIGN KEY (process_id, version) REFERENCES definition_processes (process_id, version)
    ) STRICT, WITHOUT ROWID;
    CREATE TABLE IF NOT EXISTS definition_reached_processes (
      process_id TEXT NOT NULL,
      version INTEGER NOT NULL,
      caller TEXT NOT NULL,
      caller_number INTEGER NOT NULL CHECK (caller_number > 0),
      called TEXT NOT NULL,
      called_number INTEGER NOT NULL CHECK (called_number > 0),
      PRIMARY KEY (process_id, version, caller, called, called_number),
      FOREIGN KEY (process_id, version) REFERENCES definition_processes (process_id, version)
    ) STRICT, WITHOUT ROWID;
    CREATE INDEX IF NOT EXISTS definition_reached_by_called ON definition_reached_processes (called, caller, caller_number, called_number)
  `;

export const definitionSchedulesTableSql = `
    CREATE TABLE IF NOT EXISTS definition_schedules (
      process_id TEXT NOT NULL,
      version INTEGER NOT NULL CHECK (version > 0),
      schedule_id TEXT NOT NULL,
      source_kind TEXT NOT NULL CHECK (source_kind = 'bpmnSource'),
      source_id TEXT NOT NULL,
      source_sha256 TEXT NOT NULL CHECK (
        length(source_sha256) = 64
        AND source_sha256 NOT GLOB '*[^0-9a-f]*'
      ),
      source_byte_length INTEGER NOT NULL CHECK (source_byte_length >= 0),
      source_declared_encoding TEXT,
      source_decoded_as TEXT CHECK (
        source_decoded_as IS NULL OR source_decoded_as = 'UTF-8'
      ),
      ${definitionSourceOverlaySqliteColumnsSql},
      semantic_profile TEXT NOT NULL,
      start_capabilities_json TEXT NOT NULL,
      timer_start_event_id TEXT NOT NULL,
      timer_duration_ms INTEGER CHECK (timer_duration_ms IS NULL OR timer_duration_ms > 0),
      due_at TEXT NOT NULL,
      process_instance_id TEXT NOT NULL,
      host_schedule_id TEXT NOT NULL UNIQUE,
      state TEXT NOT NULL CHECK (state IN (
        'creating', 'creatingHost', 'scheduled', 'cancelling',
        'started', 'refused', 'missed', 'cancelled'
      )),
      cleanup_complete INTEGER NOT NULL CHECK (cleanup_complete IN (0, 1)),
      cancellation_origin TEXT CHECK (
        cancellation_origin IS NULL
        OR cancellation_origin IN ('creatingHost', 'scheduled')
      ),
      process_locator TEXT,
      refusal_code TEXT,
      PRIMARY KEY (process_id, version, schedule_id),
      CHECK (
        (state = 'cancelling' AND cancellation_origin IS NOT NULL)
        OR (state <> 'cancelling' AND cancellation_origin IS NULL)
      ),
      CHECK (
        (state = 'started' AND process_locator IS NOT NULL)
        OR (state <> 'started' AND process_locator IS NULL)
      ),
      CHECK (
        (state = 'refused' AND length(refusal_code) > 0)
        OR (state <> 'refused' AND refusal_code IS NULL)
      ),
      CHECK (
        state IN ('started', 'refused', 'missed', 'cancelled') OR cleanup_complete = 0
      )
    ) STRICT
  `;

/** The instance of a date belongs to one planned start, and to none that is stored as cancelled: such a one starts nothing any more, so its date is free. */
export const definitionSchedulesIndexesSql = `
    CREATE UNIQUE INDEX IF NOT EXISTS definition_schedules_live_process_instance_id
      ON definition_schedules (process_instance_id) WHERE state <> 'cancelled'
  `;

/** Who sent a Message start, empty where that is not known. */
const startedBySqliteColumn = "started_by TEXT CHECK (length(CAST(started_by AS BLOB)) > 0)";

/** Who started a confirmed instance: a person with a name, nobody, or, with both empty, not known. */
export const instanceStarterSqliteColumnsSql = `starter_kind TEXT CHECK (starter_kind IN ('person', 'nobody')),
    ${startedBySqliteColumn},`;
export const instanceStarterSqliteCheckSql = "CHECK ((starter_kind IS 'person') = (started_by IS NOT NULL))";

export const messageStartBusinessKeySqliteColumn = "business_key TEXT CHECK (length(CAST(business_key AS BLOB)) > 0)";

const messageStartOperationSqliteColumnsSql = `message_interface_id TEXT,
      message_interface_operation_id TEXT,`;
/** A start whose Message its Event names without an Operation has neither. */
const messageStartOperationSqliteCheckSql = "CHECK ((message_interface_id IS NULL) = (message_interface_operation_id IS NULL))";

export const messageStartPublicationsTableSql = `
    CREATE TABLE IF NOT EXISTS message_start_publications (
      publication_id TEXT NOT NULL PRIMARY KEY,
      process_id TEXT NOT NULL,
      version INTEGER NOT NULL CHECK (version > 0),
      source_kind TEXT NOT NULL CHECK (source_kind = 'bpmnSource'),
      source_id TEXT NOT NULL,
      source_sha256 TEXT NOT NULL CHECK (
        length(source_sha256) = 64
        AND source_sha256 NOT GLOB '*[^0-9a-f]*'
      ),
      source_byte_length INTEGER NOT NULL CHECK (source_byte_length >= 0),
      source_declared_encoding TEXT,
      source_decoded_as TEXT CHECK (
        source_decoded_as IS NULL OR source_decoded_as = 'UTF-8'
      ),
      ${definitionSourceOverlaySqliteColumnsSql},
      semantic_profile TEXT NOT NULL,
      start_capabilities_json TEXT NOT NULL CHECK (
        length(start_capabilities_json) > 0
      ),
      message_start_event_id TEXT NOT NULL,
      ${messageStartOperationSqliteColumnsSql}
      message_id TEXT NOT NULL,
      process_instance_id TEXT NOT NULL UNIQUE,
      command_id TEXT NOT NULL UNIQUE,
      workflow_id TEXT NOT NULL UNIQUE,
      intent_protocol TEXT NOT NULL,
      intent_sha256 TEXT NOT NULL CHECK (
        length(intent_sha256) = 64
        AND intent_sha256 NOT GLOB '*[^0-9a-f]*'
      ),
      state TEXT NOT NULL CHECK (state IN (
        'reserved', 'starting', 'accepted', 'indeterminate', 'integrityFailure', 'addressTaken'
      )),
      ${messageStartBusinessKeySqliteColumn},
      ${startedBySqliteColumn},
      ${messageStartOperationSqliteCheckSql}
    ) STRICT
  `;

/** The same table before a start could end as one whose address another start holds. */
export function withoutAddressTaken(currentSql: string): string {
  return currentSql.replace(", 'addressTaken'", "");
}

export const definitionSqliteTables = [
  { name: "definition_versions", sql: definitionVersionsTableSql },
  { name: "definition_schedules", sql: definitionSchedulesTableSql },
  { name: "message_start_publications", sql: messageStartPublicationsTableSql },
] as const;

/** Prior admission contained no overlay columns, no business key and no starter, every Message start had an Operation, and a date belonged to its first planned start for good; all other table meaning is identical. */
export function priorDefinitionSqliteTableSql(currentSql: string): string {
  return withoutAddressTaken(currentSql).replace("process_instance_id TEXT NOT NULL,", "process_instance_id TEXT NOT NULL UNIQUE,").replace(definitionSourceOverlaySqliteColumnsSql + ",", "").replace(`,\n      ${messageStartBusinessKeySqliteColumn},\n      ${startedBySqliteColumn}`, "")
    .replace(messageStartOperationSqliteColumnsSql, messageStartOperationSqliteColumnsSql.replaceAll("TEXT,", "TEXT NOT NULL,")).replace(`,\n      ${messageStartOperationSqliteCheckSql}`, "");
}
