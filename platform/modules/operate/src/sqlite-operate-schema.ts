import type { DatabaseSync, SQLOutputValue } from "node:sqlite";

import {
  currentProcessInstanceDatabaseSchemaEpoch,
  incidentOnlyDatabaseSchemaEpoch,
  OperateSchemaResetRequiredError,
  stepOnlyDatabaseSchemaEpoch,
  uncountedDatabaseSchemaEpoch,
} from "./database-schema-epoch.js";

export const processInstanceTableSql = `
  CREATE TABLE process_instances (
    ordinal INTEGER PRIMARY KEY AUTOINCREMENT CHECK (
      ordinal > 0 AND ordinal <= 9007199254740991
    ),
    process_instance_id TEXT NOT NULL,
    process_id TEXT NOT NULL,
    definition_version INTEGER NOT NULL CHECK (definition_version > 0),
    source_sha256 TEXT NOT NULL CHECK (
      length(source_sha256) = 64
      AND source_sha256 NOT GLOB '*[^0-9a-f]*'
    ),
    public_identity_json TEXT NOT NULL CHECK (length(public_identity_json) > 0),
    process_locator TEXT NOT NULL CHECK (length(process_locator) > 0),
    observation TEXT NOT NULL CHECK (observation IN ('active','closed','indeterminate'))
  ) STRICT
`;

const incidentOnlyActionsSql = `
  CREATE TABLE incident_actions (
    action_id TEXT PRIMARY KEY NOT NULL,
    actor_id TEXT NOT NULL,
    hosting_process_instance_id TEXT NOT NULL,
    incident_process_instance_id TEXT NOT NULL,
    incident_element_id TEXT NOT NULL,
    incident_activation INTEGER NOT NULL CHECK (incident_activation > 0),
    incident_generation INTEGER NOT NULL CHECK (
      incident_generation > 0 AND incident_generation <= 9007199254740991
    ),
    action_kind TEXT NOT NULL CHECK (action_kind IN ('retryIncident','cancelIncidentProcess')),
    binding_json TEXT NOT NULL CHECK (length(binding_json) > 0),
    state TEXT NOT NULL CHECK (state IN ('reserved','submitting','committed','rejected','indeterminate','outcomeUnknown')),
    result_json TEXT
  ) STRICT
`;

const stepOnlyActionsSql = `
  CREATE TABLE incident_actions (
    action_id TEXT PRIMARY KEY NOT NULL,
    actor_id TEXT NOT NULL,
    hosting_process_instance_id TEXT NOT NULL,
    incident_process_instance_id TEXT NOT NULL,
    incident_element_id TEXT NOT NULL,
    incident_activation INTEGER NOT NULL CHECK (incident_activation > 0),
    incident_generation INTEGER CHECK (
      incident_generation > 0 AND incident_generation <= 9007199254740991
    ),
    held_step_life TEXT,
    held_step_number INTEGER CHECK (
      held_step_number > 0 AND held_step_number <= 9007199254740991
    ),
    action_kind TEXT NOT NULL CHECK (action_kind IN ('retryIncident','cancelIncidentProcess','releaseHeldStep')),
    binding_json TEXT NOT NULL CHECK (length(binding_json) > 0),
    state TEXT NOT NULL CHECK (state IN ('reserved','submitting','committed','rejected','indeterminate','outcomeUnknown')),
    result_json TEXT,
    CHECK (
      (incident_generation IS NULL) = (action_kind = 'releaseHeldStep')
      AND (held_step_life IS NULL) = (action_kind <> 'releaseHeldStep')
      AND (held_step_number IS NULL) = (action_kind <> 'releaseHeldStep')
    )
  ) STRICT
`;

const actionsSql = `
  CREATE TABLE incident_actions (
    action_id TEXT PRIMARY KEY NOT NULL,
    actor_id TEXT NOT NULL,
    hosting_process_instance_id TEXT NOT NULL,
    incident_process_instance_id TEXT,
    incident_element_id TEXT,
    incident_activation INTEGER CHECK (incident_activation > 0),
    incident_generation INTEGER CHECK (
      incident_generation > 0 AND incident_generation <= 9007199254740991
    ),
    held_step_life TEXT,
    held_step_number INTEGER CHECK (
      held_step_number > 0 AND held_step_number <= 9007199254740991
    ),
    action_kind TEXT NOT NULL CHECK (action_kind IN ('retryIncident','cancelIncidentProcess','cancelInstance','releaseHeldStep')),
    binding_json TEXT NOT NULL CHECK (length(binding_json) > 0),
    state TEXT NOT NULL CHECK (state IN ('reserved','submitting','committed','rejected','indeterminate','outcomeUnknown')),
    result_json TEXT,
    CHECK (
      (incident_process_instance_id IS NULL) = (action_kind = 'cancelInstance')
      AND (incident_element_id IS NULL) = (action_kind = 'cancelInstance')
      AND (incident_activation IS NULL) = (action_kind = 'cancelInstance')
      AND (incident_generation IS NULL) = (action_kind IN ('cancelInstance','releaseHeldStep'))
      AND (held_step_life IS NULL) = (action_kind <> 'releaseHeldStep')
      AND (held_step_number IS NULL) = (action_kind <> 'releaseHeldStep')
    )
  ) STRICT
`;

/** What each finished instance adds to the statistics of its definition version, and the sums (`sqlite-step-statistics.ts`). */
const stepStatisticsObjects: ReadonlyArray<readonly [string, string]> = [
  ["step_contributions", `
    CREATE TABLE step_contributions (
      process_instance_id TEXT PRIMARY KEY NOT NULL,
      final INTEGER NOT NULL CHECK (final = 1),
      contribution_json TEXT NOT NULL CHECK (length(contribution_json) > 0)
    ) STRICT
  `],
  ["step_population_totals", `
    CREATE TABLE step_population_totals (
      process_id TEXT NOT NULL,
      definition_version INTEGER NOT NULL CHECK (definition_version > 0),
      source_sha256 TEXT NOT NULL,
      instances INTEGER NOT NULL,
      stopped_by_engine INTEGER NOT NULL,
      ended_outside_engine INTEGER NOT NULL,
      stopped_unknown INTEGER NOT NULL,
      without_steps INTEGER NOT NULL,
      PRIMARY KEY (process_id, definition_version, source_sha256)
    ) STRICT
  `],
  ["step_totals", `
    CREATE TABLE step_totals (
      process_id TEXT NOT NULL,
      definition_version INTEGER NOT NULL,
      source_sha256 TEXT NOT NULL,
      element_id BLOB NOT NULL,
      open_count INTEGER NOT NULL,
      completed_count INTEGER NOT NULL,
      cancelled_count INTEGER NOT NULL,
      PRIMARY KEY (process_id, definition_version, source_sha256, element_id)
    ) STRICT
  `],
];

const schemaObjects = new Map<string, string>([
  ["process_instances", processInstanceTableSql],
  ["process_instances_process_id_ordinal", `
    CREATE INDEX process_instances_process_id_ordinal
      ON process_instances (process_id, ordinal DESC)
  `],
  ["process_instances_source_sha256_ordinal", `
    CREATE INDEX process_instances_source_sha256_ordinal
      ON process_instances (source_sha256, ordinal DESC)
  `],
  ["process_instances_unique_identity", `
    CREATE UNIQUE INDEX process_instances_unique_identity
      ON process_instances (process_instance_id)
  `],
  ["process_instances_version_ordinal", `
    CREATE INDEX process_instances_version_ordinal
      ON process_instances (definition_version, ordinal DESC)
  `],
  ["process_instances_definition_population", `
    CREATE INDEX process_instances_definition_population
      ON process_instances (
        process_id,
        definition_version,
        source_sha256,
        ordinal ASC
      )
  `],
  ["incident_actions", actionsSql],
  ["incident_action_audit_outbox", `
    CREATE TABLE incident_action_audit_outbox (
      ordinal INTEGER PRIMARY KEY AUTOINCREMENT CHECK (
        ordinal > 0 AND ordinal <= 9007199254740991
      ),
      event_id TEXT NOT NULL UNIQUE,
      action_id TEXT NOT NULL,
      action_outcome TEXT NOT NULL CHECK (action_outcome IN ('reserved','committed','rejected','indeterminate','outcomeUnknown')),
      event_json TEXT NOT NULL CHECK (length(event_json) > 0),
      delivered INTEGER NOT NULL CHECK (delivered IN (0,1)),
      UNIQUE (action_id, action_outcome)
    ) STRICT
  `],
  ["execution_publications", `
    CREATE TABLE execution_publications (
      process_instance_id TEXT PRIMARY KEY NOT NULL,
      identity_json TEXT NOT NULL CHECK (length(identity_json) > 0),
      status TEXT NOT NULL CHECK (status IN ('healthy','gap','unavailable','endedOutside')),
      head_revision INTEGER NOT NULL CHECK (
        head_revision >= 0 AND head_revision <= 9007199254740991
      ),
      producer_head_revision INTEGER CHECK (
        producer_head_revision >= head_revision
        AND producer_head_revision <= 9007199254740991
      ),
      current_json TEXT
    ) STRICT
  `],
  ["execution_publication_batches", `
    CREATE TABLE execution_publication_batches (
      process_instance_id TEXT NOT NULL,
      from_revision INTEGER NOT NULL CHECK (
        from_revision >= 0 AND from_revision <= 9007199254740991
      ),
      through_revision INTEGER NOT NULL CHECK (
        through_revision > from_revision
        AND through_revision <= 9007199254740991
      ),
      command_id TEXT NOT NULL CHECK (length(command_id) > 0),
      batch_json TEXT NOT NULL CHECK (length(batch_json) > 0),
      PRIMARY KEY (process_instance_id, from_revision),
      UNIQUE (process_instance_id, through_revision)
    ) STRICT
  `],
  ["execution_publication_records", `
    CREATE TABLE execution_publication_records (
      process_instance_id TEXT NOT NULL,
      revision INTEGER NOT NULL CHECK (
        revision > 0 AND revision <= 9007199254740991
      ),
      batch_from_revision INTEGER NOT NULL CHECK (
        batch_from_revision >= 0
        AND batch_from_revision < revision
      ),
      record_json TEXT NOT NULL CHECK (length(record_json) > 0),
      PRIMARY KEY (process_instance_id, revision)
    ) STRICT
  `],
  ["flow_node_occurrence_publications", `
    CREATE TABLE flow_node_occurrence_publications (
      process_instance_id TEXT PRIMARY KEY NOT NULL,
      identity_json TEXT NOT NULL CHECK (length(identity_json) > 0),
      status TEXT NOT NULL CHECK (status IN ('healthy','gap','unavailable','endedOutside')),
      head_revision INTEGER NOT NULL CHECK (
        head_revision >= 0 AND head_revision <= 9007199254740991
      ),
      producer_head_revision INTEGER CHECK (
        producer_head_revision >= head_revision
        AND producer_head_revision <= 9007199254740991
      )
    ) STRICT
  `],
  ["flow_node_occurrence_batches", `
    CREATE TABLE flow_node_occurrence_batches (
      process_instance_id TEXT NOT NULL,
      from_revision INTEGER NOT NULL CHECK (
        from_revision >= 0 AND from_revision <= 9007199254740991
      ),
      through_revision INTEGER NOT NULL CHECK (
        through_revision > from_revision
        AND through_revision <= 9007199254740991
      ),
      command_id TEXT NOT NULL CHECK (length(command_id) > 0),
      batch_json TEXT NOT NULL CHECK (length(batch_json) > 0),
      PRIMARY KEY (process_instance_id, from_revision),
      UNIQUE (process_instance_id, through_revision)
    ) STRICT
  `],
  ["flow_node_occurrences", `
    CREATE TABLE flow_node_occurrences (
      hosting_process_instance_id TEXT NOT NULL,
      start_revision INTEGER NOT NULL CHECK (
        start_revision > 0 AND start_revision <= 9007199254740991
      ),
      start_index INTEGER NOT NULL CHECK (
        start_index >= 0 AND start_index <= 9007199254740991
      ),
      occurrence_json TEXT NOT NULL CHECK (length(occurrence_json) > 0),
      PRIMARY KEY (
        hosting_process_instance_id,
        start_revision,
        start_index
      )
    ) STRICT
  `],
  ...stepStatisticsObjects,
]);

const incidentOnlyActionColumns = `action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
  incident_activation, incident_generation, action_kind, binding_json, state, result_json`;

/** The epochs that this release opens without step statistics: their table of actions, and its columns whose values are taken as they are. */
const earlierActions: ReadonlyMap<number, Readonly<{ sql: string; columns: string }>> = new Map([
  [incidentOnlyDatabaseSchemaEpoch, { sql: incidentOnlyActionsSql, columns: incidentOnlyActionColumns }],
  [stepOnlyDatabaseSchemaEpoch, { sql: stepOnlyActionsSql, columns: `${incidentOnlyActionColumns}, held_step_life, held_step_number` }],
  [uncountedDatabaseSchemaEpoch, { sql: actionsSql, columns: `${incidentOnlyActionColumns}, held_step_life, held_step_number` }],
]);

/** Creates, widens or verifies the one exact pre-release Operate schema. */
export function initializeOperateSchema(database: DatabaseSync): void {
  database.exec("BEGIN IMMEDIATE");
  try {
    const version = readNonnegativeInteger(
      database.prepare("PRAGMA user_version").get()?.user_version,
    );
    const objects = readSchemaObjects(database);
    const earlier = earlierActions.get(version);
    if (version === 0 && objects.size === 0) {
      for (const sql of schemaObjects.values()) database.exec(sql);
      database.exec(`PRAGMA user_version = ${currentProcessInstanceDatabaseSchemaEpoch}`);
    } else if (earlier !== undefined) {
      const expected = new Map(schemaObjects).set("incident_actions", earlier.sql);
      for (const [name] of stepStatisticsObjects) expected.delete(name);
      requireExactSchema(objects, expected, database);
      if (earlier.sql !== actionsSql) widenActions(database, earlier.columns);
      for (const [, sql] of stepStatisticsObjects) database.exec(sql);
      requireExactSchema(readSchemaObjects(database), schemaObjects, database);
      database.exec(`PRAGMA user_version = ${currentProcessInstanceDatabaseSchemaEpoch}`);
    } else {
      if (version !== currentProcessInstanceDatabaseSchemaEpoch) throw new OperateSchemaResetRequiredError();
      requireExactSchema(objects, schemaObjects, database);
    }
    database.exec("COMMIT");
  } catch (error: unknown) {
    if (database.isTransaction) database.exec("ROLLBACK");
    throw error;
  }
}

/** Takes every action of an earlier epoch over as it is, into the table whose actions may also name a held step or no step. */
function widenActions(database: DatabaseSync, taken: string): void {
  database.exec("ALTER TABLE incident_actions RENAME TO earlier_incident_actions");
  database.exec(actionsSql);
  database.exec(`INSERT INTO incident_actions (${taken}) SELECT ${taken} FROM earlier_incident_actions`);
  database.exec("DROP TABLE earlier_incident_actions");
}

function requireExactSchema(
  objects: ReadonlyMap<string, string>,
  expected: ReadonlyMap<string, string>,
  database: DatabaseSync,
): void {
  if (objects.size !== expected.size) throw new OperateSchemaResetRequiredError();
  for (const [name, expectedSql] of expected) {
    const actualSql = objects.get(name);
    if (
      actualSql === undefined ||
      normalizeSql(actualSql) !== normalizeSql(expectedSql)
    ) {
      throw new OperateSchemaResetRequiredError();
    }
  }
  const strictTables = database.prepare(`
    SELECT name, strict FROM pragma_table_list
    WHERE schema = 'main' AND name NOT LIKE 'sqlite_%'
    ORDER BY name
  `).all();
  if (
    strictTables.length !== [...expected.values()].filter((sql) => sql.trimStart().startsWith("CREATE TABLE")).length ||
    strictTables.some((row) => row.strict !== 1)
  ) {
    throw new OperateSchemaResetRequiredError();
  }
}

function readSchemaObjects(database: DatabaseSync): ReadonlyMap<string, string> {
  const rows = database.prepare(`
    SELECT name, sql FROM sqlite_schema
    WHERE name NOT LIKE 'sqlite_%'
    ORDER BY name
  `).all();
  return new Map(rows.map((row) => [requireText(row.name), requireText(row.sql)]));
}

function normalizeSql(sql: string): string {
  return sql.replace(/\s+/gu, " ").trim();
}

function requireText(value: SQLOutputValue | undefined): string {
  if (typeof value !== "string" || value.length === 0) {
    throw new OperateSchemaResetRequiredError();
  }
  return value;
}

function readNonnegativeInteger(value: SQLOutputValue | undefined): number {
  const number = typeof value === "bigint" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number) || number < 0) {
    throw new OperateSchemaResetRequiredError();
  }
  return number;
}
