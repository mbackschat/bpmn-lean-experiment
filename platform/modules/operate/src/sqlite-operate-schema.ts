import type { DatabaseSync, SQLOutputValue } from "node:sqlite";

import {
  callersOnlyDatabaseSchemaEpoch,
  currentProcessInstanceDatabaseSchemaEpoch,
  gaplessDatabaseSchemaEpoch,
  incidentOnlyDatabaseSchemaEpoch,
  keylessDatabaseSchemaEpoch,
  onlyFindingDatabaseSchemaEpoch,
  OperateSchemaResetRequiredError,
  stepOnlyDatabaseSchemaEpoch,
  unboundDatabaseSchemaEpoch,
  uncountedDatabaseSchemaEpoch,
  unreleasedDatabaseSchemaEpoch,
  unsearchedDatabaseSchemaEpoch,
  unsentDatabaseSchemaEpoch,
  untimedDatabaseSchemaEpoch,
} from "./database-schema-epoch.js";
import { businessKeysTableSql } from "./business-keys.js";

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

const occurrencePublicationsSql = (statuses: string) => `
  CREATE TABLE flow_node_occurrence_publications (
    process_instance_id TEXT PRIMARY KEY NOT NULL,
    identity_json TEXT NOT NULL CHECK (length(identity_json) > 0),
    status TEXT NOT NULL CHECK (status IN (${statuses})),
    head_revision INTEGER NOT NULL CHECK (
      head_revision >= 0 AND head_revision <= 9007199254740991
    ),
    producer_head_revision INTEGER CHECK (
      producer_head_revision >= head_revision
      AND producer_head_revision <= 9007199254740991
    )
  ) STRICT
`;

const executionPublicationsSql = (statuses: string) => `
  CREATE TABLE execution_publications (
    process_instance_id TEXT PRIMARY KEY NOT NULL,
    identity_json TEXT NOT NULL CHECK (length(identity_json) > 0),
    status TEXT NOT NULL CHECK (status IN (${statuses})),
    head_revision INTEGER NOT NULL CHECK (
      head_revision >= 0 AND head_revision <= 9007199254740991
    ),
    producer_head_revision INTEGER CHECK (
      producer_head_revision >= head_revision
      AND producer_head_revision <= 9007199254740991
    ),
    current_json TEXT
  ) STRICT
`;

const populationTotalsSql = (addedColumns: string) => `
  CREATE TABLE step_population_totals (
    process_id TEXT NOT NULL,
    definition_version INTEGER NOT NULL CHECK (definition_version > 0),
    source_sha256 TEXT NOT NULL,
    instances INTEGER NOT NULL,
    stopped_by_engine INTEGER NOT NULL,
    ended_outside_engine INTEGER NOT NULL,
    stopped_unknown INTEGER NOT NULL,
    without_steps INTEGER NOT NULL,${addedColumns}
    PRIMARY KEY (process_id, definition_version, source_sha256)
  ) STRICT
`;

const gapColumn = " with_gap INTEGER NOT NULL DEFAULT 0,";

/** What each finished instance adds to the statistics of its definition version, and the sums (`sqlite-step-statistics.ts`). */
const stepStatisticsObjects: ReadonlyArray<readonly [string, string]> = [
  ["step_contributions", `
    CREATE TABLE step_contributions (
      process_instance_id TEXT PRIMARY KEY NOT NULL,
      contribution_json TEXT NOT NULL CHECK (length(contribution_json) > 0)
    ) STRICT
  `],
  ["step_population_totals", populationTotalsSql(`${gapColumn} released INTEGER NOT NULL DEFAULT 0,`)],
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

const enginePopulationSql = `
  CREATE TABLE engine_population (
    singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
    revision INTEGER NOT NULL CHECK (revision > 0),
    looked_at_epoch_ms INTEGER NOT NULL CHECK (looked_at_epoch_ms >= 0),
    first_run_id TEXT CHECK (length(first_run_id) > 0),
    recorded_at_epoch_ms INTEGER CHECK (recorded_at_epoch_ms >= 0),
    same_since_epoch_ms INTEGER CHECK (same_since_epoch_ms >= 0),
    seen_run_started_at_epoch_ms INTEGER CHECK (seen_run_started_at_epoch_ms >= 0),
    seen_history_length INTEGER CHECK (seen_history_length >= 0),
    seen_at_epoch_ms INTEGER CHECK (seen_at_epoch_ms >= 0),
    older_since_epoch_ms INTEGER CHECK (older_since_epoch_ms >= 0),
    CHECK ((first_run_id IS NULL) = (recorded_at_epoch_ms IS NULL) AND (first_run_id IS NULL) = (seen_run_started_at_epoch_ms IS NULL)
      AND (first_run_id IS NULL) = (seen_history_length IS NULL) AND (first_run_id IS NULL) = (seen_at_epoch_ms IS NULL)),
    CHECK (first_run_id IS NOT NULL OR (same_since_epoch_ms IS NULL AND older_since_epoch_ms IS NULL))
  ) STRICT
`;

/** How far the engine's instances were searched for those without a record, and the ones that were found. */
const instanceSearchObjects: ReadonlyArray<readonly [string, string]> = [
  ["instance_search", `
    CREATE TABLE instance_search (
      singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
      revision INTEGER NOT NULL CHECK (revision > 0),
      rests_until_epoch_ms INTEGER NOT NULL CHECK (rests_until_epoch_ms >= 0),
      first_run_id TEXT CHECK (length(first_run_id) > 0),
      searched_to_epoch_ms INTEGER CHECK (searched_to_epoch_ms >= 0),
      daily_at_epoch_ms INTEGER CHECK (daily_at_epoch_ms >= 0),
      foreign_workflows INTEGER NOT NULL CHECK (foreign_workflows >= 0),
      away INTEGER NOT NULL CHECK (away IN (0,1)),
      round_began_at_epoch_ms INTEGER CHECK (round_began_at_epoch_ms >= 0),
      round_from_epoch_ms INTEGER CHECK (round_from_epoch_ms >= 0),
      round_page TEXT CHECK (length(round_page) > 0),
      round_foreign_workflows INTEGER CHECK (round_foreign_workflows >= 0),
      CHECK (first_run_id IS NOT NULL OR (searched_to_epoch_ms IS NULL AND round_began_at_epoch_ms IS NULL)),
      CHECK (searched_to_epoch_ms IS NOT NULL OR away = 1),
      CHECK ((round_began_at_epoch_ms IS NULL) = (round_foreign_workflows IS NULL)),
      CHECK (round_began_at_epoch_ms IS NOT NULL OR (round_from_epoch_ms IS NULL AND round_page IS NULL))
    ) STRICT
  `],
  ["unrecorded_instances", `
    CREATE TABLE unrecorded_instances (
      process_instance_id TEXT PRIMARY KEY NOT NULL,
      definition_json TEXT CHECK (length(definition_json) > 0),
      deployment_id INTEGER CHECK (deployment_id >= 0),
      start_state TEXT NOT NULL CHECK (start_state IN ('unasked','undecided','committed')),
      asks_at_epoch_ms INTEGER NOT NULL CHECK (asks_at_epoch_ms >= 0),
      CHECK ((definition_json IS NULL) <> (deployment_id IS NULL))
    ) STRICT
  `],
  ["unrecorded_instances_due", `
    CREATE INDEX unrecorded_instances_due
      ON unrecorded_instances (asks_at_epoch_ms, process_instance_id)
  `],
];

const businessKeyObjects: ReadonlyArray<readonly [string, string]> = [["business_keys", businessKeysTableSql]];

/** When each stopped instance was first read as stopped (`SqliteExecutionPublicationRepository`). */
const noticedStopObjects: ReadonlyArray<readonly [string, string]> = [
  ["noticed_stops", `
    CREATE TABLE noticed_stops (
      process_instance_id TEXT PRIMARY KEY NOT NULL,
      noticed_at_epoch_ms INTEGER NOT NULL CHECK (noticed_at_epoch_ms >= 0)
    ) STRICT
  `],
  ["noticed_stops_noticed_at", `
    CREATE INDEX noticed_stops_noticed_at
      ON noticed_stops (noticed_at_epoch_ms, process_instance_id)
  `],
];

const takenUpInstancesSql = `
  CREATE TABLE taken_up_instances (
    process_instance_id TEXT PRIMARY KEY NOT NULL
  ) STRICT
`;

/** When the short round is due again, and what the engine told of deployments without a version here. */
const engineStartObjects: ReadonlyArray<readonly [string, string]> = [
  ["short_instance_search", `
    CREATE TABLE short_instance_search (
      singleton INTEGER PRIMARY KEY CHECK (singleton = 1),
      rests_until_epoch_ms INTEGER NOT NULL CHECK (rests_until_epoch_ms >= 0)
    ) STRICT
  `],
  ["unrecorded_deployments", `
    CREATE TABLE unrecorded_deployments (
      deployment_id INTEGER PRIMARY KEY CHECK (deployment_id >= 0),
      process_id TEXT NOT NULL CHECK (length(process_id) > 0),
      source_sha256 TEXT NOT NULL CHECK (length(source_sha256) = 64 AND source_sha256 NOT GLOB '*[^0-9a-f]*')
    ) STRICT
  `],
];

/** What was sent from outside by a name, each once under its identifier (`sent-messages.ts`). */
const sentCommandObjects: ReadonlyArray<readonly [string, string]> = [
  ["sent_commands", `
    CREATE TABLE sent_commands (
      kind TEXT NOT NULL CHECK (kind IN ('message','signal')),
      command_id TEXT NOT NULL CHECK (octet_length(command_id) BETWEEN 1 AND 1020),
      actor_id TEXT NOT NULL CHECK (octet_length(actor_id) > 0),
      sent_at_epoch_ms INTEGER NOT NULL CHECK (sent_at_epoch_ms >= 0),
      asks_at_epoch_ms INTEGER NOT NULL CHECK (asks_at_epoch_ms >= 0),
      content_sha256 TEXT NOT NULL CHECK (length(content_sha256) = 64 AND content_sha256 NOT GLOB '*[^0-9a-f]*'),
      engine_sha256 TEXT NOT NULL CHECK (length(engine_sha256) = 64 AND engine_sha256 NOT GLOB '*[^0-9a-f]*'),
      name TEXT NOT NULL CHECK (octet_length(name) BETWEEN 1 AND 65536),
      receivers TEXT CHECK (receivers IN ('waitingOrStart','waiting','start')),
      business_key TEXT CHECK (octet_length(business_key) <= 1020),
      process_instance_id TEXT CHECK (octet_length(process_instance_id) <= 65536),
      value_names_json TEXT NOT NULL CHECK (octet_length(value_names_json) BETWEEN 1 AND 65536),
      result_json TEXT CHECK (length(result_json) > 0),
      answered_at_epoch_ms INTEGER CHECK (answered_at_epoch_ms >= 0),
      PRIMARY KEY (kind, command_id),
      CHECK ((kind = 'message') = (receivers IS NOT NULL)),
      CHECK ((result_json IS NULL) = (answered_at_epoch_ms IS NULL))
    ) STRICT
  `],
  ["sent_commands_open", `
    CREATE INDEX sent_commands_open ON sent_commands (kind, asks_at_epoch_ms) WHERE answered_at_epoch_ms IS NULL
  `],
  ["sent_commands_newest", `
    CREATE INDEX sent_commands_newest ON sent_commands (sent_at_epoch_ms DESC, kind, command_id)
  `],
];

/** When each running instance was last read and since when the engine does not know it, and the releases of those (`instance-release.ts`). */
const releaseObjects: ReadonlyArray<readonly [string, string]> = [
  ["engine_readings", `
    CREATE TABLE engine_readings (
      process_instance_id TEXT PRIMARY KEY NOT NULL,
      read_at_epoch_ms INTEGER CHECK (read_at_epoch_ms >= 0),
      unknown_since_epoch_ms INTEGER CHECK (unknown_since_epoch_ms >= 0)
    ) STRICT
  `],
  ["instance_releases", `
    CREATE TABLE instance_releases (
      release_id TEXT PRIMARY KEY NOT NULL,
      actor_id TEXT NOT NULL CHECK (length(actor_id) > 0),
      recorded_at_epoch_ms INTEGER NOT NULL CHECK (recorded_at_epoch_ms >= 0),
      first_run_id TEXT NOT NULL CHECK (length(first_run_id) > 0),
      temporal_put_back INTEGER NOT NULL CHECK (temporal_put_back IN (0,1)),
      instances INTEGER NOT NULL CHECK (instances BETWEEN 1 AND 200)
    ) STRICT
  `],
  ["released_instances", `
    CREATE TABLE released_instances (
      process_instance_id TEXT PRIMARY KEY NOT NULL,
      release_id TEXT NOT NULL,
      cause TEXT NOT NULL CHECK (cause IN ('expected','tooEarly')),
      unknown_since_epoch_ms INTEGER NOT NULL CHECK (unknown_since_epoch_ms >= 0),
      last_read_at_epoch_ms INTEGER CHECK (last_read_at_epoch_ms >= 0),
      asks_at_epoch_ms INTEGER NOT NULL CHECK (asks_at_epoch_ms >= 0),
      running_since_epoch_ms INTEGER CHECK (running_since_epoch_ms >= 0)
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
  ["execution_publications", executionPublicationsSql("'healthy','gap','unavailable','endedOutside','released'")],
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
  ["execution_history_gaps", `
    CREATE TABLE execution_history_gaps (
      process_instance_id TEXT NOT NULL,
      after_revision INTEGER NOT NULL CHECK (
        after_revision >= 0 AND after_revision <= 9007199254740991
      ),
      through_revision INTEGER NOT NULL CHECK (
        through_revision > after_revision
        AND through_revision <= 9007199254740991
      ),
      noticed_at_epoch_ms INTEGER NOT NULL CHECK (
        noticed_at_epoch_ms >= 0 AND noticed_at_epoch_ms <= 9007199254740991
      ),
      early INTEGER NOT NULL CHECK (early IN (0,1)),
      PRIMARY KEY (process_instance_id, after_revision)
    ) STRICT
  `],
  ["flow_node_occurrence_publications", occurrencePublicationsSql("'healthy','gap','unavailable','endedOutside','lost'")],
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
  ["engine_population", enginePopulationSql],
  ...instanceSearchObjects,
  ["taken_up_instances", takenUpInstancesSql],
  ...engineStartObjects,
  ...releaseObjects,
  ...businessKeyObjects,
  ...noticedStopObjects,
  ...sentCommandObjects,
]);

/** What an epoch lacks that this release opens by adding it. Those that release no instance also get the tables that take one widened. */
const addedObjects: ReadonlyMap<number, ReadonlyArray<readonly [string, string]>> = new Map([
  [unboundDatabaseSchemaEpoch, [["engine_population", enginePopulationSql], ...instanceSearchObjects, ["taken_up_instances", takenUpInstancesSql], ...engineStartObjects, ...releaseObjects, ...businessKeyObjects, ...noticedStopObjects, ...sentCommandObjects]],
  [unsearchedDatabaseSchemaEpoch, [...instanceSearchObjects, ["taken_up_instances", takenUpInstancesSql], ...engineStartObjects, ...releaseObjects, ...businessKeyObjects, ...noticedStopObjects, ...sentCommandObjects]],
  [onlyFindingDatabaseSchemaEpoch, [["taken_up_instances", takenUpInstancesSql], ...engineStartObjects, ...releaseObjects, ...businessKeyObjects, ...noticedStopObjects, ...sentCommandObjects]],
  [callersOnlyDatabaseSchemaEpoch, [...engineStartObjects, ...releaseObjects, ...businessKeyObjects, ...noticedStopObjects, ...sentCommandObjects]],
  [unreleasedDatabaseSchemaEpoch, [...releaseObjects, ...businessKeyObjects, ...noticedStopObjects, ...sentCommandObjects]],
  [keylessDatabaseSchemaEpoch, [...businessKeyObjects, ...noticedStopObjects, ...sentCommandObjects]],
  [untimedDatabaseSchemaEpoch, [...noticedStopObjects, ...sentCommandObjects]],
  [unsentDatabaseSchemaEpoch, sentCommandObjects],
]);

const unreleasedExecutionsSql = executionPublicationsSql("'healthy','gap','unavailable','endedOutside'");
const executionColumns = "process_instance_id, identity_json, status, head_revision, producer_head_revision, current_json";
const countedColumns = `process_id, definition_version, source_sha256, instances, stopped_by_engine,
  ended_outside_engine, stopped_unknown, without_steps`;

const incidentOnlyActionColumns = `action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
  incident_activation, incident_generation, action_kind, binding_json, state, result_json`;

/**
 * The epochs that this release opens, with their table of actions, and its columns whose values are taken as they are. Only
 * the last has step statistics.
 */
const earlierActions: ReadonlyMap<number, Readonly<{ sql: string; columns: string }>> = new Map([
  [incidentOnlyDatabaseSchemaEpoch, { sql: incidentOnlyActionsSql, columns: incidentOnlyActionColumns }],
  [stepOnlyDatabaseSchemaEpoch, { sql: stepOnlyActionsSql, columns: `${incidentOnlyActionColumns}, held_step_life, held_step_number` }],
  [uncountedDatabaseSchemaEpoch, { sql: actionsSql, columns: `${incidentOnlyActionColumns}, held_step_life, held_step_number` }],
  [gaplessDatabaseSchemaEpoch, { sql: actionsSql, columns: `${incidentOnlyActionColumns}, held_step_life, held_step_number` }],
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
    const added = addedObjects.get(version);
    if (version === 0 && objects.size === 0) {
      for (const sql of schemaObjects.values()) database.exec(sql);
      database.exec(`PRAGMA user_version = ${currentProcessInstanceDatabaseSchemaEpoch}`);
    } else if (added !== undefined) {
      const releases = version === keylessDatabaseSchemaEpoch || version === untimedDatabaseSchemaEpoch || version === unsentDatabaseSchemaEpoch;
      const expected = new Map(schemaObjects);
      if (!releases) expected.set("execution_publications", unreleasedExecutionsSql).set("step_population_totals", populationTotalsSql(gapColumn));
      for (const [name] of added) expected.delete(name);
      requireExactSchema(objects, expected, database);
      for (const [, sql] of added) database.exec(sql);
      if (!releases) {
        widen(database, "execution_publications", executionColumns);
        widen(database, "step_population_totals", `${countedColumns}, with_gap`);
      }
      if (version !== unsentDatabaseSchemaEpoch) noticeStops(database);
      requireExactSchema(readSchemaObjects(database), schemaObjects, database);
      database.exec(`PRAGMA user_version = ${currentProcessInstanceDatabaseSchemaEpoch}`);
    } else if (earlier !== undefined) {
      const counted = version === gaplessDatabaseSchemaEpoch;
      const expected = new Map(schemaObjects).set("incident_actions", earlier.sql)
        .set("flow_node_occurrence_publications", occurrencePublicationsSql("'healthy','gap','unavailable','endedOutside'"))
        .set("execution_publications", unreleasedExecutionsSql)
        .set("step_population_totals", populationTotalsSql(""));
      expected.delete("execution_history_gaps");
      expected.delete("engine_population");
      expected.delete("taken_up_instances");
      for (const [name] of [...instanceSearchObjects, ...engineStartObjects, ...releaseObjects, ...businessKeyObjects, ...noticedStopObjects, ...sentCommandObjects]) expected.delete(name);
      if (!counted) for (const [name] of stepStatisticsObjects) expected.delete(name);
      requireExactSchema(objects, expected, database);
      if (earlier.sql !== actionsSql) widen(database, "incident_actions", earlier.columns);
      if (counted) {
        widen(database, "step_population_totals", countedColumns);
      } else for (const [, sql] of stepStatisticsObjects) database.exec(sql);
      database.exec(schemaObjects.get("execution_history_gaps")!);
      database.exec(enginePopulationSql);
      database.exec(takenUpInstancesSql);
      for (const [, sql] of [...instanceSearchObjects, ...engineStartObjects, ...releaseObjects, ...businessKeyObjects, ...noticedStopObjects, ...sentCommandObjects]) database.exec(sql);
      widen(database, "execution_publications", executionColumns);
      widen(database, "flow_node_occurrence_publications", "process_instance_id, identity_json, status, head_revision, producer_head_revision");
      noticeStops(database);
      // What was a contradiction and what was only gone had one status: each is asked for once more, and a contradiction found again.
      database.exec("UPDATE flow_node_occurrence_publications SET status = 'unavailable' WHERE status = 'gap'");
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

/** The stops an earlier epoch holds are noticed now, since it kept no time of them. */
function noticeStops(database: DatabaseSync): void {
  database.exec(`
    INSERT INTO noticed_stops
    SELECT process_instance_id, CAST(unixepoch('subsec') * 1000 AS INTEGER) FROM execution_publications
    WHERE status = 'endedOutside' OR (status <> 'released' AND json_extract(current_json, '$.stopped') IS NOT NULL)
  `);
}

/** Takes every row of an earlier epoch over as it is, into the table that admits more. */
function widen(database: DatabaseSync, table: string, taken: string): void {
  database.exec(`ALTER TABLE ${table} RENAME TO earlier_${table}`);
  database.exec(schemaObjects.get(table)!);
  database.exec(`INSERT INTO ${table} (${taken}) SELECT ${taken} FROM earlier_${table}`);
  database.exec(`DROP TABLE earlier_${table}`);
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
