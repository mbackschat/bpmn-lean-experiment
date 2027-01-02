import { definitionTimerStartsTableSql, holdStoredTimerStartsSql } from "./definition-timer-start-sqlite-table.js";
import {
  definitionEngineRegistrationsTableSql, definitionSchedulesIndexesSql, definitionSchedulesTableSql, definitionSourceOverlaySqliteColumns, definitionSqliteTables, instanceStarterSqliteCheckSql, instanceStarterSqliteColumnsSql, messageStartPublicationsTableSql, priorDefinitionSqliteTableSql, withoutAddressTaken,
} from "./definition-sqlite-tables.js";
import { decodePublicProcessInstanceIdentity, DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import type { DatabaseSync } from "node:sqlite";

const legacyDefinitionDatabaseSchemaEpoch = 3;
const addressTakenFreeDefinitionDatabaseSchemaEpoch = 6;
const commandBoundIntentDefinitionDatabaseSchemaEpoch = 7;
/** Before versions had DMN files; its tables are the current ones without `definition_decision_files`, which the repository creates. */
const decisionFileFreeDefinitionDatabaseSchemaEpoch = 8;
/** Before timers started instances by themselves; its tables are the current ones without `definition_timer_starts`. */
const timerFreeDefinitionDatabaseSchemaEpoch = 9;
/** Before a Message start had a business key; its tables are the current ones without that column. */
const keylessDefinitionDatabaseSchemaEpoch = 10;
/** Before a version told what it calls; its tables are the current ones without `definition_processes` and the two that follow from it. */
const callFreeDefinitionDatabaseSchemaEpoch = 11;
/** Before the date of a cancelled planned start was free again; its tables are the current ones, but for `definition_schedules`, where an instance belonged to its first entry for good. */
const dateKeepingDefinitionDatabaseSchemaEpoch = 12;
/** Before a Message start could name its Message without an Operation; its tables are the current ones, but for `message_start_publications`, which required one. */
const operationOnlyDefinitionDatabaseSchemaEpoch = 13;
/** Before a start told who began it; its tables are the current ones, but for `confirmed_process_instances` and `message_start_publications`, which had no column for that. */
const starterFreeDefinitionDatabaseSchemaEpoch = 14;
/** Before a start of a process that asks for its starter held the name; its tables are the current ones, and a version of then would end such a start for good. */
const namelessStartDefinitionDatabaseSchemaEpoch = 15;
const currentDefinitionDatabaseSchemaEpoch = 16;
const overlayFreeDefinitionDatabaseSchemaEpoch = 4;
const canonicalEmptyStartCommandSql = "CAST('{\"initialVariables\":[]}' AS BLOB)";

const legacyConfirmedProcessInstancesTableSql = `
  CREATE TABLE confirmed_process_instances (
    process_instance_id TEXT PRIMARY KEY NOT NULL,
    public_instance_json TEXT NOT NULL CHECK (length(public_instance_json) > 0),
    work_locator TEXT NOT NULL CHECK (length(work_locator) > 0),
    direct_intent_json TEXT,
    state TEXT NOT NULL CHECK (
      state IN ('reserved', 'starting', 'indeterminate', 'confirmed', 'integrityFailure')
    ),
    operate_pending INTEGER NOT NULL CHECK (operate_pending IN (0, 1)),
    work_pending INTEGER NOT NULL CHECK (work_pending IN (0, 1)),
    CHECK (
      (state = 'confirmed') OR (operate_pending = 0 AND work_pending = 0)
    )
  ) STRICT
`;

const confirmedWithoutCommandSql = "(direct_start_command IS NULL AND state = 'confirmed')";

export const confirmedProcessInstancesTableSql = `
  CREATE TABLE confirmed_process_instances (
    process_instance_id TEXT PRIMARY KEY NOT NULL,
    public_instance_json TEXT NOT NULL CHECK (length(public_instance_json) > 0),
    work_locator TEXT NOT NULL CHECK (length(work_locator) > 0),
    direct_intent_json TEXT,
    direct_start_command BLOB,
    state TEXT NOT NULL CHECK (
      state IN ('reserved', 'starting', 'indeterminate', 'confirmed', 'integrityFailure', 'addressTaken')
    ),
    operate_pending INTEGER NOT NULL CHECK (operate_pending IN (0, 1)),
    work_pending INTEGER NOT NULL CHECK (work_pending IN (0, 1)),
    ${instanceStarterSqliteColumnsSql}
    CHECK (
      (state = 'confirmed') OR (operate_pending = 0 AND work_pending = 0)
    ),
    CHECK (
      ${confirmedWithoutCommandSql}
      OR (
        direct_intent_json IS NOT NULL
        AND direct_start_command IS NOT NULL
        AND length(direct_start_command) > 0
      )
    ),
    ${instanceStarterSqliteCheckSql}
  ) STRICT
`;

/** The table before a start could end as `addressTaken`, before one without a command could tell its intent and before any told who began it. */
const priorConfirmedProcessInstancesTableSql = withoutAddressTaken(confirmedProcessInstancesTableSql)
  .replace(confirmedWithoutCommandSql, "(direct_intent_json IS NULL AND direct_start_command IS NULL AND state = 'confirmed')")
  .replace(`    ${instanceStarterSqliteColumnsSql}\n`, "").replace(`,\n    ${instanceStarterSqliteCheckSql}`, "");

/** Raised before table access when durable Product 2 data predates the current pre-release schema. */
export class DefinitionSchemaResetRequiredError extends DiagnosedFailure {
  constructor() {
    super(FailureDiagnosis.LocalDefinitionsSchema);
    this.name = "DefinitionSchemaResetRequiredError";
  }
}

/** What this release can open of an earlier Definitions store, and how it refuses another. */
export const definitionSqliteStore = Object.freeze({
  readableEpochs: Object.freeze([
    legacyDefinitionDatabaseSchemaEpoch,
    overlayFreeDefinitionDatabaseSchemaEpoch,
    addressTakenFreeDefinitionDatabaseSchemaEpoch,
    commandBoundIntentDefinitionDatabaseSchemaEpoch,
    decisionFileFreeDefinitionDatabaseSchemaEpoch,
    timerFreeDefinitionDatabaseSchemaEpoch,
    keylessDefinitionDatabaseSchemaEpoch,
    callFreeDefinitionDatabaseSchemaEpoch,
    dateKeepingDefinitionDatabaseSchemaEpoch,
    operationOnlyDefinitionDatabaseSchemaEpoch,
    starterFreeDefinitionDatabaseSchemaEpoch,
    namelessStartDefinitionDatabaseSchemaEpoch,
    currentDefinitionDatabaseSchemaEpoch,
  ]),
  resetRequired: () => new DefinitionSchemaResetRequiredError(),
});

/**
 * Establishes the current epoch on an empty database or transactionally advances
 * an exact supported prior Definitions schema. Every Product 2 repository
 * calls this before creating or reading its own table.
 */
export function requireDefinitionDatabaseSchemaEpoch(
  database: DatabaseSync,
): void {
  database.exec("BEGIN IMMEDIATE");
  try {
    const row = database.prepare("PRAGMA user_version").get();
    const epoch = row?.user_version;
    if (epoch === currentDefinitionDatabaseSchemaEpoch) {
      database.exec("COMMIT");
      return;
    }
    if (typeof epoch === "number" && epoch !== 0 && definitionSqliteStore.readableEpochs.some((readable) => readable === epoch)) {
      if (epoch === legacyDefinitionDatabaseSchemaEpoch) migrateLegacyConfirmedProcessInstances(database);
      if (epoch < addressTakenFreeDefinitionDatabaseSchemaEpoch) migrateSourceOverlayIdentity(database);
      rebuildTable(database, "confirmed_process_instances", confirmedProcessInstancesTableSql);
      rebuildTable(database, "message_start_publications", messageStartPublicationsTableSql);
      if (epoch < keylessDefinitionDatabaseSchemaEpoch) holdStoredTimers(database);
      if (rebuildTable(database, "definition_schedules", definitionSchedulesTableSql)) database.exec(definitionSchedulesIndexesSql);
      database.exec(
        `PRAGMA user_version = ${currentDefinitionDatabaseSchemaEpoch}`,
      );
      database.exec("COMMIT");
      return;
    }
    if (epoch !== 0 || hasUserTables(database)) {
      throw new DefinitionSchemaResetRequiredError();
    }
    database.exec(
      `PRAGMA user_version = ${currentDefinitionDatabaseSchemaEpoch}`,
    );
    database.exec("COMMIT");
  } catch (error: unknown) {
    if (database.isTransaction) {
      database.exec("ROLLBACK");
    }
    throw error;
  }
}

function migrateLegacyConfirmedProcessInstances(database: DatabaseSync): void {
  const table = database.prepare(`
    SELECT sql FROM sqlite_schema
    WHERE type = 'table' AND name = 'confirmed_process_instances'
  `).get();
  if (table === undefined) return;
  if (
    typeof table.sql !== "string" ||
    normalizeSql(table.sql) !== normalizeSql(legacyConfirmedProcessInstancesTableSql) ||
    database.prepare(`
      SELECT 1 FROM sqlite_schema
      WHERE type = 'table' AND name = 'confirmed_process_instances_epoch_3'
    `).get() !== undefined
  ) {
    throw new DefinitionSchemaResetRequiredError();
  }
  database.exec(`
    ALTER TABLE confirmed_process_instances
      RENAME TO confirmed_process_instances_epoch_3;
    ${priorConfirmedProcessInstancesTableSql};
    INSERT INTO confirmed_process_instances (
      process_instance_id,
      public_instance_json,
      work_locator,
      direct_intent_json,
      direct_start_command,
      state,
      operate_pending,
      work_pending
    )
    SELECT
      process_instance_id,
      public_instance_json,
      work_locator,
      direct_intent_json,
      CASE
        WHEN direct_intent_json IS NULL THEN NULL
        ELSE ${canonicalEmptyStartCommandSql}
      END,
      state,
      operate_pending,
      work_pending
    FROM confirmed_process_instances_epoch_3;
    DROP TABLE confirmed_process_instances_epoch_3;
  `);
}

function hasUserTables(database: DatabaseSync): boolean {
  return database.prepare(`
    SELECT 1
    FROM sqlite_schema
    WHERE type = 'table' AND name NOT LIKE 'sqlite_%'
    LIMIT 1
  `).get() !== undefined;
}

function normalizeSql(sql: string): string {
  return sql.replace(/\s+/gu, " ").trim();
}

/** Old public admission allowed no overlay; only its exact snapshots may acquire null. */
function migrateSourceOverlayIdentity(database: DatabaseSync): void {
  const retainedTables = definitionSqliteTables.filter(({ name, sql }) => {
    const retained = database.prepare("SELECT sql FROM sqlite_schema WHERE type = 'table' AND name = ?").get(name);
    if (retained === undefined) return false;
    if (typeof retained.sql !== "string" || normalizeTableSql(retained.sql) !== normalizeTableSql(priorDefinitionSqliteTableSql(sql))) {
      throw new DefinitionSchemaResetRequiredError();
    }
    return true;
  });
  const confirmed = database.prepare("SELECT sql FROM sqlite_schema WHERE type = 'table' AND name = 'confirmed_process_instances'").get();
  if (confirmed !== undefined && (typeof confirmed.sql !== "string" || normalizeTableSql(confirmed.sql) !== normalizeTableSql(priorConfirmedProcessInstancesTableSql))) {
    throw new DefinitionSchemaResetRequiredError();
  }
  for (const table of retainedTables) {
    for (const column of definitionSourceOverlaySqliteColumns) database.exec(`ALTER TABLE ${table.name} ADD COLUMN ${column}`);
  }
  if (database.prepare("SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = 'confirmed_process_instances'").get() === undefined) return;
  const rows = database.prepare("SELECT process_instance_id, public_instance_json, json_type(public_instance_json, '$.definition.sourceOverlay') AS overlay_type, json_set(public_instance_json, '$.definition.sourceOverlay', json('null')) AS migrated FROM confirmed_process_instances").all();
  for (const row of rows) {
    if (row.overlay_type !== null || typeof row.migrated !== "string" || typeof row.process_instance_id !== "string") throw new DefinitionSchemaResetRequiredError();
    const instance = decodePublicProcessInstanceIdentity(JSON.parse(row.migrated));
    database.prepare("UPDATE confirmed_process_instances SET public_instance_json = ? WHERE process_instance_id = ?").run(JSON.stringify(instance), row.process_instance_id);
  }
}

/** Gives the table called `name` the definition `sql` with every row it has, because SQLite cannot widen what a constraint admits; `false` where the store has none of that name. */
function rebuildTable(database: DatabaseSync, name: string, sql: string): boolean {
  if (database.prepare("SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = ?").get(name) === undefined) return false;
  const columns = database.prepare(`PRAGMA table_info(${name})`).all().map((column) => `"${String(column.name)}"`).toString();
  database.exec(`
    ALTER TABLE ${name} RENAME TO ${name}_before;
    ${sql};
    INSERT INTO ${name} (${columns}) SELECT ${columns} FROM ${name}_before;
    DROP TABLE ${name}_before;
  `);
  return true;
}

/** For a store from before timers started instances. */
function holdStoredTimers(database: DatabaseSync): void {
  if (database.prepare("SELECT 1 FROM sqlite_schema WHERE type = 'table' AND name = 'definition_versions'").get() === undefined) return;
  database.exec(definitionEngineRegistrationsTableSql);
  database.exec(definitionTimerStartsTableSql);
  database.exec(holdStoredTimerStartsSql);
}

function normalizeTableSql(sql: string): string {
  return normalizeSql(sql).replace(/CREATE TABLE IF NOT EXISTS /iu, "CREATE TABLE ").replace(/\s*([(),])\s*/gu, "$1");
}
