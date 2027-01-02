import { byDecisionThenProcess, decisionFileSqlColumns, decisionFileSqlValues, decodeDecisionFiles } from "./definition-decision-files.js";
import { definitionDecisionFilesTableSql, definitionEngineDeploymentsTableSql, definitionEngineRegistrationsTableSql, definitionProcessesTableSql, definitionVersionsTableSql } from "./definition-sqlite-tables.js";
import { decodeStoredSourceOverlayIdentity, sourceOverlaySqlValues } from "./definition-overlay-values.js";
import { afterCaller, callersInForceSql, isNewer, newestProcessesSql, olderCallersSql, sqliteCalls, reachedByNewestSql, registeredProcessesSql, replacingFileSql, savedOrderSql } from "./definition-calls-sql.js";
import {
  decodeCaller, decodeCallerInForce, decodeFileProcess, decodeNewest, decodePending, decodeReached, decodeRegistered, noCallsSqlValue, processesOf, processesSqlValues, refusalSqlValue, registeredSqlValues, storedName,
} from "./definition-processes.js";
import type { RegisteredDefinition } from "@bpmn-lean/platform-engine-gateway";
import { exactRows } from "@bpmn-lean/platform-recovery-runtime";
import { DatabaseSync } from "node:sqlite";
import type { SQLOutputValue } from "node:sqlite";

import {
  DamagedEntryKind,
  UndecodableValueError,
  decodeCanonicalHumanTaskCatalogV1,
  serializeHumanTaskCatalogV1,
  publicationDefinition,
} from "@bpmn-lean/platform-contracts";
import type { HumanTaskCatalogV1, PublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";

import { versionKey } from "./contracts.js";
import { failTheList, readableEntries, waitingEntries, type PassOver } from "./damaged-entries.js";
import type { NumberedProcess } from "./called-ways.js";
import type {
  CallRefusal,
  CallerInForce,
  CallerPlace,
  DecisionElsewhere,
  DefinitionCallRepository,
  DefinitionHistoryDaysRepository,
  DefinitionDeploymentNumberRepository,
  DefinitionEngineRegistration,
  DefinitionEngineRegistrationRepository,
  DefinitionMetadata,
  DefinitionNumberRepository,
  DefinitionReference,
  DefinitionRepository,
  HumanTaskCatalogRepository,
  NewDefinitionMetadata,
  NewestProcess,
  PendingDefinitionReference,
  PendingProcesses,
  RegisteredProcesses,
  StoredCaller,
  StoredDecisionFile,
  StoredFileProcess,
  StoredNumbers,
  StoredProcesses,
  UnregisteredVersion,
} from "./contracts.js";
import {
  decodeDefinitionStartCapabilities,
  encodeDefinitionStartCapabilities,
} from "./definition-capabilities.js";
import type { NewTimerStart } from "./definition-timer-start-contracts.js";
import { definitionTimerStartsTableSql } from "./definition-timer-start-sqlite-table.js";
import { decodeEngineRegistration, storedNumbersOf, storedTexts, storedVersionNumber, unplacedFirst } from "./definition-values.js";
import { insertSqliteTimerStart } from "./sqlite-definition-timer-start-repository.js";
import { immediately } from "./sqlite-immediate-transaction.js";
import {
  DefinitionSchemaResetRequiredError,
  requireDefinitionDatabaseSchemaEpoch,
} from "./database-schema-epoch.js";

const defaultBusyTimeoutMs = 5_000;

/** Why the engine did not take a version for its calls, or the platform's words for the end of one. */
const callRefusalSql = "UPDATE definition_processes SET refusal_json = ? WHERE process_id = ? AND version = ?";

const metadataColumns = `
  definition.process_id,
  definition.version,
  definition.source_kind,
  definition.source_id,
  definition.source_sha256,
  definition.source_byte_length,
  definition.source_declared_encoding,
  definition.source_decoded_as,
  definition.source_overlay_id, definition.source_overlay_sha256, definition.semantic_profile,
  definition.start_capabilities_json
`;

/** The definitions a listing offers: every stored version but those the engine refused. */
const listedDefinitionsSql = `
  SELECT * FROM definition_versions AS listed
  WHERE NOT EXISTS (
    SELECT 1 FROM definition_engine_registrations AS registration
    WHERE registration.process_id = listed.process_id
      AND registration.version = listed.version
      AND registration.state = 'refused'
  )
`;

/** Durable process-local definition-version allocation backed by one SQLite database. */
export class SqliteDefinitionRepository implements
  DefinitionRepository,
  DefinitionNumberRepository,
  DefinitionEngineRegistrationRepository,
  DefinitionDeploymentNumberRepository,
  DefinitionCallRepository,
  DefinitionHistoryDaysRepository,
  HumanTaskCatalogRepository
{
  readonly #database: DatabaseSync;

  constructor(
    databaseFile: string,
    busyTimeoutMs: number = defaultBusyTimeoutMs,
  ) {
    requirePositiveSafeInteger(busyTimeoutMs, "busyTimeoutMs");
    this.#database = new DatabaseSync(databaseFile);
    this.#database.exec(`PRAGMA busy_timeout = ${busyTimeoutMs}`);
    try {
      requireDefinitionDatabaseSchemaEpoch(this.#database);
      initializeSchema(this.#database);
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  get isOpen(): boolean {
    return this.#database.isOpen;
  }

  async allocateNext(
    metadata: NewDefinitionMetadata,
    humanTaskCatalog: HumanTaskCatalogV1 | null,
    decisionFiles: ReadonlyArray<StoredDecisionFile>,
    above = 0,
    timerStart?: NewTimerStart,
    processes?: StoredProcesses,
  ): Promise<DefinitionMetadata> {
    return this.#insert(metadata, humanTaskCatalog, decisionFiles, timerStart, processes, () => requirePositiveSafeIntegerField(this.#database.prepare(
      "SELECT MAX(COALESCE(MAX(version), 0), ?) + 1 AS next_version FROM definition_versions WHERE process_id = ?",
    ).get(above, metadata.processId), "next_version"))!;
  }

  async allocateAt(
    metadata: NewDefinitionMetadata,
    humanTaskCatalog: HumanTaskCatalogV1 | null,
    decisionFiles: ReadonlyArray<StoredDecisionFile>,
    version: number,
    timerStart?: NewTimerStart,
    processes?: StoredProcesses,
  ): Promise<DefinitionMetadata | null> {
    return this.#insert(metadata, humanTaskCatalog, decisionFiles, timerStart, processes, () => this.#database.prepare(
      "SELECT 1 FROM definition_versions WHERE process_id = ? AND version = ?",
    ).get(metadata.processId, version) === undefined ? version : null);
  }

  async storedNumbers(processId: string): Promise<StoredNumbers> {
    return storedNumbersOf(this.#database.prepare(`
      SELECT definition.version, registration.state FROM definition_versions AS definition
      LEFT JOIN definition_engine_registrations AS registration ON registration.process_id = definition.process_id AND registration.version = definition.version
      WHERE definition.process_id = ?
    `).all(processId));
  }

  /** Inserts a version under the number that `place` finds in the same transaction, or nothing where it finds none. */
  #insert(
    metadata: NewDefinitionMetadata,
    humanTaskCatalog: HumanTaskCatalogV1 | null,
    decisionFiles: ReadonlyArray<StoredDecisionFile>,
    timerStart: NewTimerStart | undefined,
    processes: StoredProcesses | undefined,
    place: () => number | null,
  ): DefinitionMetadata | null {
    const files = decisionFiles.map(decisionFileSqlValues);
    const names = processesSqlValues(processesOf(metadata.processId, processes));
    const humanTaskCatalogJson = humanTaskCatalog === null
      ? null
      : encodeBoundCatalog(metadata, humanTaskCatalog);
    this.#database.exec("BEGIN IMMEDIATE");
    try {
      const version = place();
      if (version === null) {
        this.#database.exec("ROLLBACK");
        return null;
      }
      this.#database.prepare(`
        INSERT INTO definition_versions (
          process_id,
          version,
          source_kind,
          source_id,
          source_sha256,
          source_byte_length,
          source_declared_encoding,
          source_decoded_as,
          source_overlay_id, source_overlay_sha256, semantic_profile,
          start_capabilities_json,
          human_task_catalog_json
        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
      `).run(
        metadata.processId,
        version,
        metadata.source.kind,
        metadata.source.id,
        metadata.source.sha256,
        metadata.source.byteLength,
        metadata.source.declaredEncoding,
        metadata.source.decodedAs,
        ...sourceOverlaySqlValues(metadata.sourceOverlay),
        metadata.semanticProfile,
        encodeDefinitionStartCapabilities(metadata.startCapabilities),
        humanTaskCatalogJson,
      );
      for (const file of files) {
        this.#database.prepare(`INSERT INTO definition_decision_files (process_id, version, ${decisionFileSqlColumns}) VALUES (?, ?, ?, ?, ?, ?)`)
          .run(metadata.processId, version, ...file);
      }
      this.#database.prepare(`
        INSERT INTO definition_processes (process_id, version, declared_json, called_json, saved_order)
        VALUES (?1, ?2, ?3, ?4, (${savedOrderSql(sqliteCalls, { next: "(SELECT COALESCE(MAX(saved_order), 0) + 1 FROM definition_processes)", processId: "?1", version: "?2" })}))
      `).run(metadata.processId, version, ...names);
      insertSqliteTimerStart(this.#database, metadata, version, timerStart);
      this.#database.exec("COMMIT");
      return {
        ...metadata,
        source: { ...metadata.source },
        sourceOverlay: decodeStoredSourceOverlayIdentity(...sourceOverlaySqlValues(metadata.sourceOverlay)),
        startCapabilities: decodeDefinitionStartCapabilities(
          encodeDefinitionStartCapabilities(metadata.startCapabilities),
        ),
        version,
      };
    } catch (error: unknown) {
      if (this.#database.isTransaction) {
        this.#database.exec("ROLLBACK");
      }
      throw error;
    }
  }

  async historyDays(): Promise<null> {
    return null;
  }

  async decisionFiles(reference: DefinitionReference): Promise<ReadonlyArray<StoredDecisionFile>> {
    return decodeDecisionFiles(this.#database.prepare(
      `SELECT ${decisionFileSqlColumns} FROM definition_decision_files WHERE process_id = ? AND version = ?`,
    ).all(reference.processId, reference.version));
  }

  async decisionsElsewhere({ processId, version }: DefinitionReference): Promise<ReadonlyArray<DecisionElsewhere>> {
    return this.#database.prepare(`
      WITH own AS (
        SELECT key.value AS decision, file.sha256 FROM definition_decision_files AS file, json_each(file.decisions_json) AS key
        WHERE file.process_id = ?1 AND file.version = ?2
      ), newest AS (
        SELECT process_id, MAX(version) AS version FROM (${listedDefinitionsSql}) AS listed_version GROUP BY process_id
      )
      SELECT DISTINCT own.decision, file.process_id, file.version
      FROM newest INNER JOIN definition_decision_files AS file ON file.process_id = newest.process_id AND file.version = newest.version, json_each(file.decisions_json) AS key, own
      WHERE own.decision = key.value AND own.sha256 <> file.sha256 AND file.process_id <> ?1
    `).all(processId, version).map((row) => ({
      decision: String(row.decision), processId: String(row.process_id), version: Number(row.version),
    })).sort(byDecisionThenProcess);
  }

  async listLatest(passOver: PassOver = failTheList): Promise<ReadonlyArray<DefinitionMetadata>> {
    return readableEntries(DamagedEntryKind.DefinitionVersion, exactRows(this.#database.prepare(`
      SELECT ${metadataColumns}
      FROM (${listedDefinitionsSql}) AS definition
      INNER JOIN (
        SELECT process_id, MAX(version) AS version
        FROM (${listedDefinitionsSql})
        GROUP BY process_id
      ) AS current
        ON current.process_id = definition.process_id
        AND current.version = definition.version
      ORDER BY definition.process_id ASC
    `)), decodeMetadata, passOver);
  }

  async listVersions(
    processId: string,
    passOver: PassOver = failTheList,
  ): Promise<ReadonlyArray<DefinitionMetadata>> {
    return readableEntries(DamagedEntryKind.DefinitionVersion, exactRows(this.#database.prepare(`
      SELECT ${metadataColumns}
      FROM (${listedDefinitionsSql}) AS definition
      WHERE definition.process_id = ?
      ORDER BY definition.version ASC
    `), processId), decodeMetadata, passOver);
  }

  async listPendingEngineRegistrations(
    processId?: string,
  ): Promise<ReadonlyArray<PendingDefinitionReference>> {
    const pending = this.#database.prepare(`
      SELECT CAST(definition.process_id AS BLOB) AS process_id, definition.version
      FROM definition_versions AS definition
      WHERE (? IS NULL OR definition.process_id = ?)
        AND NOT EXISTS (
          SELECT 1 FROM definition_engine_registrations AS registration
          WHERE registration.process_id = definition.process_id
            AND registration.version = definition.version
        )
      ORDER BY definition.process_id ASC, definition.version ASC
    `);
    // As a number, one integer beyond 2^53 would fail the read of every row.
    pending.setReadBigInts(true);
    return unplacedFirst(waitingEntries(pending.all(processId ?? null, processId ?? null), decodePendingReference, failTheList));
  }

  async pendingProcesses(passOver: PassOver = failTheList): Promise<ReadonlyArray<PendingProcesses>> {
    const pending = this.#database.prepare(`
      SELECT CAST(definition.process_id AS BLOB) AS process_id, definition.version, processes.declared_json, processes.called_json, processes.refusal_json
      FROM definition_versions AS definition LEFT JOIN definition_processes AS processes USING (process_id, version)
      WHERE NOT EXISTS (
        SELECT 1 FROM definition_engine_registrations AS registration
        WHERE registration.process_id = definition.process_id AND registration.version = definition.version
      )
      ORDER BY definition.process_id ASC, definition.version ASC
    `);
    pending.setReadBigInts(true);
    return waitingEntries(pending.all(), (row) => decodePending(decodePendingReference(row), row), passOver);
  }

  async replacingFile({ processId, version }: DefinitionReference, declared: readonly string[]): Promise<StoredFileProcess | null> {
    const row = this.#database.prepare(replacingFileSql(sqliteCalls, { declared: "?1", processId: "?2", version: "?3" })).get(namesParameter(declared), processId, version);
    return row === undefined ? null : decodeFileProcess(row, requireStringField(row, "process_id"));
  }

  async recordCallRefusal({ processId, version }: DefinitionReference, refusal: CallRefusal | null): Promise<void> {
    this.#database.prepare(callRefusalSql).run(refusalSqlValue(refusal), processId, version);
  }

  async engineRegistration({ processId, version }: DefinitionReference): Promise<DefinitionEngineRegistration | null> {
    return decodeEngineRegistration(this.#database.prepare(
      "SELECT state, refusal_code, refusal_json FROM definition_engine_registrations LEFT JOIN definition_processes USING (process_id, version) WHERE process_id = ? AND version = ?",
    ).get(processId, version));
  }

  async hasRegisteredVersion(): Promise<boolean> {
    return this.#database.prepare("SELECT 1 FROM definition_engine_registrations WHERE state = 'registered' LIMIT 1").get() !== undefined;
  }

  async recordEngineRegistration(
    reference: DefinitionReference,
    registration: DefinitionEngineRegistration,
    registered: RegisteredDefinition | null = null,
  ): Promise<void> {
    requirePositiveSafeInteger(reference.version, "version");
    const declared = processesSqlValues({ declared: registered?.numbers.map((number) => number.processId) ?? [], called: [] });
    const told = registered === null ? null : registeredSqlValues(reference, registered);
    immediately(this.#database, () => {
      if (registration.state === "refused" && registration.evidence !== undefined) {
        this.#database.prepare(callRefusalSql).run(refusalSqlValue({ code: registration.code, evidence: registration.evidence }), reference.processId, reference.version);
      }
      this.#database.prepare(`
        INSERT INTO definition_engine_registrations (process_id, version, state, refusal_code)
        VALUES (?, ?, ?, ?)
        ON CONFLICT (process_id, version) DO NOTHING
      `).run(
        reference.processId,
        reference.version,
        registration.state,
        registration.state === "refused" ? registration.code : null,
      );
      if (told === null || this.#database.prepare("SELECT 1 FROM definition_engine_registrations WHERE process_id = ? AND version = ? AND state = 'registered'")
        .get(reference.processId, reference.version) === undefined) return;
      // A version stored before the table was has no row yet.
      this.#database.prepare(`
        INSERT INTO definition_processes (process_id, version, declared_json, called_json, engine_versions_json, calls_json, direct_json) VALUES (?, ?, ?, ?, ?, ?, ?)
        ON CONFLICT (process_id, version) DO UPDATE
        SET declared_json = COALESCE(declared_json, excluded.declared_json), engine_versions_json = excluded.engine_versions_json, calls_json = excluded.calls_json,
          direct_json = excluded.direct_json, refusal_json = NULL
      `).run(reference.processId, reference.version, ...declared, told.numbers, told.calls, told.direct);
      const newest = this.#database.prepare(`
        INSERT INTO definition_newest_processes AS held (name, number, process_id, version) VALUES (?, ?, ?, ?)
        ON CONFLICT (name) DO UPDATE SET number = excluded.number, process_id = excluded.process_id, version = excluded.version WHERE ${isNewer}
      `);
      for (const number of told.newest) newest.run(...number, reference.processId, reference.version);
      const known = this.#database.prepare(`
        INSERT INTO definition_processes AS held (process_id, version, called_json, engine_versions_json, calls_json, direct_json)
        SELECT process_id, version, '[]', ?4, ?5, '[]' FROM definition_versions INNER JOIN definition_engine_registrations AS registration USING (process_id, version)
        WHERE process_id = ?1 AND version = ?2 AND source_sha256 = ?3 AND registration.state = 'registered'
        ON CONFLICT (process_id, version) DO UPDATE SET engine_versions_json = (
          SELECT json_group_array(json(number.value)) FROM (SELECT value FROM json_each(held.engine_versions_json) UNION SELECT value FROM json_each(excluded.engine_versions_json)) AS number
        ) WHERE held.declared_json IS NULL
      `);
      for (const { file, numbers, newest: processes } of told.otherFiles) {
        if (known.run(file.processId, file.version, file.sourceSha256, numbers, noCallsSqlValue).changes === 0) continue;
        for (const number of processes) newest.run(...number, file.processId, file.version);
      }
      const reached = this.#database.prepare(`
        INSERT INTO definition_reached_processes (process_id, version, caller, caller_number, called, called_number) VALUES (?, ?, ?, ?, ?, ?) ON CONFLICT DO NOTHING
      `);
      for (const way of told.reached) reached.run(reference.processId, reference.version, ...way);
    });
  }

  async registeredProcesses({ processId, version }: DefinitionReference): Promise<RegisteredProcesses | null> {
    const row = this.#database.prepare(registeredProcessesSql(sqliteCalls, "processes.process_id = ? AND processes.version = ?")).get(processId, version);
    return row === undefined ? null : decodeRegistered(row, requireStringField(row, "process_id"));
  }

  async registeredProcessesOf(references: readonly DefinitionReference[], passOver: PassOver = failTheList): Promise<ReadonlyArray<RegisteredProcesses>> {
    const stored = this.#database.prepare(registeredProcessesSql(sqliteCalls, "processes.process_id = ? AND processes.version = ?"));
    return references.flatMap(({ processId, version }) => {
      const row = stored.get(processId, version);
      return readableEntries(DamagedEntryKind.CallsOfVersion, row === undefined ? [] : [row], (one) => decodeRegistered(one, processId), passOver);
    });
  }

  async newestProcesses(processIds: readonly string[], passOver: PassOver = failTheList): Promise<ReadonlyArray<NewestProcess>> {
    return this.#database.prepare(newestProcessesSql(sqliteCalls, "?")).all(namesParameter(processIds)).map((row) => decodeNewest(row, requireStringField(row, "process_id"), passOver));
  }

  async reachedByNewest(processIds: readonly string[]): Promise<ReadonlyArray<Readonly<{ by: string; reached: NumberedProcess }>>> {
    return this.#database.prepare(reachedByNewestSql(sqliteCalls, "?")).all(namesParameter(processIds)).map(decodeReached);
  }

  async callersInForce(called: readonly string[], after: CallerPlace | null, limit: number): Promise<Readonly<{ callers: ReadonlyArray<CallerInForce>; total: number; behind: number }>> {
    const rows = this.#database.prepare(callersInForceSql(sqliteCalls, { called: "?1", isAfter: afterCaller("?2", "?3"), limit: "?4" }))
      .all(namesParameter(called), after === null ? null : Number(after.isBehind), after === null ? null : storedName(after.processId), limit);
    return {
      callers: rows.filter(({ caller }) => caller !== null).map((row) => decodeCallerInForce(row, requireStringField(row, "process_id"))),
      total: Number(rows[0]!.total), behind: Number(rows[0]!.total_behind),
    };
  }

  async olderCallers(called: readonly string[], limit: number, passOver: PassOver = failTheList): Promise<Readonly<{ callers: ReadonlyArray<StoredCaller>; total: number }>> {
    const rows = this.#database.prepare(olderCallersSql(sqliteCalls, { called: "?1", limit: "?2" })).all(namesParameter(called), limit);
    return { callers: readableEntries(DamagedEntryKind.CallsOfVersion, rows, (row) => decodeCaller(row, requireStringField(row, "process_id")), passOver), total: Number(rows[0]?.total ?? 0) };
  }

  async storedSources(references: readonly DefinitionReference[]): Promise<ReadonlyMap<string, string>> {
    const stored = this.#database.prepare("SELECT source_sha256 FROM definition_versions WHERE process_id = ? AND version = ?");
    return new Map(references.flatMap((reference) => {
      const row = stored.get(reference.processId, reference.version);
      return row === undefined ? [] : [[versionKey(reference), requireStringField(row, "source_sha256")] as const];
    }));
  }

  async versionOfSource(processId: string, sourceSha256: string): Promise<DefinitionReference | null> {
    const row = this.#database.prepare(`
      SELECT version FROM definition_versions WHERE process_id = ? AND source_sha256 = ? ORDER BY human_task_catalog_json IS NULL, version DESC LIMIT 1
    `).get(processId, sourceSha256);
    return row === undefined ? null : { processId, version: Number(row.version) };
  }

  async versionOfDeployment(engineRunId: string, deploymentId: number): Promise<DefinitionMetadata | null> {
    const row = this.#database.prepare(`
      SELECT ${metadataColumns} FROM definition_versions AS definition JOIN definition_engine_deployments AS deployment USING (process_id, version)
      WHERE deployment.first_run_id = ? AND deployment.deployment_id = ?
    `).get(engineRunId, deploymentId);
    return row === undefined ? null : decodeMetadata(row);
  }

  async recordDeployment(engineRunId: string, { processId, version }: DefinitionReference, deploymentId: number): Promise<void> {
    this.#database.prepare("INSERT OR REPLACE INTO definition_engine_deployments (first_run_id, process_id, version, deployment_id) VALUES (?, ?, ?, ?)")
      .run(engineRunId, processId, version, deploymentId);
  }

  async forgetDeployment(engineRunId: string, { processId, version }: DefinitionReference): Promise<void> {
    this.#database.prepare("DELETE FROM definition_engine_deployments WHERE first_run_id = ? AND process_id = ? AND version = ?").run(engineRunId, processId, version);
  }

  async unregisteredVersion(processId: string, sourceSha256: string): Promise<UnregisteredVersion | null> {
    const row = this.#database.prepare(`
      SELECT definition.version, registration.state FROM definition_versions AS definition
      LEFT JOIN definition_engine_registrations AS registration USING (process_id, version)
      WHERE definition.process_id = ? AND definition.source_sha256 = ? AND (registration.state IS NULL OR registration.state = 'refused')
      ORDER BY registration.state IS NOT NULL, definition.version DESC LIMIT 1
    `).get(processId, sourceSha256);
    return row === undefined ? null : { processId, version: requirePositiveSafeIntegerField(row, "version"), registration: row.state === null ? "pending" : "refused" };
  }

  async get(reference: DefinitionReference): Promise<DefinitionMetadata | null> {
    const [row] = exactRows(this.#database.prepare(`
      SELECT
        process_id,
        version,
        source_kind,
        CAST(source_id AS BLOB) AS source_id,
        source_sha256,
        source_byte_length,
        source_declared_encoding,
        source_decoded_as,
        CAST(source_overlay_id AS BLOB) AS source_overlay_id, source_overlay_sha256,
        CAST(semantic_profile AS BLOB) AS semantic_profile,
        start_capabilities_json
      FROM definition_versions
      WHERE process_id = ? AND version = ?
    `), reference.processId, reference.version);
    // A registration names the engine these three, so a damaged one must not become another name.
    return row === undefined ? null : decodeMetadata(storedTexts(row, "source_id", "source_overlay_id", "semantic_profile"));
  }

  async engineName(reference: DefinitionReference): Promise<PublicationDefinitionIdentity | null> {
    const [stored] = exactRows(this.#database.prepare(`
      SELECT source_sha256, CAST(semantic_profile AS BLOB) AS semantic_profile, CAST(source_overlay_id AS BLOB) AS source_overlay_id, source_overlay_sha256
      FROM definition_versions WHERE process_id = ? AND version = ?
    `), reference.processId, reference.version);
    if (stored === undefined) return null;
    const row = storedTexts(stored, "source_overlay_id", "semantic_profile");
    return publicationDefinition({
      ...reference, source: { sha256: requireStringField(row, "source_sha256") }, semanticProfile: requireStringField(row, "semantic_profile"),
      sourceOverlay: decodeStoredSourceOverlayIdentity(row.source_overlay_id, row.source_overlay_sha256),
    });
  }

  async getHumanTaskCatalog(
    reference: DefinitionReference,
  ): Promise<HumanTaskCatalogV1 | null> {
    const row = this.#database.prepare(`
      SELECT human_task_catalog_json, semantic_profile, source_sha256
      FROM definition_versions
      WHERE process_id = ? AND version = ?
    `).get(reference.processId, reference.version);
    if (row === undefined) return null;
    const value = row.human_task_catalog_json;
    if (value === null) return null;
    if (typeof value !== "string") {
      throw new TypeError("SQLite definition row has invalid human_task_catalog_json");
    }
    const catalog = decodeCanonicalHumanTaskCatalogV1(
      new TextEncoder().encode(value),
    );
    if (
      catalog.processId !== reference.processId ||
      catalog.semanticProfile !== row.semantic_profile ||
      catalog.sourceSha256 !== row.source_sha256
    ) {
      throw new TypeError("SQLite Human Task catalog definition identity drifted");
    }
    return catalog;
  }

  close(): void {
    if (this.#database.isOpen) {
      this.#database.close();
    }
  }
}

function initializeSchema(database: DatabaseSync): void {
  database.exec("BEGIN IMMEDIATE");
  try {
    const existing = database.prepare(`
      SELECT name FROM sqlite_schema
      WHERE type = 'table' AND name = 'definition_versions'
    `).get();
    if (existing !== undefined) {
      requireCurrentSchema(database);
    } else {
      database.exec(definitionVersionsTableSql);
    }
    database.exec(definitionEngineRegistrationsTableSql);
    database.exec(definitionEngineDeploymentsTableSql);
    database.exec(definitionDecisionFilesTableSql);
    database.exec(definitionProcessesTableSql);
    database.exec(definitionTimerStartsTableSql);
    database.exec("COMMIT");
  } catch (error: unknown) {
    if (database.isTransaction) {
      database.exec("ROLLBACK");
    }
    throw error;
  }
}

function requireCurrentSchema(database: DatabaseSync): void {
  const columns = database.prepare(`
    SELECT name, type, "notnull", pk
    FROM pragma_table_info('definition_versions')
    ORDER BY name
  `).all();
  const expected = [
    ["process_id", "TEXT", 1, 1],
    ["version", "INTEGER", 1, 2],
    ["source_kind", "TEXT", 1, 0],
    ["source_id", "TEXT", 1, 0],
    ["source_sha256", "TEXT", 1, 0],
    ["source_byte_length", "INTEGER", 1, 0],
    ["source_declared_encoding", "TEXT", 0, 0],
    ["source_decoded_as", "TEXT", 0, 0],
    ["source_overlay_id", "TEXT", 0, 0],
    ["source_overlay_sha256", "TEXT", 0, 0],
    ["semantic_profile", "TEXT", 1, 0],
    ["start_capabilities_json", "TEXT", 1, 0],
    ["human_task_catalog_json", "TEXT", 0, 0],
  ] as const;
  if (
    columns.length !== expected.length ||
    columns.some((column, index) => {
      const wanted = [...expected].sort((a, b) => a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0)[index];
      return wanted === undefined ||
        column.name !== wanted[0] ||
        column.type !== wanted[1] ||
        column.notnull !== wanted[2] ||
        column.pk !== wanted[3];
    })
  ) {
    throw new DefinitionSchemaResetRequiredError();
  }
}

function encodeBoundCatalog(
  metadata: NewDefinitionMetadata,
  catalog: HumanTaskCatalogV1,
): string {
  if (
    catalog.processId !== metadata.processId ||
    catalog.semanticProfile !== metadata.semanticProfile ||
    catalog.sourceSha256 !== metadata.source.sha256
  ) {
    throw new TypeError("Human Task catalog identity does not match its definition");
  }
  return new TextDecoder("utf-8", { fatal: true }).decode(
    serializeHumanTaskCatalogV1(catalog),
  );
}

const namesParameter = (names: readonly string[]): string => JSON.stringify(names.map(storedName));

function decodePendingReference(row: Record<string, SQLOutputValue>): PendingDefinitionReference {
  const processId = requireStringField(storedTexts(row, "process_id"), "process_id");
  if (processId.length === 0) throw new UndecodableValueError("SQLite definition row has invalid process_id");
  return { processId, version: storedVersionNumber(row.version) };
}

function decodeMetadata(
  row: Record<string, SQLOutputValue>,
): DefinitionMetadata {
  const sourceKind = requireStringField(row, "source_kind");
  if (sourceKind !== "bpmnSource") {
    throw new UndecodableValueError("SQLite definition row has invalid source_kind");
  }
  const decodedAs = requireNullableStringField(row, "source_decoded_as");
  if (decodedAs !== null && decodedAs !== "UTF-8") {
    throw new UndecodableValueError("SQLite definition row has invalid source_decoded_as");
  }
  return {
    processId: requireStringField(row, "process_id"),
    version: requirePositiveSafeIntegerField(row, "version"),
    source: {
      kind: sourceKind,
      id: requireStringField(row, "source_id"),
      sha256: requireStringField(row, "source_sha256"),
      byteLength: requireNonnegativeSafeIntegerField(row, "source_byte_length"),
      declaredEncoding: requireNullableStringField(
        row,
        "source_declared_encoding",
      ),
      decodedAs,
    },
    semanticProfile: requireStringField(row, "semantic_profile"),
    sourceOverlay: decodeStoredSourceOverlayIdentity(row.source_overlay_id, row.source_overlay_sha256),
    startCapabilities: decodeDefinitionStartCapabilities(
      requireStringField(row, "start_capabilities_json"),
    ),
  };
}

function requireStringField(
  row: Record<string, SQLOutputValue> | undefined,
  field: string,
): string {
  const value = row?.[field];
  if (typeof value !== "string") {
    throw new UndecodableValueError(`SQLite definition row has invalid ${field}`);
  }
  return value;
}

function requirePositiveSafeIntegerField(
  row: Record<string, SQLOutputValue> | undefined,
  field: string,
): number {
  const value = row?.[field];
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value <= 0) {
    throw new UndecodableValueError(`SQLite definition row has invalid ${field}`);
  }
  return value;
}

function requireNonnegativeSafeIntegerField(
  row: Record<string, SQLOutputValue> | undefined,
  field: string,
): number {
  const value = row?.[field];
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) {
    throw new UndecodableValueError(`SQLite definition row has invalid ${field}`);
  }
  return value;
}

function requireNullableStringField(
  row: Record<string, SQLOutputValue> | undefined,
  field: string,
): string | null {
  const value = row?.[field];
  if (value !== null && typeof value !== "string") {
    throw new UndecodableValueError(`SQLite definition row has invalid ${field}`);
  }
  return value;
}

function requirePositiveSafeInteger(value: number, name: string): void {
  if (!Number.isSafeInteger(value) || value <= 0) {
    throw new RangeError(`${name} must be a positive safe integer`);
  }
}
